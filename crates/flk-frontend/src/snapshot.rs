#![forbid(unsafe_code)]
#![cfg_attr(not(test), deny(clippy::wildcard_enum_match_arm))]

//! Persistent binary `.flksnap` verified environment snapshots (`FLKSNAP\x01`).
//!
//! Security & integrity guarantees:
//! - 100% safe Rust (`#![forbid(unsafe_code)]`), zero external serialization crates.
//! - 16 MiB parallel-striped pure-Rust FIPS 180-4 SHA-256 + TOC Merkle root verified
//!   in full BEFORE deserializing a single table entry.
//! - Bounds-checked, overflow-safe, OOM-capped decoding (`try_reserve_exact` against
//!   remaining byte lengths) + full post-load table index verification in `GlobalArena`.
//! - Optional input provenance re-hashing (`verify_snapshot_inputs`) detects any drift
//!   or deletion of underlying `.olean` / `.olean.private` / `.olean.server` files.

use crate::arena::intern::{DeclMeta, GlobalArena, InductiveBlockSpan, SnapshotArenaParts};
use crate::kernel::CheckPolicy;
use crate::receipt::Sha256;
use crate::types::{
    BinderInfo, ColdBinder, ConstructorInfo, Decl, DefinitionSafety, ExprHot, ExprId, ExprTag,
    InductiveInfo, KernelError, LevelId, LevelNode, NameId, NameNode, QuotKind, RecursorInfo,
    RecursorRule, ReducibilityHints,
};
use num_bigint::BigUint;
use std::fmt::Write as _;

#[cfg(feature = "native-io")]
use crate::parse::olean_loader::{
    open_regular_file_nofollow, read_open_regular_file_bounded, LoadedInputDigest,
    OleanSearchPath, DEFAULT_MAX_OLEAN_FILE_BYTES,
};
#[cfg(feature = "native-io")]
use crate::parse::olean_private::open_sibling;
#[cfg(feature = "native-io")]
use crate::receipt::{sha256_hex, write_atomic};
#[cfg(feature = "native-io")]
use std::path::Path;
#[cfg(feature = "native-io")]
use std::sync::atomic::{AtomicUsize, Ordering};
#[cfg(feature = "native-io")]
use std::sync::Mutex;

pub const SNAPSHOT_MAGIC: &[u8; 8] = b"FLKSNAP\x01";
pub const SNAPSHOT_FORMAT_VERSION: u32 = 1;
pub const SNAPSHOT_STRIPE_SIZE: usize = 16 * 1024 * 1024; // 16 MiB
pub const MAX_SNAPSHOT_STRIPE_SIZE: usize = 64 * 1024 * 1024;
pub const MAX_SNAPSHOT_BYTES: u64 = 8 * 1024 * 1024 * 1024; // 8 GiB
const HEADER_LEN: usize = 80;
const TOC_ENTRY_LEN: usize = 20;
const MERKLE_DOMAIN_TAG: &[u8] = b"FLKSNAP_V1_ROOT";

pub const SNAPSHOT_FLAG_UNINTERNED_EXPRS: u32 = 1 << 0;
pub const SNAPSHOT_FLAG_LAZY_ELIDED_PROOFS: u32 = 1 << 1;
pub const SNAPSHOT_FLAG_PUBLIC_ONLY: u32 = 1 << 2;
const KNOWN_SNAPSHOT_FLAGS_MASK: u32 =
    SNAPSHOT_FLAG_UNINTERNED_EXPRS | SNAPSHOT_FLAG_LAZY_ELIDED_PROOFS | SNAPSHOT_FLAG_PUBLIC_ONLY;

const SEC_METADATA: u32 = 1;
const SEC_NAMES: u32 = 2;
const SEC_LEVELS: u32 = 3;
const SEC_EXPRS: u32 = 4;
const SEC_COLD: u32 = 5;
const SEC_DECLS: u32 = 6;
const SEC_IND_BLOCKS: u32 = 7;
const SEC_EXTRA_THEOREMS: u32 = 8;
const NUM_SECTIONS: usize = 8;

/// Cryptographic provenance of one `.olean` or sidecar file verified to build a snapshot.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SnapshotInputProvenance {
    pub module: String,
    pub kind: String,
    pub ext: String,
    pub bytes: u64,
    pub sha256: String,
}

#[cfg(feature = "native-io")]
impl From<&LoadedInputDigest> for SnapshotInputProvenance {
    fn from(d: &LoadedInputDigest) -> Self {
        Self {
            module: d.module.clone(),
            kind: d.kind.to_string(),
            ext: d.ext.to_string(),
            bytes: d.bytes,
            sha256: d.sha256.clone(),
        }
    }
}

/// Verified snapshot metadata authenticated by the snapshot's Merkle root.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SnapshotMeta {
    pub policy: CheckPolicy,
    pub flags: u32,
    pub verified_decl_len: usize,
    pub modules: Vec<String>,
    pub provenance: Vec<SnapshotInputProvenance>,
    pub merkle_root_hex: String,
    pub stripe_count: usize,
    pub payload_bytes: u64,
}

/// Fully verified and reconstructed `.flksnap` snapshot.
#[derive(Debug)]
pub struct LoadedSnapshot {
    pub arena: GlobalArena,
    pub meta: SnapshotMeta,
}

/// Parameters controlling snapshot encoding.
#[derive(Clone, Debug)]
pub struct SnapshotSaveOptions<'a> {
    pub policy: CheckPolicy,
    pub flags: u32,
    pub modules: &'a [String],
    pub provenance: &'a [SnapshotInputProvenance],
    pub threads: usize,
}

fn corrupt(detail: impl Into<String>) -> KernelError {
    KernelError::new("SNAPSHOT_CORRUPT", detail)
}

fn digest_to_hex(bytes: &[u8; 32]) -> String {
    let mut s = String::with_capacity(64);
    for b in bytes {
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

fn policy_to_u32(policy: CheckPolicy) -> u32 {
    match policy {
        CheckPolicy::StrictArena => 0,
        CheckPolicy::OleanLibrary => 1,
    }
}

fn u32_to_policy(raw: u32) -> Result<CheckPolicy, KernelError> {
    match raw {
        0 => Ok(CheckPolicy::StrictArena),
        1 => Ok(CheckPolicy::OleanLibrary),
        _ => Err(corrupt(format!("unknown snapshot policy tag {raw}"))),
    }
}

/// Compute 16 MiB (or custom `stripe_size`) SHA-256 digests over `payload`.
/// Parallelized via `std::thread::scope` when `native-io` is enabled and `stripes > 1 && threads > 1`.
fn compute_stripe_digests(payload: &[u8], stripe_size: usize, threads: usize) -> Vec<[u8; 32]> {
    let stripe_count = payload.len().div_ceil(stripe_size).max(1);
    let hash_one = |idx: usize| -> [u8; 32] {
        let start = idx.saturating_mul(stripe_size).min(payload.len());
        let end = start.saturating_add(stripe_size).min(payload.len());
        let mut h = Sha256::new();
        h.update(&payload[start..end]);
        h.finalize()
    };

    #[cfg(feature = "native-io")]
    {
        let eff = threads.clamp(1, 64).min(stripe_count);
        if eff > 1 {
            let mut out = vec![[0u8; 32]; stripe_count];
            let next = AtomicUsize::new(0);
            let out_lock = Mutex::new(&mut out);
            let mut results: Vec<Vec<(usize, [u8; 32])>> = Vec::with_capacity(eff);
            std::thread::scope(|scope| {
                let mut joins = Vec::with_capacity(eff);
                for _ in 0..eff {
                    let next = &next;
                    joins.push(scope.spawn(move || {
                        let mut local = Vec::new();
                        loop {
                            let idx = next.fetch_add(1, Ordering::Relaxed);
                            if idx >= stripe_count {
                                break;
                            }
                            local.push((idx, hash_one(idx)));
                        }
                        local
                    }));
                }
                for j in joins {
                    if let Ok(part) = j.join() {
                        results.push(part);
                    }
                }
            });
            let dst = out_lock.into_inner().expect("stripe lock");
            for part in results {
                for (idx, dig) in part {
                    dst[idx] = dig;
                }
            }
            return out;
        }
    }
    #[cfg(not(feature = "native-io"))]
    {
        let _ = threads;
    }

    let mut out = Vec::with_capacity(stripe_count);
    for idx in 0..stripe_count {
        out.push(hash_one(idx));
    }
    out
}

fn compute_merkle_root(
    header_prefix: &[u8; 48],
    toc_bytes: &[u8],
    stripes: &[[u8; 32]],
) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(header_prefix);
    h.update(MERKLE_DOMAIN_TAG);
    h.update(toc_bytes);
    for d in stripes {
        h.update(d);
    }
    h.finalize()
}

// =============================================================================
// Little-Endian Writer Helpers
// =============================================================================

struct Writer {
    buf: Vec<u8>,
}

impl Writer {
    fn with_capacity(cap: usize) -> Self {
        Self {
            buf: Vec::with_capacity(cap),
        }
    }

    #[inline]
    fn push_u8(&mut self, v: u8) {
        self.buf.push(v);
    }

    #[inline]
    fn push_u16(&mut self, v: u16) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    #[inline]
    fn push_u32(&mut self, v: u32) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    #[inline]
    fn push_u64(&mut self, v: u64) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    fn push_bytes(&mut self, b: &[u8]) -> Result<(), KernelError> {
        let len = u32::try_from(b.len()).map_err(|_| corrupt("snapshot byte slice exceeds u32"))?;
        self.push_u32(len);
        self.buf.extend_from_slice(b);
        Ok(())
    }

    fn push_str(&mut self, s: &str) -> Result<(), KernelError> {
        self.push_bytes(s.as_bytes())
    }

    fn push_name_slice(&mut self, names: &[NameId]) -> Result<(), KernelError> {
        let len = u32::try_from(names.len()).map_err(|_| corrupt("name slice exceeds u32"))?;
        self.push_u32(len);
        for &n in names {
            self.push_u32(n.0);
        }
        Ok(())
    }

    fn push_decl(&mut self, d: &Decl) -> Result<(), KernelError> {
        match d {
            Decl::Axiom {
                name,
                level_params,
                ty,
                is_unsafe,
            } => {
                self.push_u8(0);
                self.push_u32(name.0);
                self.push_name_slice(level_params)?;
                self.push_u32(ty.0);
                self.push_u8(u8::from(*is_unsafe));
            }
            Decl::Definition {
                name,
                level_params,
                ty,
                val,
                hints,
                safety,
                all,
            } => {
                self.push_u8(1);
                self.push_u32(name.0);
                self.push_name_slice(level_params)?;
                self.push_u32(ty.0);
                self.push_u32(val.0);
                match *hints {
                    ReducibilityHints::Opaque => self.push_u8(0),
                    ReducibilityHints::Abbrev => self.push_u8(1),
                    ReducibilityHints::Regular(h) => {
                        self.push_u8(2);
                        self.push_u32(h);
                    }
                }
                let s_tag = match *safety {
                    DefinitionSafety::Unsafe => 0,
                    DefinitionSafety::Safe => 1,
                    DefinitionSafety::Partial => 2,
                };
                self.push_u8(s_tag);
                self.push_name_slice(all)?;
            }
            Decl::Theorem {
                name,
                level_params,
                ty,
                val,
                all,
            } => {
                self.push_u8(2);
                self.push_u32(name.0);
                self.push_name_slice(level_params)?;
                self.push_u32(ty.0);
                self.push_u32(val.0);
                self.push_name_slice(all)?;
            }
            Decl::Opaque {
                name,
                level_params,
                ty,
                val,
                is_unsafe,
                all,
            } => {
                self.push_u8(3);
                self.push_u32(name.0);
                self.push_name_slice(level_params)?;
                self.push_u32(ty.0);
                self.push_u32(val.0);
                self.push_u8(u8::from(*is_unsafe));
                self.push_name_slice(all)?;
            }
            Decl::Quot {
                name,
                level_params,
                ty,
                kind,
            } => {
                self.push_u8(4);
                self.push_u32(name.0);
                self.push_name_slice(level_params)?;
                self.push_u32(ty.0);
                let q_tag = match *kind {
                    QuotKind::Type => 0,
                    QuotKind::Ctor => 1,
                    QuotKind::Lift => 2,
                    QuotKind::Ind => 3,
                };
                self.push_u8(q_tag);
            }
            Decl::Inductive(info) => {
                self.push_u8(5);
                self.push_u32(info.name.0);
                self.push_name_slice(&info.level_params)?;
                self.push_u32(info.ty.0);
                self.push_u32(info.num_params);
                self.push_u32(info.num_indices);
                self.push_name_slice(&info.all)?;
                self.push_name_slice(&info.ctors)?;
                self.push_u32(info.num_nested);
                self.push_u8(u8::from(info.is_rec));
                self.push_u8(u8::from(info.is_unsafe));
                self.push_u8(u8::from(info.is_reflexive));
            }
            Decl::Constructor(info) => {
                self.push_u8(6);
                self.push_u32(info.name.0);
                self.push_name_slice(&info.level_params)?;
                self.push_u32(info.ty.0);
                self.push_u32(info.indep_ind.0);
                self.push_u32(info.cidx);
                self.push_u32(info.num_params);
                self.push_u32(info.num_fields);
                self.push_u8(u8::from(info.is_unsafe));
            }
            Decl::Recursor(info) => {
                self.push_u8(7);
                self.push_u32(info.name.0);
                self.push_name_slice(&info.level_params)?;
                self.push_u32(info.ty.0);
                self.push_name_slice(&info.all)?;
                self.push_u32(info.num_params);
                self.push_u32(info.num_indices);
                self.push_u32(info.num_motives);
                self.push_u32(info.num_minors);
                let nrules = u32::try_from(info.rules.len())
                    .map_err(|_| corrupt("recursor rules exceed u32"))?;
                self.push_u32(nrules);
                for r in info.rules.iter() {
                    self.push_u32(r.ctor.0);
                    self.push_u32(r.nfields);
                    self.push_u32(r.rhs.0);
                }
                self.push_u8(u8::from(info.k));
                self.push_u8(u8::from(info.is_unsafe));
            }
        }
        Ok(())
    }
}

// =============================================================================
// Bounds-Checked, OOM-Capped Reader Helpers
// =============================================================================

struct Reader<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self { data, pos: 0 }
    }

    #[inline]
    fn remaining(&self) -> usize {
        self.data.len() - self.pos
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8], KernelError> {
        let end = self
            .pos
            .checked_add(n)
            .ok_or_else(|| corrupt("snapshot read offset overflow"))?;
        if end > self.data.len() {
            return Err(corrupt("unexpected EOF in snapshot section"));
        }
        let slice = &self.data[self.pos..end];
        self.pos = end;
        Ok(slice)
    }

    fn read_u8(&mut self) -> Result<u8, KernelError> {
        Ok(self.take(1)?[0])
    }

    fn read_bool(&mut self) -> Result<bool, KernelError> {
        match self.read_u8()? {
            0 => Ok(false),
            1 => Ok(true),
            v => Err(corrupt(format!("invalid boolean byte {v} in snapshot"))),
        }
    }

    fn read_u16(&mut self) -> Result<u16, KernelError> {
        let b = self.take(2)?;
        Ok(u16::from_le_bytes([b[0], b[1]]))
    }

    fn read_u32(&mut self) -> Result<u32, KernelError> {
        let b = self.take(4)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    fn read_u64(&mut self) -> Result<u64, KernelError> {
        let b = self.take(8)?;
        Ok(u64::from_le_bytes([
            b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
        ]))
    }

    /// Cap vector pre-allocation by remaining bytes divided by minimum serialized element size.
    fn alloc_vec<T>(&self, count: usize, min_bytes_per_elem: usize) -> Result<Vec<T>, KernelError> {
        let min_total = count
            .checked_mul(min_bytes_per_elem)
            .ok_or_else(|| corrupt("snapshot element count overflow"))?;
        if min_total > self.remaining() {
            return Err(corrupt("snapshot section truncated relative to declared count"));
        }
        let mut v = Vec::new();
        v.try_reserve_exact(count)
            .map_err(|_| corrupt("snapshot allocation failed"))?;
        Ok(v)
    }

    fn read_bytes(&mut self) -> Result<&'a [u8], KernelError> {
        let len = self.read_u32()? as usize;
        self.take(len)
    }

    fn read_string(&mut self) -> Result<String, KernelError> {
        let bytes = self.read_bytes()?;
        let s = std::str::from_utf8(bytes)
            .map_err(|_| corrupt("invalid UTF-8 string in snapshot"))?;
        Ok(s.to_owned())
    }

    fn read_boxed_str(&mut self) -> Result<Box<str>, KernelError> {
        let bytes = self.read_bytes()?;
        let s = std::str::from_utf8(bytes)
            .map_err(|_| corrupt("invalid UTF-8 string in snapshot"))?;
        Ok(s.into())
    }

    fn read_name_box_slice(&mut self) -> Result<Box<[NameId]>, KernelError> {
        let len = self.read_u32()? as usize;
        let mut out = self.alloc_vec(len, 4)?;
        for _ in 0..len {
            out.push(NameId(self.read_u32()?));
        }
        Ok(out.into_boxed_slice())
    }

    fn read_decl(&mut self) -> Result<Decl, KernelError> {
        match self.read_u8()? {
            0 => {
                let name = NameId(self.read_u32()?);
                let level_params = self.read_name_box_slice()?;
                let ty = ExprId(self.read_u32()?);
                let is_unsafe = self.read_bool()?;
                Ok(Decl::Axiom {
                    name,
                    level_params,
                    ty,
                    is_unsafe,
                })
            }
            1 => {
                let name = NameId(self.read_u32()?);
                let level_params = self.read_name_box_slice()?;
                let ty = ExprId(self.read_u32()?);
                let val = ExprId(self.read_u32()?);
                let hints = match self.read_u8()? {
                    0 => ReducibilityHints::Opaque,
                    1 => ReducibilityHints::Abbrev,
                    2 => ReducibilityHints::Regular(self.read_u32()?),
                    t => return Err(corrupt(format!("invalid ReducibilityHints tag {t}"))),
                };
                let safety = match self.read_u8()? {
                    0 => DefinitionSafety::Unsafe,
                    1 => DefinitionSafety::Safe,
                    2 => DefinitionSafety::Partial,
                    t => return Err(corrupt(format!("invalid DefinitionSafety tag {t}"))),
                };
                let all = self.read_name_box_slice()?;
                Ok(Decl::Definition {
                    name,
                    level_params,
                    ty,
                    val,
                    hints,
                    safety,
                    all,
                })
            }
            2 => {
                let name = NameId(self.read_u32()?);
                let level_params = self.read_name_box_slice()?;
                let ty = ExprId(self.read_u32()?);
                let val = ExprId(self.read_u32()?);
                let all = self.read_name_box_slice()?;
                Ok(Decl::Theorem {
                    name,
                    level_params,
                    ty,
                    val,
                    all,
                })
            }
            3 => {
                let name = NameId(self.read_u32()?);
                let level_params = self.read_name_box_slice()?;
                let ty = ExprId(self.read_u32()?);
                let val = ExprId(self.read_u32()?);
                let is_unsafe = self.read_bool()?;
                let all = self.read_name_box_slice()?;
                Ok(Decl::Opaque {
                    name,
                    level_params,
                    ty,
                    val,
                    is_unsafe,
                    all,
                })
            }
            4 => {
                let name = NameId(self.read_u32()?);
                let level_params = self.read_name_box_slice()?;
                let ty = ExprId(self.read_u32()?);
                let kind = match self.read_u8()? {
                    0 => QuotKind::Type,
                    1 => QuotKind::Ctor,
                    2 => QuotKind::Lift,
                    3 => QuotKind::Ind,
                    t => return Err(corrupt(format!("invalid QuotKind tag {t}"))),
                };
                Ok(Decl::Quot {
                    name,
                    level_params,
                    ty,
                    kind,
                })
            }
            5 => {
                let name = NameId(self.read_u32()?);
                let level_params = self.read_name_box_slice()?;
                let ty = ExprId(self.read_u32()?);
                let num_params = self.read_u32()?;
                let num_indices = self.read_u32()?;
                let all = self.read_name_box_slice()?;
                let ctors = self.read_name_box_slice()?;
                let num_nested = self.read_u32()?;
                let is_rec = self.read_bool()?;
                let is_unsafe = self.read_bool()?;
                let is_reflexive = self.read_bool()?;
                Ok(Decl::Inductive(InductiveInfo {
                    name,
                    level_params,
                    ty,
                    num_params,
                    num_indices,
                    all,
                    ctors,
                    num_nested,
                    is_rec,
                    is_unsafe,
                    is_reflexive,
                }))
            }
            6 => {
                let name = NameId(self.read_u32()?);
                let level_params = self.read_name_box_slice()?;
                let ty = ExprId(self.read_u32()?);
                let indep_ind = NameId(self.read_u32()?);
                let cidx = self.read_u32()?;
                let num_params = self.read_u32()?;
                let num_fields = self.read_u32()?;
                let is_unsafe = self.read_bool()?;
                Ok(Decl::Constructor(ConstructorInfo {
                    name,
                    level_params,
                    ty,
                    indep_ind,
                    cidx,
                    num_params,
                    num_fields,
                    is_unsafe,
                }))
            }
            7 => {
                let name = NameId(self.read_u32()?);
                let level_params = self.read_name_box_slice()?;
                let ty = ExprId(self.read_u32()?);
                let all = self.read_name_box_slice()?;
                let num_params = self.read_u32()?;
                let num_indices = self.read_u32()?;
                let num_motives = self.read_u32()?;
                let num_minors = self.read_u32()?;
                let nrules = self.read_u32()? as usize;
                let mut rules = self.alloc_vec(nrules, 12)?;
                for _ in 0..nrules {
                    let ctor = NameId(self.read_u32()?);
                    let nfields = self.read_u32()?;
                    let rhs = ExprId(self.read_u32()?);
                    rules.push(RecursorRule { ctor, nfields, rhs });
                }
                let k = self.read_bool()?;
                let is_unsafe = self.read_bool()?;
                Ok(Decl::Recursor(RecursorInfo {
                    name,
                    level_params,
                    ty,
                    all,
                    num_params,
                    num_indices,
                    num_motives,
                    num_minors,
                    rules: rules.into_boxed_slice(),
                    k,
                    is_unsafe,
                }))
            }
            t => Err(corrupt(format!("invalid Decl discriminant {t} in snapshot"))),
        }
    }

    fn finish(&self) -> Result<(), KernelError> {
        if self.remaining() != 0 {
            return Err(corrupt(format!(
                "trailing {} bytes in snapshot section",
                self.remaining()
            )));
        }
        Ok(())
    }
}

fn tag_to_u8(tag: ExprTag) -> u8 {
    match tag {
        ExprTag::BVar => 0,
        ExprTag::Sort => 1,
        ExprTag::Const => 2,
        ExprTag::App => 3,
        ExprTag::Lam => 4,
        ExprTag::ForallE => 5,
        ExprTag::LetE => 6,
        ExprTag::LitNat => 7,
        ExprTag::LitStr => 8,
        ExprTag::Proj => 9,
        ExprTag::MData => 10,
        ExprTag::FVar => 11,
    }
}

fn u8_to_tag(raw: u8) -> Result<ExprTag, KernelError> {
    match raw {
        0 => Ok(ExprTag::BVar),
        1 => Ok(ExprTag::Sort),
        2 => Ok(ExprTag::Const),
        3 => Ok(ExprTag::App),
        4 => Ok(ExprTag::Lam),
        5 => Ok(ExprTag::ForallE),
        6 => Ok(ExprTag::LetE),
        7 => Ok(ExprTag::LitNat),
        8 => Ok(ExprTag::LitStr),
        9 => Ok(ExprTag::Proj),
        10 => Ok(ExprTag::MData),
        11 => Ok(ExprTag::FVar),
        _ => Err(corrupt(format!("invalid ExprTag byte {raw} in snapshot"))),
    }
}

fn binder_info_to_u8(info: BinderInfo) -> u8 {
    match info {
        BinderInfo::Default => 0,
        BinderInfo::Implicit => 1,
        BinderInfo::StrictImplicit => 2,
        BinderInfo::InstImplicit => 3,
    }
}

fn u8_to_binder_info(raw: u8) -> Result<BinderInfo, KernelError> {
    match raw {
        0 => Ok(BinderInfo::Default),
        1 => Ok(BinderInfo::Implicit),
        2 => Ok(BinderInfo::StrictImplicit),
        3 => Ok(BinderInfo::InstImplicit),
        _ => Err(corrupt(format!("invalid BinderInfo byte {raw} in snapshot"))),
    }
}

// =============================================================================
// Encode / Decode Core (Pure Memory, WASM32-Compatible)
// =============================================================================

/// Encode a verified `GlobalArena` and metadata into a `FLKSNAP\x01` byte buffer
/// protected by 16 MiB parallel-striped SHA-256 + TOC Merkle root.
pub fn encode_snapshot_bytes(
    arena: &GlobalArena,
    opts: &SnapshotSaveOptions<'_>,
) -> Result<(Vec<u8>, SnapshotMeta), KernelError> {
    encode_snapshot_bytes_with_stripe_size(arena, opts, SNAPSHOT_STRIPE_SIZE)
}

fn encode_snapshot_bytes_with_stripe_size(
    arena: &GlobalArena,
    opts: &SnapshotSaveOptions<'_>,
    stripe_size: usize,
) -> Result<(Vec<u8>, SnapshotMeta), KernelError> {
    if stripe_size == 0 || stripe_size > MAX_SNAPSHOT_STRIPE_SIZE {
        return Err(corrupt("invalid snapshot stripe size"));
    }
    if arena.expr_hot.len() != arena.expr_uses.len() {
        return Err(corrupt("arena expr_hot/expr_uses mismatch during snapshot encode"));
    }
    if arena.decls.len() != arena.decl_meta.len() {
        return Err(corrupt("arena decls/decl_meta mismatch during snapshot encode"));
    }

    let mut flags = opts.flags & KNOWN_SNAPSHOT_FLAGS_MASK;
    if arena.is_uninterned_exprs() {
        flags |= SNAPSHOT_FLAG_UNINTERNED_EXPRS;
    }

    let est_payload = arena
        .expr_hot
        .len()
        .saturating_mul(18)
        .saturating_add(arena.decls.len().saturating_mul(64))
        .saturating_add(4096);
    let mut payload = Writer::with_capacity(est_payload);
    let mut toc: Vec<(u32, u64, u64)> = Vec::with_capacity(NUM_SECTIONS);

    // Section 1: METADATA (modules + provenance)
    {
        let start = payload.buf.len() as u64;
        let mod_len =
            u32::try_from(opts.modules.len()).map_err(|_| corrupt("modules exceed u32"))?;
        payload.push_u32(mod_len);
        for m in opts.modules {
            payload.push_str(m)?;
        }
        let prov_len =
            u32::try_from(opts.provenance.len()).map_err(|_| corrupt("provenance exceeds u32"))?;
        payload.push_u32(prov_len);
        for p in opts.provenance {
            payload.push_str(&p.module)?;
            payload.push_str(&p.kind)?;
            payload.push_str(&p.ext)?;
            payload.push_u64(p.bytes);
            payload.push_str(&p.sha256)?;
        }
        toc.push((SEC_METADATA, start, payload.buf.len() as u64 - start));
    }

    // Section 2: NAMES
    {
        let start = payload.buf.len() as u64;
        let n = u32::try_from(arena.names.len()).map_err(|_| corrupt("names exceed u32"))?;
        payload.push_u32(n);
        for node in &arena.names {
            match node {
                NameNode::Anonymous => payload.push_u8(0),
                NameNode::Str { parent, s } => {
                    payload.push_u8(1);
                    payload.push_u32(parent.0);
                    payload.push_str(s)?;
                }
                NameNode::Num { parent, n } => {
                    payload.push_u8(2);
                    payload.push_u32(parent.0);
                    payload.push_u64(*n);
                }
            }
        }
        toc.push((SEC_NAMES, start, payload.buf.len() as u64 - start));
    }

    // Section 3: LEVELS
    {
        let start = payload.buf.len() as u64;
        let n = u32::try_from(arena.levels.len()).map_err(|_| corrupt("levels exceed u32"))?;
        payload.push_u32(n);
        for &lv in &arena.levels {
            match lv {
                LevelNode::Zero => payload.push_u8(0),
                LevelNode::Succ(u) => {
                    payload.push_u8(1);
                    payload.push_u32(u.0);
                }
                LevelNode::Max(u, v) => {
                    payload.push_u8(2);
                    payload.push_u32(u.0);
                    payload.push_u32(v.0);
                }
                LevelNode::IMax(u, v) => {
                    payload.push_u8(3);
                    payload.push_u32(u.0);
                    payload.push_u32(v.0);
                }
                LevelNode::Param(p) => {
                    payload.push_u8(4);
                    payload.push_u32(p.0);
                }
            }
        }
        toc.push((SEC_LEVELS, start, payload.buf.len() as u64 - start));
    }

    // Section 4: EXPRS (`expr_hot` + `expr_uses`)
    {
        let start = payload.buf.len() as u64;
        let n = u32::try_from(arena.expr_hot.len()).map_err(|_| corrupt("exprs exceed u32"))?;
        payload.push_u32(n);
        for &e in &arena.expr_hot {
            payload.push_u8(tag_to_u8(e.tag));
            payload.push_u8(e.flags);
            payload.push_u16(e.loose_bvar_range);
            payload.push_u32(e.a);
            payload.push_u32(e.b);
            payload.push_u32(e.c);
        }
        for &u in &arena.expr_uses {
            payload.push_u16(u);
        }
        toc.push((SEC_EXPRS, start, payload.buf.len() as u64 - start));
    }

    // Section 5: COLD_TABLES
    {
        let start = payload.buf.len() as u64;
        let nb = u32::try_from(arena.cold_binders.len())
            .map_err(|_| corrupt("cold_binders exceed u32"))?;
        payload.push_u32(nb);
        for &b in &arena.cold_binders {
            payload.push_u32(b.name.0);
            payload.push_u8(binder_info_to_u8(b.info));
        }

        let nl = u32::try_from(arena.cold_levels.len())
            .map_err(|_| corrupt("cold_levels exceed u32"))?;
        payload.push_u32(nl);
        for &lv in &arena.cold_levels {
            payload.push_u32(lv.0);
        }

        let nbig = u32::try_from(arena.cold_bignats.len())
            .map_err(|_| corrupt("cold_bignats exceed u32"))?;
        payload.push_u32(nbig);
        for big in &arena.cold_bignats {
            let bytes = big.to_bytes_be();
            payload.push_bytes(&bytes)?;
        }

        let ns = u32::try_from(arena.cold_strings.len())
            .map_err(|_| corrupt("cold_strings exceed u32"))?;
        payload.push_u32(ns);
        for s in &arena.cold_strings {
            payload.push_str(s)?;
        }
        toc.push((SEC_COLD, start, payload.buf.len() as u64 - start));
    }

    // Section 6: DECLS + DECL_META
    {
        let start = payload.buf.len() as u64;
        let nd = u32::try_from(arena.decls.len()).map_err(|_| corrupt("decls exceed u32"))?;
        payload.push_u32(nd);
        for (d, m) in arena.decls.iter().zip(arena.decl_meta.iter()) {
            payload.push_decl(d)?;
            payload.push_u16(m.lam_arity);
            payload.push_u64(m.used_args);
            payload.push_u32(m.body_head.0);
        }
        toc.push((SEC_DECLS, start, payload.buf.len() as u64 - start));
    }

    // Section 7: IND_BLOCKS
    {
        let start = payload.buf.len() as u64;
        let nb = u32::try_from(arena.inductive_blocks.len())
            .map_err(|_| corrupt("inductive_blocks exceed u32"))?;
        payload.push_u32(nb);
        for &span in &arena.inductive_blocks {
            payload.push_u32(span.types_start);
            payload.push_u32(span.types_end);
            payload.push_u32(span.ctors_start);
            payload.push_u32(span.ctors_end);
            payload.push_u32(span.recs_start);
            payload.push_u32(span.recs_end);
        }
        toc.push((SEC_IND_BLOCKS, start, payload.buf.len() as u64 - start));
    }

    // Section 8: EXTRA_THEOREMS
    {
        let start = payload.buf.len() as u64;
        let ne = u32::try_from(arena.extra_theorems.len())
            .map_err(|_| corrupt("extra_theorems exceed u32"))?;
        payload.push_u32(ne);
        for d in &arena.extra_theorems {
            payload.push_decl(d)?;
        }
        toc.push((SEC_EXTRA_THEOREMS, start, payload.buf.len() as u64 - start));
    }

    let payload_bytes = payload.buf;
    let payload_len = payload_bytes.len() as u64;
    let stripes = compute_stripe_digests(&payload_bytes, stripe_size, opts.threads);
    let stripe_count =
        u32::try_from(stripes.len()).map_err(|_| corrupt("stripe count exceeds u32"))?;

    let mut toc_bytes = Vec::with_capacity(toc.len() * TOC_ENTRY_LEN);
    for &(sec_id, off, len) in &toc {
        toc_bytes.extend_from_slice(&sec_id.to_le_bytes());
        toc_bytes.extend_from_slice(&off.to_le_bytes());
        toc_bytes.extend_from_slice(&len.to_le_bytes());
    }

    let mut header_prefix = [0u8; 48];
    header_prefix[0..8].copy_from_slice(SNAPSHOT_MAGIC);
    header_prefix[8..12].copy_from_slice(&SNAPSHOT_FORMAT_VERSION.to_le_bytes());
    header_prefix[12..16].copy_from_slice(&flags.to_le_bytes());
    header_prefix[16..20].copy_from_slice(&policy_to_u32(opts.policy).to_le_bytes());
    header_prefix[20..24].copy_from_slice(&(stripe_size as u32).to_le_bytes());
    header_prefix[24..32].copy_from_slice(&(arena.decls.len() as u64).to_le_bytes());
    header_prefix[32..40].copy_from_slice(&payload_len.to_le_bytes());
    header_prefix[40..44].copy_from_slice(&(toc.len() as u32).to_le_bytes());
    header_prefix[44..48].copy_from_slice(&stripe_count.to_le_bytes());

    let merkle_root = compute_merkle_root(&header_prefix, &toc_bytes, &stripes);

    let total_size = HEADER_LEN + toc_bytes.len() + stripes.len() * 32 + payload_bytes.len();
    let mut out = Vec::with_capacity(total_size);
    out.extend_from_slice(&header_prefix);
    out.extend_from_slice(&merkle_root);
    out.extend_from_slice(&toc_bytes);
    for d in &stripes {
        out.extend_from_slice(d);
    }
    out.extend_from_slice(&payload_bytes);

    let meta = SnapshotMeta {
        policy: opts.policy,
        flags,
        verified_decl_len: arena.decls.len(),
        modules: opts.modules.to_vec(),
        provenance: opts.provenance.to_vec(),
        merkle_root_hex: digest_to_hex(&merkle_root),
        stripe_count: stripes.len(),
        payload_bytes: payload_len,
    };
    Ok((out, meta))
}

/// Verify the TOC Merkle root and all parallel-striped 16 MiB SHA-256 digests, then
/// bounds-check and reconstruct a verified `GlobalArena` from a `FLKSNAP\x01` buffer.
pub fn decode_snapshot_bytes(
    bytes: &[u8],
    threads: usize,
) -> Result<LoadedSnapshot, KernelError> {
    if bytes.len() as u64 > MAX_SNAPSHOT_BYTES {
        return Err(corrupt("snapshot exceeds maximum allowed byte size"));
    }
    if bytes.len() < HEADER_LEN {
        return Err(corrupt("snapshot truncated before header"));
    }
    if &bytes[0..8] != SNAPSHOT_MAGIC {
        return Err(corrupt("invalid snapshot magic (expected FLKSNAP\\x01)"));
    }

    let version = u32::from_le_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]);
    if version != SNAPSHOT_FORMAT_VERSION {
        return Err(corrupt(format!(
            "unsupported snapshot format version {version} (expected {SNAPSHOT_FORMAT_VERSION})"
        )));
    }
    let flags = u32::from_le_bytes([bytes[12], bytes[13], bytes[14], bytes[15]]);
    if (flags & !KNOWN_SNAPSHOT_FLAGS_MASK) != 0 {
        return Err(corrupt(format!("unknown snapshot flags 0x{flags:x}")));
    }
    let policy = u32_to_policy(u32::from_le_bytes([bytes[16], bytes[17], bytes[18], bytes[19]]))?;
    let stripe_size =
        u32::from_le_bytes([bytes[20], bytes[21], bytes[22], bytes[23]]) as usize;
    if stripe_size == 0 || stripe_size > MAX_SNAPSHOT_STRIPE_SIZE {
        return Err(corrupt(format!("invalid snapshot stripe size {stripe_size}")));
    }
    let verified_decl_len = u64::from_le_bytes([
        bytes[24], bytes[25], bytes[26], bytes[27], bytes[28], bytes[29], bytes[30], bytes[31],
    ]);
    let payload_len_u64 = u64::from_le_bytes([
        bytes[32], bytes[33], bytes[34], bytes[35], bytes[36], bytes[37], bytes[38], bytes[39],
    ]);
    let toc_count =
        u32::from_le_bytes([bytes[40], bytes[41], bytes[42], bytes[43]]) as usize;
    let stripe_count =
        u32::from_le_bytes([bytes[44], bytes[45], bytes[46], bytes[47]]) as usize;

    if toc_count == 0 || toc_count > 32 {
        return Err(corrupt(format!("invalid snapshot TOC count {toc_count}")));
    }
    let payload_len =
        usize::try_from(payload_len_u64).map_err(|_| corrupt("snapshot payload length overflow"))?;
    let expected_stripes = payload_len.div_ceil(stripe_size).max(1);
    if stripe_count != expected_stripes {
        return Err(corrupt(format!(
            "snapshot stripe count {stripe_count} does not match expected {expected_stripes}"
        )));
    }

    let toc_bytes_len = toc_count
        .checked_mul(TOC_ENTRY_LEN)
        .ok_or_else(|| corrupt("snapshot TOC size overflow"))?;
    let stripes_bytes_len = stripe_count
        .checked_mul(32)
        .ok_or_else(|| corrupt("snapshot stripe table overflow"))?;
    let toc_start = HEADER_LEN;
    let stripes_start = toc_start
        .checked_add(toc_bytes_len)
        .ok_or_else(|| corrupt("snapshot offset overflow"))?;
    let payload_start = stripes_start
        .checked_add(stripes_bytes_len)
        .ok_or_else(|| corrupt("snapshot offset overflow"))?;
    let expected_total = payload_start
        .checked_add(payload_len)
        .ok_or_else(|| corrupt("snapshot total size overflow"))?;
    if bytes.len() != expected_total {
        return Err(corrupt(format!(
            "snapshot byte length {} does not match header total {}",
            bytes.len(),
            expected_total
        )));
    }

    // 1. Authenticate header + TOC + stripe digest table against Merkle root FIRST.
    let mut header_prefix = [0u8; 48];
    header_prefix.copy_from_slice(&bytes[0..48]);
    let mut recorded_root = [0u8; 32];
    recorded_root.copy_from_slice(&bytes[48..80]);

    let toc_slice = &bytes[toc_start..stripes_start];
    let stripes_slice = &bytes[stripes_start..payload_start];
    let mut recorded_stripes = Vec::with_capacity(stripe_count);
    for &d in stripes_slice.as_chunks::<32>().0 {
        recorded_stripes.push(d);
    }

    let actual_root = compute_merkle_root(&header_prefix, toc_slice, &recorded_stripes);
    if actual_root != recorded_root {
        return Err(corrupt("snapshot Merkle root verification failed (tampered header/TOC/stripes)"));
    }

    // 2. Verify all 16 MiB payload stripes in parallel BEFORE deserializing any section!
    let payload_slice = &bytes[payload_start..expected_total];
    let actual_stripes = compute_stripe_digests(payload_slice, stripe_size, threads);
    if actual_stripes != recorded_stripes {
        return Err(corrupt(
            "snapshot payload stripe SHA-256 verification failed (corrupted or tampered payload)",
        ));
    }

    // 3. Parse and validate TOC section spans.
    let mut sec_spans: [Option<(usize, usize)>; NUM_SECTIONS + 1] = [None; NUM_SECTIONS + 1];
    let mut toc_reader = Reader::new(toc_slice);
    for _ in 0..toc_count {
        let sec_id = toc_reader.read_u32()? as usize;
        let off_u64 = toc_reader.read_u64()?;
        let len_u64 = toc_reader.read_u64()?;
        if sec_id == 0 || sec_id > NUM_SECTIONS {
            return Err(corrupt(format!("unknown snapshot section id {sec_id}")));
        }
        if sec_spans[sec_id].is_some() {
            return Err(corrupt(format!("duplicate snapshot section id {sec_id}")));
        }
        let off = usize::try_from(off_u64).map_err(|_| corrupt("section offset overflow"))?;
        let len = usize::try_from(len_u64).map_err(|_| corrupt("section length overflow"))?;
        let end = off
            .checked_add(len)
            .ok_or_else(|| corrupt("section end overflow"))?;
        if end > payload_slice.len() {
            return Err(corrupt(format!("snapshot section {sec_id} out of bounds")));
        }
        sec_spans[sec_id] = Some((off, end));
    }
    let section = |id: usize| -> Result<&[u8], KernelError> {
        let (s, e) = sec_spans[id]
            .ok_or_else(|| corrupt(format!("missing required snapshot section {id}")))?;
        Ok(&payload_slice[s..e])
    };

    // Section 1: METADATA
    let (modules, provenance) = {
        let mut r = Reader::new(section(SEC_METADATA as usize)?);
        let nm = r.read_u32()? as usize;
        let mut modules = r.alloc_vec(nm, 4)?;
        for _ in 0..nm {
            modules.push(r.read_string()?);
        }
        let np = r.read_u32()? as usize;
        let mut provenance = r.alloc_vec(np, 24)?;
        for _ in 0..np {
            let module = r.read_string()?;
            let kind = r.read_string()?;
            let ext = r.read_string()?;
            let p_bytes = r.read_u64()?;
            let sha256 = r.read_string()?;
            provenance.push(SnapshotInputProvenance {
                module,
                kind,
                ext,
                bytes: p_bytes,
                sha256,
            });
        }
        r.finish()?;
        (modules, provenance)
    };

    // Section 2: NAMES
    let names = {
        let mut r = Reader::new(section(SEC_NAMES as usize)?);
        let n = r.read_u32()? as usize;
        let mut out = r.alloc_vec(n, 1)?;
        for _ in 0..n {
            match r.read_u8()? {
                0 => out.push(NameNode::Anonymous),
                1 => {
                    let parent = NameId(r.read_u32()?);
                    let s = r.read_boxed_str()?;
                    out.push(NameNode::Str { parent, s });
                }
                2 => {
                    let parent = NameId(r.read_u32()?);
                    let num = r.read_u64()?;
                    out.push(NameNode::Num { parent, n: num });
                }
                t => return Err(corrupt(format!("invalid NameNode tag {t}"))),
            }
        }
        r.finish()?;
        out
    };

    // Section 3: LEVELS
    let levels = {
        let mut r = Reader::new(section(SEC_LEVELS as usize)?);
        let n = r.read_u32()? as usize;
        let mut out = r.alloc_vec(n, 1)?;
        for _ in 0..n {
            match r.read_u8()? {
                0 => out.push(LevelNode::Zero),
                1 => out.push(LevelNode::Succ(LevelId(r.read_u32()?))),
                2 => {
                    let a = LevelId(r.read_u32()?);
                    let b = LevelId(r.read_u32()?);
                    out.push(LevelNode::Max(a, b));
                }
                3 => {
                    let a = LevelId(r.read_u32()?);
                    let b = LevelId(r.read_u32()?);
                    out.push(LevelNode::IMax(a, b));
                }
                4 => out.push(LevelNode::Param(NameId(r.read_u32()?))),
                t => return Err(corrupt(format!("invalid LevelNode tag {t}"))),
            }
        }
        r.finish()?;
        out
    };

    // Section 4: EXPRS
    let (expr_hot, expr_uses) = {
        let mut r = Reader::new(section(SEC_EXPRS as usize)?);
        let n = r.read_u32()? as usize;
        let mut hot = r.alloc_vec(n, 18)?;
        let mut uses = r.alloc_vec(n, 18)?;
        for _ in 0..n {
            let tag = u8_to_tag(r.read_u8()?)?;
            let eflags = r.read_u8()?;
            let loose_bvar_range = r.read_u16()?;
            let a = r.read_u32()?;
            let b = r.read_u32()?;
            let c = r.read_u32()?;
            hot.push(ExprHot {
                tag,
                flags: eflags,
                loose_bvar_range,
                a,
                b,
                c,
            });
        }
        for _ in 0..n {
            uses.push(r.read_u16()?);
        }
        r.finish()?;
        (hot, uses)
    };

    // Section 5: COLD_TABLES
    let (cold_binders, cold_levels, cold_bignats, cold_strings) = {
        let mut r = Reader::new(section(SEC_COLD as usize)?);
        let nb = r.read_u32()? as usize;
        let mut binders = r.alloc_vec(nb, 5)?;
        for _ in 0..nb {
            let name = NameId(r.read_u32()?);
            let info = u8_to_binder_info(r.read_u8()?)?;
            binders.push(ColdBinder { name, info });
        }

        let nl = r.read_u32()? as usize;
        let mut clevels = r.alloc_vec(nl, 4)?;
        for _ in 0..nl {
            clevels.push(LevelId(r.read_u32()?));
        }

        let nbig = r.read_u32()? as usize;
        let mut bignats = r.alloc_vec(nbig, 4)?;
        for _ in 0..nbig {
            let raw = r.read_bytes()?;
            bignats.push(BigUint::from_bytes_be(raw));
        }

        let ns = r.read_u32()? as usize;
        let mut strings = r.alloc_vec(ns, 4)?;
        for _ in 0..ns {
            strings.push(r.read_boxed_str()?);
        }
        r.finish()?;
        (binders, clevels, bignats, strings)
    };

    // Section 6: DECLS + DECL_META
    let (decls, decl_meta) = {
        let mut r = Reader::new(section(SEC_DECLS as usize)?);
        let nd = r.read_u32()? as usize;
        let mut ds = r.alloc_vec(nd, 16)?;
        let mut ms = r.alloc_vec(nd, 16)?;
        for _ in 0..nd {
            let d = r.read_decl()?;
            let lam_arity = r.read_u16()?;
            let used_args = r.read_u64()?;
            let body_head = NameId(r.read_u32()?);
            ds.push(d);
            ms.push(DeclMeta {
                lam_arity,
                used_args,
                body_head,
            });
        }
        r.finish()?;
        (ds, ms)
    };
    if decls.len() as u64 != verified_decl_len {
        return Err(corrupt(format!(
            "snapshot decl count {} does not match header verified_decl_len {verified_decl_len}",
            decls.len()
        )));
    }

    // Section 7: IND_BLOCKS
    let inductive_blocks = {
        let mut r = Reader::new(section(SEC_IND_BLOCKS as usize)?);
        let nb = r.read_u32()? as usize;
        let mut out = r.alloc_vec(nb, 24)?;
        for _ in 0..nb {
            out.push(InductiveBlockSpan {
                types_start: r.read_u32()?,
                types_end: r.read_u32()?,
                ctors_start: r.read_u32()?,
                ctors_end: r.read_u32()?,
                recs_start: r.read_u32()?,
                recs_end: r.read_u32()?,
            });
        }
        r.finish()?;
        out
    };

    // Section 8: EXTRA_THEOREMS
    let extra_theorems = {
        let mut r = Reader::new(section(SEC_EXTRA_THEOREMS as usize)?);
        let ne = r.read_u32()? as usize;
        let mut out = r.alloc_vec(ne, 12)?;
        for _ in 0..ne {
            out.push(r.read_decl()?);
        }
        r.finish()?;
        out
    };

    let arena = GlobalArena::from_snapshot_parts(SnapshotArenaParts {
        names,
        levels,
        expr_hot,
        expr_uses,
        cold_binders,
        cold_levels,
        cold_bignats,
        cold_strings,
        decls,
        decl_meta,
        inductive_blocks,
        extra_theorems,
        uninterned_exprs: (flags & SNAPSHOT_FLAG_UNINTERNED_EXPRS) != 0,
    })?;

    let meta = SnapshotMeta {
        policy,
        flags,
        verified_decl_len: arena.decls.len(),
        modules,
        provenance,
        merkle_root_hex: digest_to_hex(&recorded_root),
        stripe_count,
        payload_bytes: payload_len_u64,
    };
    Ok(LoadedSnapshot { arena, meta })
}

// =============================================================================
// Native File I/O & Input Provenance Verification
// =============================================================================

/// Atomically save a verified `GlobalArena` to a `.flksnap` file on disk.
#[cfg(feature = "native-io")]
pub fn save_snapshot_file(
    path: &Path,
    arena: &GlobalArena,
    opts: &SnapshotSaveOptions<'_>,
) -> Result<SnapshotMeta, KernelError> {
    let (bytes, meta) = encode_snapshot_bytes(arena, opts)?;
    write_atomic(path, &bytes)
        .map_err(|e| KernelError::new("SNAPSHOT_IO", format!("failed to write snapshot: {e}")))?;
    Ok(meta)
}

/// Safely open, bound-read, SHA-256 verify, and reconstruct a `.flksnap` snapshot file.
#[cfg(feature = "native-io")]
pub fn load_snapshot_file(path: &Path, threads: usize) -> Result<LoadedSnapshot, KernelError> {
    let (file, meta) = open_regular_file_nofollow(path, "SNAPSHOT_IO")?;
    let bytes = read_open_regular_file_bounded(
        file,
        meta,
        path,
        MAX_SNAPSHOT_BYTES,
        "SNAPSHOT_IO",
        "SNAPSHOT_CORRUPT",
    )?;
    decode_snapshot_bytes(&bytes, threads)
}

/// Re-hash every `.olean` / `.olean.private` / `.olean.server` file recorded in snapshot
/// provenance against the active `OleanSearchPath`, failing closed on any missing file or drift.
#[cfg(feature = "native-io")]
pub fn verify_snapshot_inputs(
    provenance: &[SnapshotInputProvenance],
    search: &OleanSearchPath,
    threads: usize,
) -> Result<usize, KernelError> {
    if provenance.is_empty() {
        return Ok(0);
    }

    let check_one = |p: &SnapshotInputProvenance| -> Result<(), KernelError> {
        let public_path = search.resolve(&p.module).map_err(|e| {
            KernelError::new(
                "SNAPSHOT_INPUT_MISSING",
                format!(
                    "snapshot input module {} ({}) not found on search path: {e}",
                    p.module, p.ext
                ),
            )
        })?;

        let bytes = match p.ext.as_str() {
            "olean" => {
                let (file, meta) =
                    open_regular_file_nofollow(&public_path, "SNAPSHOT_INPUT_MISSING")?;
                read_open_regular_file_bounded(
                    file,
                    meta,
                    &public_path,
                    DEFAULT_MAX_OLEAN_FILE_BYTES,
                    "SNAPSHOT_INPUT_MISSING",
                    "SNAPSHOT_INPUT_DRIFT",
                )?
            }
            "olean.private" | "olean.server" => {
                let Some((file, _)) = open_sibling(&public_path, &p.ext).map_err(|e| {
                    KernelError::new(
                        "SNAPSHOT_INPUT_MISSING",
                        format!("failed opening {} for {}: {e}", p.ext, p.module),
                    )
                })?
                else {
                    return Err(KernelError::new(
                        "SNAPSHOT_INPUT_MISSING",
                        format!(
                            "snapshot input sidecar {}.{} missing on disk",
                            p.module, p.ext
                        ),
                    ));
                };
                let meta = file.metadata().map_err(|e| {
                    KernelError::new(
                        "SNAPSHOT_INPUT_MISSING",
                        format!("failed stat on {}.{}: {e}", p.module, p.ext),
                    )
                })?;
                let sidecar_path = public_path.with_extension(&p.ext);
                read_open_regular_file_bounded(
                    file,
                    meta,
                    &sidecar_path,
                    DEFAULT_MAX_OLEAN_FILE_BYTES,
                    "SNAPSHOT_INPUT_MISSING",
                    "SNAPSHOT_INPUT_DRIFT",
                )?
            }
            other => {
                return Err(KernelError::new(
                    "SNAPSHOT_INPUT_DRIFT",
                    format!("unsupported snapshot provenance ext {other:?} for {}", p.module),
                ));
            }
        };

        if bytes.len() as u64 != p.bytes {
            return Err(KernelError::new(
                "SNAPSHOT_INPUT_DRIFT",
                format!(
                    "snapshot input {} ({}) size mismatch: expected {} bytes, got {}",
                    p.module,
                    p.ext,
                    p.bytes,
                    bytes.len()
                ),
            ));
        }
        let actual_sha = sha256_hex(&bytes);
        if actual_sha != p.sha256 {
            return Err(KernelError::new(
                "SNAPSHOT_INPUT_DRIFT",
                format!(
                    "snapshot input {} ({}) SHA-256 mismatch: expected {}, got {}",
                    p.module, p.ext, p.sha256, actual_sha
                ),
            ));
        }
        Ok(())
    };

    let eff = threads.clamp(1, 64).min(provenance.len());
    if eff <= 1 {
        for p in provenance {
            check_one(p)?;
        }
        return Ok(provenance.len());
    }

    let next = AtomicUsize::new(0);
    let first_err: Mutex<Option<(usize, KernelError)>> = Mutex::new(None);
    std::thread::scope(|scope| {
        let mut joins = Vec::with_capacity(eff);
        for _ in 0..eff {
            let next = &next;
            let first_err = &first_err;
            let check_one = &check_one;
            joins.push(scope.spawn(move || loop {
                let idx = next.fetch_add(1, Ordering::Relaxed);
                if idx >= provenance.len() {
                    break;
                }
                if first_err.lock().expect("err lock").is_some() {
                    break;
                }
                if let Err(err) = check_one(&provenance[idx]) {
                    let mut guard = first_err.lock().expect("err lock");
                    if guard.as_ref().is_none_or(|(prev, _)| idx < *prev) {
                        *guard = Some((idx, err));
                    }
                    break;
                }
            }));
        }
        for j in joins {
            let _ = j.join();
        }
    });
    if let Some((_, err)) = first_err.into_inner().expect("err lock") {
        return Err(err);
    }
    Ok(provenance.len())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::decl::CheckConfig;
    use crate::kernel::{check_arena_v2, V2Session};
    use crate::types::{FVarId, KernelOutcome};

    fn sample_rich_arena(uninterned: bool) -> GlobalArena {
        let mut a = if uninterned {
            GlobalArena::new_uninterned()
        } else {
            GlobalArena::new()
        };
        let u_name = a.intern_name_str(NameId::ANONYMOUS, "u");
        let n_num = a.intern_name_num(u_name, 7);
        let u_lv = a.intern_level(LevelNode::Param(u_name));
        let l1 = a.intern_level(LevelNode::Succ(LevelId::ZERO));
        let max_lv = a.intern_level(LevelNode::Max(u_lv, l1));
        let _imax_lv = a.intern_level(LevelNode::IMax(l1, u_lv));

        let prop = a.push_uninterned_sort(LevelId::ZERO);
        let type0 = a.push_uninterned_sort(l1);
        let sort_max = a.push_uninterned_sort(max_lv);
        let p_name = a.intern_name_str(NameId::ANONYMOUS, "P");
        let p_const = a.push_uninterned_const(p_name, &[]);
        let b0 = a.push_uninterned_bvar(0);
        let lam_id = a.push_uninterned_lam(u_name, p_const, b0, BinderInfo::Implicit);
        let pi_id = a.push_uninterned_forall(n_num, p_const, p_const, BinderInfo::InstImplicit);
        let _let_e = a.push_uninterned_let(NameId::ANONYMOUS, type0, prop, b0, true);
        let _nat_small = a.push_uninterned_nat_u64(123_456_789);
        let _nat_big = a.push_uninterned_nat_big(&BigUint::from(1u128 << 100));
        let _str_lit = a.push_uninterned_str("hello-flksnap");
        let _mdata = a.push_uninterned_mdata(p_const);
        let _proj = a.push_uninterned_proj(p_name, 0, p_const);
        let _fvar = a.push_uninterned_fvar(FVarId(3));

        a.push_decl(Decl::Axiom {
            name: p_name,
            level_params: Box::new([]),
            ty: prop,
            is_unsafe: false,
        });
        let def_name = a.intern_name_str(NameId::ANONYMOUS, "my_id");
        a.push_decl(Decl::Definition {
            name: def_name,
            level_params: Box::new([]),
            ty: pi_id,
            val: lam_id,
            hints: ReducibilityHints::Regular(2),
            safety: DefinitionSafety::Safe,
            all: Box::new([def_name]),
        });
        let thm_name = a.intern_name_str(NameId::ANONYMOUS, "my_thm");
        a.push_decl(Decl::Theorem {
            name: thm_name,
            level_params: Box::new([]),
            ty: pi_id,
            val: lam_id,
            all: Box::new([thm_name]),
        });
        let opq_name = a.intern_name_str(NameId::ANONYMOUS, "my_opq");
        a.push_decl(Decl::Opaque {
            name: opq_name,
            level_params: Box::new([]),
            ty: pi_id,
            val: lam_id,
            is_unsafe: false,
            all: Box::new([opq_name]),
        });
        let poly_name = a.intern_name_str(NameId::ANONYMOUS, "poly_ax");
        a.push_decl(Decl::Axiom {
            name: poly_name,
            level_params: Box::new([u_name]),
            ty: sort_max,
            is_unsafe: false,
        });
        a.extra_theorems.push(Decl::Theorem {
            name: thm_name,
            level_params: Box::new([]),
            ty: pi_id,
            val: lam_id,
            all: Box::new([thm_name]),
        });
        a
    }

    #[test]
    fn snapshot_roundtrip_all_tables_and_v2_session_restore() {
        for uninterned in [false, true] {
            let arena = sample_rich_arena(uninterned);
            let modules = vec!["Test.Base".to_string()];
            let provenance = vec![SnapshotInputProvenance {
                module: "Test.Base".to_string(),
                kind: "olean".to_string(),
                ext: "olean".to_string(),
                bytes: 1234,
                sha256: "a".repeat(64),
            }];
            let opts = SnapshotSaveOptions {
                policy: CheckPolicy::OleanLibrary,
                flags: SNAPSHOT_FLAG_PUBLIC_ONLY,
                modules: &modules,
                provenance: &provenance,
                threads: 2,
            };
            let (bytes, save_meta) = encode_snapshot_bytes(&arena, &opts).unwrap();
            let loaded = decode_snapshot_bytes(&bytes, 2).unwrap();

            assert_eq!(loaded.meta, save_meta);
            assert_eq!(loaded.arena.names, arena.names);
            assert_eq!(loaded.arena.levels, arena.levels);
            assert_eq!(loaded.arena.expr_hot, arena.expr_hot);
            assert_eq!(loaded.arena.expr_uses, arena.expr_uses);
            assert_eq!(loaded.arena.cold_binders, arena.cold_binders);
            assert_eq!(loaded.arena.cold_levels, arena.cold_levels);
            assert_eq!(loaded.arena.cold_bignats, arena.cold_bignats);
            assert_eq!(loaded.arena.cold_strings, arena.cold_strings);
            assert_eq!(loaded.arena.decl_meta, arena.decl_meta);
            assert_eq!(loaded.arena.decl_by_name, arena.decl_by_name);
            assert_eq!(loaded.arena.inductive_blocks, arena.inductive_blocks);
            assert_eq!(loaded.arena.extra_theorems.len(), arena.extra_theorems.len());
            assert_eq!(loaded.arena.is_uninterned_exprs(), uninterned);

            // Re-verifying the restored arena and restoring a V2Session both succeed!
            let (out, _) = check_arena_v2(
                &loaded.arena,
                CheckConfig {
                    num_threads: 1,
                    policy: CheckPolicy::StrictArena,
                    ..CheckConfig::default()
                },
            );
            assert!(matches!(out, KernelOutcome::Accepted), "{out:?}");

            let (session_res, _) = V2Session::from_verified_snapshot(
                &loaded.arena,
                CheckConfig {
                    num_threads: 1,
                    policy: CheckPolicy::OleanLibrary,
                    ..CheckConfig::default()
                },
            );
            let session = session_res.expect("verified snapshot session restores cleanly");
            assert_eq!(session.verified_decl_len(), loaded.arena.decls.len());
        }
    }

    #[test]
    fn snapshot_rejects_single_bit_tamper_truncation_and_bad_version() {
        let arena = sample_rich_arena(true);
        let opts = SnapshotSaveOptions {
            policy: CheckPolicy::StrictArena,
            flags: 0,
            modules: &[],
            provenance: &[],
            threads: 1,
        };
        let (bytes, _) = encode_snapshot_bytes(&arena, &opts).unwrap();

        // 1. Flip 1 bit in magic/header/TOC/stripe table/payload -> EVERY one rejected!
        let probe_positions = [
            0,                        // magic
            16,                       // policy in header
            50,                       // merkle root
            HEADER_LEN + 2,           // TOC
            HEADER_LEN + NUM_SECTIONS * TOC_ENTRY_LEN + 5, // stripe table
            bytes.len() - 1,          // last byte of payload
            bytes.len() / 2,          // middle of payload
        ];
        for pos in probe_positions {
            let mut tampered = bytes.clone();
            tampered[pos] ^= 0x01;
            let err = decode_snapshot_bytes(&tampered, 2).unwrap_err();
            assert_eq!(err.code, "SNAPSHOT_CORRUPT", "pos={pos}: {err}");
        }

        // 2. Truncation and trailing bytes rejected.
        let err_trunc = decode_snapshot_bytes(&bytes[..bytes.len() - 1], 1).unwrap_err();
        assert_eq!(err_trunc.code, "SNAPSHOT_CORRUPT");
        let mut extended = bytes.clone();
        extended.push(0);
        let err_ext = decode_snapshot_bytes(&extended, 1).unwrap_err();
        assert_eq!(err_ext.code, "SNAPSHOT_CORRUPT");

        // 3. Version mismatch rejected.
        let mut bad_ver = bytes;
        bad_ver[8..12].copy_from_slice(&2u32.to_le_bytes());
        let err_ver = decode_snapshot_bytes(&bad_ver, 1).unwrap_err();
        assert_eq!(err_ver.code, "SNAPSHOT_CORRUPT");
    }

    #[test]
    fn snapshot_multi_stripe_parallel_sha256_matches_single_thread() {
        let arena = sample_rich_arena(true);
        let opts_1t = SnapshotSaveOptions {
            policy: CheckPolicy::OleanLibrary,
            flags: 0,
            modules: &["Multi.Stripe".to_string()],
            provenance: &[],
            threads: 1,
        };
        let opts_4t = SnapshotSaveOptions {
            threads: 4,
            ..opts_1t.clone()
        };
        // Force multiple stripes using a 128-byte stripe size!
        let (b1, m1) = encode_snapshot_bytes_with_stripe_size(&arena, &opts_1t, 128).unwrap();
        let (b4, m4) = encode_snapshot_bytes_with_stripe_size(&arena, &opts_4t, 128).unwrap();
        assert!(m1.stripe_count >= 4, "expected multiple stripes, got {}", m1.stripe_count);
        assert_eq!(b1, b4);
        assert_eq!(m1, m4);

        let loaded = decode_snapshot_bytes(&b4, 4).unwrap();
        assert_eq!(loaded.meta.merkle_root_hex, m1.merkle_root_hex);
        assert_eq!(loaded.arena.decls.len(), arena.decls.len());
    }

    #[cfg(feature = "native-io")]
    #[test]
    fn snapshot_file_save_load_and_verify_inputs_detects_drift() {
        let tmp = std::env::temp_dir().join(format!(
            "flk_snap_test_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        std::fs::create_dir_all(&tmp).unwrap();
        let olean_path = tmp.join("SnapMod.olean");
        let priv_path = tmp.join("SnapMod.olean.private");
        let snap_path = tmp.join("base.flksnap");

        let pub_bytes = b"dummy-olean-public-content";
        let priv_bytes = b"dummy-olean-private-content";
        std::fs::write(&olean_path, pub_bytes).unwrap();
        std::fs::write(&priv_path, priv_bytes).unwrap();

        let provenance = vec![
            SnapshotInputProvenance {
                module: "SnapMod".to_string(),
                kind: "olean".to_string(),
                ext: "olean".to_string(),
                bytes: pub_bytes.len() as u64,
                sha256: sha256_hex(pub_bytes),
            },
            SnapshotInputProvenance {
                module: "SnapMod".to_string(),
                kind: "olean_private".to_string(),
                ext: "olean.private".to_string(),
                bytes: priv_bytes.len() as u64,
                sha256: sha256_hex(priv_bytes),
            },
        ];
        let arena = sample_rich_arena(true);
        let opts = SnapshotSaveOptions {
            policy: CheckPolicy::OleanLibrary,
            flags: 0,
            modules: &["SnapMod".to_string()],
            provenance: &provenance,
            threads: 2,
        };
        let saved = save_snapshot_file(&snap_path, &arena, &opts).unwrap();
        let loaded = load_snapshot_file(&snap_path, 2).unwrap();
        assert_eq!(loaded.meta, saved);

        let search = OleanSearchPath::new([&tmp]);
        assert_eq!(verify_snapshot_inputs(&loaded.meta.provenance, &search, 2).unwrap(), 2);

        // Mutate 1 byte in `.olean.private` -> MUST reject with SNAPSHOT_INPUT_DRIFT!
        let mut drifted = priv_bytes.to_vec();
        drifted[0] ^= 0xFF;
        std::fs::write(&priv_path, &drifted).unwrap();
        let err_drift = verify_snapshot_inputs(&loaded.meta.provenance, &search, 2).unwrap_err();
        assert_eq!(err_drift.code, "SNAPSHOT_INPUT_DRIFT", "{err_drift}");

        // Delete `.olean.private` -> MUST reject with SNAPSHOT_INPUT_MISSING!
        std::fs::remove_file(&priv_path).unwrap();
        let err_missing = verify_snapshot_inputs(&loaded.meta.provenance, &search, 2).unwrap_err();
        assert_eq!(err_missing.code, "SNAPSHOT_INPUT_MISSING", "{err_missing}");

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn issue320_snapshot_rejects_resigned_semantic_cache_forgeries_duplicate_decls_and_bad_ind_blocks() {
        let opts = SnapshotSaveOptions {
            policy: CheckPolicy::StrictArena,
            flags: 0,
            modules: &["RedTeam.Snap".to_string()],
            provenance: &[],
            threads: 1,
        };

        // 1. Tampered `expr_uses` (clear free-bvar bit on BVar(0)) re-signed with valid Merkle root.
        {
            let mut arena = sample_rich_arena(true);
            let b0_idx = arena
                .expr_hot
                .iter()
                .position(|e| e.tag == ExprTag::BVar)
                .unwrap();
            arena.expr_uses[b0_idx] = 0;
            let (bytes, _) = encode_snapshot_bytes(&arena, &opts).unwrap();
            let err = decode_snapshot_bytes(&bytes, 1).unwrap_err();
            assert_eq!(err.code, "SNAPSHOT_CORRUPT");
            assert!(err.detail.contains("expr_uses"), "{err}");
        }

        // 2. Tampered `loose_bvar_range` (forge open term as closed) re-signed with valid Merkle root.
        {
            let mut arena = sample_rich_arena(true);
            let b0_idx = arena
                .expr_hot
                .iter()
                .position(|e| e.tag == ExprTag::BVar)
                .unwrap();
            arena.expr_hot[b0_idx].loose_bvar_range = 0;
            let (bytes, _) = encode_snapshot_bytes(&arena, &opts).unwrap();
            let err = decode_snapshot_bytes(&bytes, 1).unwrap_err();
            assert_eq!(err.code, "SNAPSHOT_CORRUPT");
            assert!(err.detail.contains("loose_bvar_range"), "{err}");
        }

        // 3. Tampered `ExprHot::flags` (strip HAS_LEVEL_PARAM or HAS_FVAR) re-signed with valid Merkle root.
        {
            let mut arena = sample_rich_arena(true);
            let sort_param_idx = arena
                .expr_hot
                .iter()
                .position(|e| e.tag == ExprTag::Sort && e.flags != 0)
                .unwrap();
            arena.expr_hot[sort_param_idx].flags = 0;
            let (bytes, _) = encode_snapshot_bytes(&arena, &opts).unwrap();
            let err = decode_snapshot_bytes(&bytes, 1).unwrap_err();
            assert_eq!(err.code, "SNAPSHOT_CORRUPT");
            assert!(err.detail.contains("flags"), "{err}");
        }

        // 4. Tampered `decl_meta` (forge `used_args = 0` on `my_id = fun x => x`).
        {
            let mut arena = sample_rich_arena(true);
            let def_idx = arena
                .decls
                .iter()
                .position(|d| matches!(d, Decl::Definition { .. }))
                .unwrap();
            arena.decl_meta[def_idx].used_args = 0;
            let (bytes, _) = encode_snapshot_bytes(&arena, &opts).unwrap();
            let err = decode_snapshot_bytes(&bytes, 1).unwrap_err();
            assert_eq!(err.code, "SNAPSHOT_CORRUPT");
            assert!(err.detail.contains("decl_meta"), "{err}");
        }

        // 5. Duplicate declaration name inside `decls`.
        {
            let mut arena = sample_rich_arena(true);
            let dup = arena.decls[0].clone();
            arena.push_decl(dup);
            let (bytes, _) = encode_snapshot_bytes(&arena, &opts).unwrap();
            let err = decode_snapshot_bytes(&bytes, 1).unwrap_err();
            assert_eq!(err.code, "SNAPSHOT_CORRUPT");
            assert!(err.detail.contains("duplicate declaration name"), "{err}");
        }

        // 6. Malformed `inductive_blocks` span covering an Axiom instead of Decl::Inductive.
        {
            let mut arena = sample_rich_arena(true);
            arena.inductive_blocks.push(InductiveBlockSpan {
                types_start: 0,
                types_end: 1,
                ctors_start: 1,
                ctors_end: 1,
                recs_start: 1,
                recs_end: 1,
            });
            let (bytes, _) = encode_snapshot_bytes(&arena, &opts).unwrap();
            let err = decode_snapshot_bytes(&bytes, 1).unwrap_err();
            assert_eq!(err.code, "SNAPSHOT_CORRUPT");
            assert!(err.detail.contains("non-Inductive"), "{err}");
        }

        // 7. Non-theorem entry smuggled into `extra_theorems`.
        {
            let mut arena = sample_rich_arena(true);
            let ax = arena.decls[0].clone();
            arena.extra_theorems.push(ax);
            let (bytes, _) = encode_snapshot_bytes(&arena, &opts).unwrap();
            let err = decode_snapshot_bytes(&bytes, 1).unwrap_err();
            assert_eq!(err.code, "SNAPSHOT_CORRUPT");
            assert!(err.detail.contains("non-theorem"), "{err}");
        }
    }
}
