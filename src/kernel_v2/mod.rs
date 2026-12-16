//! `kernel_v2`: Single-Value-Domain Lean 4 Type Checker.
//!
//! Architecture highlights:
//! - **Hot/Cold separation**: Compact 8-byte hot `SrcExpr` over untouched
//!   `GlobalArena` cold tables (`cold_binders`, `BinderInfo`, `names`).
//! - **Unified persistent `Val` domain**: Zero `ExprPool <-> NbeArena` readback
//!   or rollback churn; `infer`, `check`, `whnf`, `eq`, `quot`, and `inductive`
//!   all execute in one hash-consed `Val` space.
//! - **Zero-hash flat `Memo[v]`**: 20-byte parallel array storing
//!   `{ty, core, wh, delta, top}` indexed directly by `V = u32`.
//! - **Hybrid stack execution**: Inline telescope/chain peeling (`Let`/`Lam`/`Pi`/`App`)
//!   plus native recursion for shallow depths (`< 256`) and heap-backed iterative
//!   fallback for deep trees, keeping stack usage safe on Windows and WASM32.
//! - **Parallel inductive & declaration verification**: Lock-free group chunk
//!   scheduler over immutable `ProgramView<'a>` with zero serial Stage 1 bottleneck.

mod capture;
mod compute;
mod equality;
mod index;
mod inductive;
mod infer;
mod level;
mod locals;
mod nat;
mod quot;
mod readback;
mod reduce;
mod source;

use std::ops::{Deref, DerefMut};
#[cfg(feature = "native-io")]
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::Duration;
#[cfg(feature = "native-io")]
use std::time::Instant;

use num_bigint::BigUint;
use rustc_hash::{FxHashMap as Map, FxHashSet as Set};

use crate::arena::intern::GlobalArena;
use crate::kernel::decl::{CheckConfig, CheckStats};
use crate::types::{KernelError, KernelOutcome};

use self::capture::Captures;
use self::compute::SharedNaturals;
use self::index::{fold, mix, Index, ValueCache};
use self::level::{Levels, U};
use self::locals::{absent, mark, merge};
use self::nat::Primitives;
use self::readback::format_name;
use self::source::{
    DeclEntry, DeclKind, List, Name, ProgramView, BVAR_MASK, E, NAT_COLD_BIG, NAT_INLINE_U32,
    NAT_TABLE_U64, TAG_APP, TAG_BVAR, TAG_CONST, TAG_FVAR, TAG_LAM, TAG_LET, TAG_NAT, TAG_PI,
    TAG_PROJ, TAG_SORT, TAG_STR,
};

pub(crate) type V = u32;
pub(crate) type Env = u32;

/// High bit distinguishing:
/// - In `Scope(tag, body)`: `tag & ABS != 0` => abstracted local `x = tag & !ABS`;
///   `tag & ABS == 0` => delayed source expression `e = tag` with `env = body`.
/// - In `Memo::ty`: `ty & ABS != 0` => conversion-only `known_type` (cannot bypass `infer`).
/// - In `Val::Local(id, _)`: `id & ABS != 0` => unconditionally unique local token.
/// - In `Val::Big(idx)`: `idx & ABS != 0` => source `GlobalArena::cold_bignats[idx & !ABS]`.
pub(crate) const ABS: u32 = 1 << 31;

/// Maximum native Rust recursion depth before switching to heap-backed iteration.
/// Keeps peak stack usage well under 1 MiB in release (Windows/WASM-safe) and
/// under 2 MiB in unoptimized debug test threads.
#[cfg(debug_assertions)]
pub(crate) const NATIVE_DEPTH_LIMIT: u32 = 48;
#[cfg(not(debug_assertions))]
pub(crate) const NATIVE_DEPTH_LIMIT: u32 = 96;

/// Hard semantic depth cap (even on heap-backed iteration) to guard pathological inputs.
pub(crate) const MAX_SEMANTIC_DEPTH: u32 = 65_536;

/// Stack-inline small argument list (zero unsafe, zero external crates).
#[derive(Clone, Debug)]
pub(crate) enum SmallArgs {
    Inline { buf: [V; 8], len: u8 },
    Heap(Vec<V>),
}

impl Default for SmallArgs {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl SmallArgs {
    #[inline(always)]
    pub(crate) const fn new() -> Self {
        Self::Inline {
            buf: [0; 8],
            len: 0,
        }
    }

    #[inline(always)]
    pub(crate) fn from_slice(xs: &[V]) -> Self {
        if xs.len() <= 8 {
            let mut buf = [0u32; 8];
            buf[..xs.len()].copy_from_slice(xs);
            Self::Inline {
                buf,
                len: xs.len() as u8,
            }
        } else {
            Self::Heap(xs.to_vec())
        }
    }

    #[inline(always)]
    pub(crate) fn push(&mut self, v: V) {
        match self {
            Self::Inline { buf, len } => {
                let l = *len as usize;
                if l < 8 {
                    buf[l] = v;
                    *len = (l + 1) as u8;
                } else {
                    let mut vec = Vec::with_capacity(16);
                    vec.extend_from_slice(buf);
                    vec.push(v);
                    *self = Self::Heap(vec);
                }
            }
            Self::Heap(vec) => vec.push(v),
        }
    }

    #[inline]
    pub(crate) fn extend_from_slice(&mut self, xs: &[V]) {
        if xs.is_empty() {
            return;
        }
        match self {
            Self::Inline { buf, len } => {
                let l = *len as usize;
                if l + xs.len() <= 8 {
                    buf[l..l + xs.len()].copy_from_slice(xs);
                    *len = (l + xs.len()) as u8;
                } else {
                    let mut vec = Vec::with_capacity((l + xs.len()).max(16));
                    vec.extend_from_slice(&buf[..l]);
                    vec.extend_from_slice(xs);
                    *self = Self::Heap(vec);
                }
            }
            Self::Heap(vec) => vec.extend_from_slice(xs),
        }
    }

    #[inline]
    pub(crate) fn to_vec(&self) -> Vec<V> {
        self.deref().to_vec()
    }
}

impl Deref for SmallArgs {
    type Target = [V];

    #[inline(always)]
    fn deref(&self) -> &[V] {
        match self {
            Self::Inline { buf, len } => &buf[..(*len as usize)],
            Self::Heap(vec) => vec.as_slice(),
        }
    }
}

impl DerefMut for SmallArgs {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut [V] {
        match self {
            Self::Inline { buf, len } => &mut buf[..(*len as usize)],
            Self::Heap(vec) => vec.as_mut_slice(),
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) enum V2Error {
    Invalid(KernelError),
    Declined(String),
    BudgetExhausted,
}

impl V2Error {
    #[inline]
    pub(crate) fn invalid(code: &'static str, detail: impl Into<String>) -> Self {
        Self::Invalid(KernelError::new(code, detail))
    }

    #[inline]
    pub(crate) fn declined(detail: impl Into<String>) -> Self {
        Self::Declined(detail.into())
    }

    pub(crate) fn at(self, decl_name: &str) -> Self {
        match self {
            Self::Invalid(mut e) => {
                if !e.detail.starts_with(decl_name) {
                    e.detail = format!("{decl_name}: {}", e.detail);
                }
                Self::Invalid(e)
            }
            Self::Declined(msg) => Self::Declined(format!("{decl_name}: {msg}")),
            Self::BudgetExhausted => Self::BudgetExhausted,
        }
    }

    pub(crate) fn into_outcome(self) -> KernelOutcome {
        match self {
            Self::Invalid(e) => KernelOutcome::Rejected(e),
            Self::Declined(s) => KernelOutcome::Declined(s),
            Self::BudgetExhausted => KernelOutcome::Declined("speculation budget exhausted".into()),
        }
    }
}

pub(crate) type R<T> = Result<T, V2Error>;

/// Either a delayed source closure `Scope(body_src_e, env)` (`0 & ABS == 0`),
/// or a checked value abstracted over a local `Scope(ABS | local_v, body_v)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Scope(pub(crate) u32, pub(crate) u32);

/// Unified hash-consed kernel value node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Val {
    Sort(U),
    Local(u32, V),
    Const(Name, List),
    App(V, u32, u32),
    Pi(V, Scope),
    Lam(V, Scope),
    Let(V, V, V),
    Proj(Name, u32, V),
    Small(u64),
    Big(u32),
    Str(u32),
}

/// Persistent lexical environment node with 8-way inline jump table (`jump[0] = self`,
/// `jump[1] = parent`, `jump[8] = 8th ancestor`) for O(1) near `BVar` lookup.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Binding {
    pub(crate) slot: V,
    pub(crate) sub: u32,
    pub(crate) jump: [Env; 9],
    pub(crate) pad: Env,
    pub(crate) top: u32,
}

/// 20-byte zero-hash flat per-value memoization slot indexed directly by `V`.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Memo {
    pub(crate) ty: V,
    pub(crate) core: V,
    pub(crate) wh: V,
    pub(crate) delta: V,
    pub(crate) top: u32,
}

const _: () = assert!(std::mem::size_of::<Memo>() == 20);

pub(crate) struct Heap {
    pub(crate) val: Vec<Val>,
    pub(crate) args: Vec<V>,
    pub(crate) memo: Vec<Memo>,
    pub(crate) ids: Index,
    pub(crate) env: Vec<Binding>,
    pub(crate) roots: Vec<Env>,
    pub(crate) captures: Captures,
    pub(crate) eids: Index,
    pub(crate) eval: ValueCache,
    pub(crate) replaced: Map<(V, V, V), V>,
    pub(crate) big: Vec<BigUint>,
    pub(crate) big_bytes: usize,
    pub(crate) equal: Map<(V, V), bool>,
    pub(crate) checked_binders: Map<V, V>,
    pub(crate) levels: Levels,
    pub(crate) unique: u32,
}

impl Default for Heap {
    fn default() -> Self {
        Self::new()
    }
}

impl Heap {
    pub(crate) fn new() -> Self {
        let mut s = Self {
            val: Vec::with_capacity(4096),
            args: Vec::with_capacity(8192),
            memo: Vec::with_capacity(4096),
            ids: Index::default(),
            env: Vec::with_capacity(2048),
            roots: Vec::with_capacity(64),
            captures: Captures::default(),
            eids: Index::default(),
            eval: ValueCache::default(),
            replaced: Map::default(),
            big: Vec::new(),
            big_bytes: 0,
            equal: Map::default(),
            checked_binders: Map::default(),
            levels: Levels::new(),
            unique: 0,
        };
        s.init();
        s
    }

    fn init(&mut self) {
        // ID 0: reserved empty sentinel (`Sort(0)` never returned by `v()`).
        self.val.push(Val::Sort(0));
        self.memo.push(Memo::default());
        // ID 1: canonical `Sort(0)` (`Prop`), also used as the closed unused-slot pad.
        let _ = self.ids.insert(&self.val, Val::Sort(0));
        self.val.push(Val::Sort(0));
        self.memo.push(Memo::default());
        // Env 0: empty root environment with empty universe substitution `sub = 0`.
        self.roots.push(0);
        self.env.push(Binding {
            slot: 0,
            jump: [0; 9],
            sub: 0,
            pad: 0,
            top: 0,
        });
    }

    pub(crate) fn clear(&mut self) {
        if self.val.len() > 700_000 || self.env.len() > 1_400_000 {
            *self = Self::new();
            return;
        }
        self.env.clear();
        self.val.clear();
        self.memo.clear();
        self.ids.clear();
        self.eids.clear();
        self.eval.clear();
        self.roots.clear();
        self.captures.clear();
        self.args.clear();
        self.replaced.clear();
        self.big_bytes = 0;
        self.big.clear();
        self.equal.clear();
        self.checked_binders.clear();
        self.levels = Levels::new();
        self.unique = 0;
        self.init();
    }
}

pub(crate) struct Check<'a> {
    pub(crate) p: &'a ProgramView<'a>,
    pub(crate) h: Heap,
    pub(crate) limit: u32,
    pub(crate) prim: Primitives,
    pub(crate) naturals: &'a SharedNaturals,
    pub(crate) depth: u32,
    pub(crate) steps: u64,
    pub(crate) budget: u64,
}

impl<'a> Check<'a> {
    pub(crate) fn new(p: &'a ProgramView<'a>, prim: Primitives, naturals: &'a SharedNaturals) -> Self {
        Self {
            p,
            h: Heap::new(),
            limit: 0,
            prim,
            naturals,
            depth: 0,
            steps: 0,
            budget: u64::MAX,
        }
    }

    #[inline(always)]
    pub(crate) fn big(&self, i: u32) -> &BigUint {
        if (i & ABS) != 0 {
            &self.p.big[(i & !ABS) as usize]
        } else {
            &self.h.big[i as usize]
        }
    }

    #[inline(always)]
    pub(crate) fn node(&self, v: V) -> Val {
        self.h.val[v as usize]
    }

    #[inline(always)]
    pub(crate) fn top(&self, v: V) -> u32 {
        self.h.memo[v as usize].top
    }

    #[inline(always)]
    pub(crate) fn scope_top(&self, s: Scope) -> u32 {
        if (s.0 & ABS) != 0 {
            merge(self.top(s.1), self.top(s.0 & !ABS))
        } else {
            self.h.env[s.1 as usize].top
        }
    }

    #[inline(always)]
    pub(crate) fn v(&mut self, t: Val) -> V {
        if let Some(existing) = self.h.ids.insert(&self.h.val, t) {
            return existing;
        }
        let id = self.h.val.len();
        assert!(id < ABS as usize, "value ID overlaps abstraction tag");
        let top = match t {
            Val::Local(i, ty) => merge(self.top(ty), mark(i)),
            Val::App(..) => unreachable!("App nodes must be created via reg()"),
            Val::Proj(_, _, x) => self.top(x),
            Val::Pi(d, s) | Val::Lam(d, s) => merge(self.top(d), self.scope_top(s)),
            Val::Let(d, x, b) => merge(merge(self.top(d), self.top(x)), self.top(b)),
            Val::Sort(_) | Val::Const(..) | Val::Small(_) | Val::Big(_) | Val::Str(_) => 0,
        };
        self.h.memo.push(Memo {
            top,
            ..Memo::default()
        });
        self.h.val.push(t);
        id as V
    }

    #[inline(always)]
    pub(crate) fn app(&mut self, f: V, arg: V) -> V {
        self.apps(f, &[arg])
    }

    #[inline(always)]
    pub(crate) fn apps(&mut self, f: V, xs: &[V]) -> V {
        if xs.is_empty() {
            return f;
        }
        if let Val::App(g, ..) = self.node(f) {
            let mut args = self.args(f);
            args.extend_from_slice(xs);
            return self.reg(g, &args);
        }
        self.reg(f, xs)
    }

    #[inline(always)]
    fn fixed<const N: usize>(&mut self, f: V, xs: &[V; N]) -> V {
        if matches!(self.node(f), Val::App(..)) {
            return self.apps(f, xs);
        }
        self.reg(f, xs)
    }

    #[inline(always)]
    pub(crate) fn reg(&mut self, f: V, xs: &[V]) -> V {
        let mut h = f;
        for &x in xs {
            h = fold(h, x);
        }
        let n = u32::try_from(xs.len()).expect("application arity overflow");
        let vals = &self.h.val;
        let args = &self.h.args;
        let id = vals.len();
        if let Some(existing) = self.h.ids.register(id, mix(h, n), |j| {
            matches!(vals[j], Val::App(g, start, k)
                if f == g && n == k && *xs == args[start as usize..][..k as usize])
        }) {
            return existing;
        }
        let mut top = self.top(f);
        for &x in xs {
            top = merge(top, self.top(x));
        }
        assert!(id < ABS as usize, "value ID overlaps abstraction tag");
        let start = u32::try_from(self.h.args.len()).expect("argument slice offset overflow");
        self.h.args.extend_from_slice(xs);
        self.h.val.push(Val::App(f, start, n));
        self.h.memo.push(Memo {
            top,
            ..Memo::default()
        });
        id as V
    }

    #[inline(always)]
    pub(crate) fn head(&self, v: V) -> V {
        if let Val::App(f, ..) = self.node(v) {
            f
        } else {
            v
        }
    }

    #[inline(always)]
    pub(crate) fn slice(&self, v: V) -> &[V] {
        if let Val::App(_, start, n) = self.node(v) {
            &self.h.args[start as usize..][..n as usize]
        } else {
            &[]
        }
    }

    #[inline(always)]
    pub(crate) fn args(&self, v: V) -> SmallArgs {
        SmallArgs::from_slice(self.slice(v))
    }

    /// Allocate an unconditionally unique local variable (inductive/alpha paths).
    #[inline]
    pub(crate) fn local(&mut self, ty: V) -> V {
        self.h.unique = self.h.unique.checked_add(1).expect("unique local counter overflow");
        self.v(Val::Local(ABS | self.h.unique, ty))
    }

    /// Allocate a deterministic reusable eigen-variable avoiding all slots in `top` and `domain`.
    #[inline(always)]
    pub(crate) fn eigen(&mut self, domain: V, top: u32) -> V {
        let used = merge(top, self.top(domain));
        self.v(Val::Local(locals::fresh(used, domain), domain))
    }

    #[inline]
    pub(crate) fn abstract_pi(&mut self, x: V, body: V) -> V {
        let Val::Local(_, ty) = self.node(x) else {
            unreachable!("abstract_pi requires Local")
        };
        self.v(Val::Pi(ty, Scope(ABS | x, body)))
    }

    #[inline]
    pub(crate) fn abstract_lam(&mut self, x: V, body: V) -> V {
        let Val::Local(_, ty) = self.node(x) else {
            unreachable!("abstract_lam requires Local")
        };
        self.v(Val::Lam(ty, Scope(ABS | x, body)))
    }

    pub(crate) fn pis(&mut self, xs: &[V], mut body: V) -> V {
        for &x in xs.iter().rev() {
            body = self.abstract_pi(x, body);
        }
        body
    }

    pub(crate) fn lams(&mut self, xs: &[V], mut body: V) -> V {
        for &x in xs.iter().rev() {
            body = self.abstract_lam(x, body);
        }
        body
    }

    #[inline(always)]
    fn binding(&mut self, b: Binding) -> Env {
        let id = Env::try_from(self.h.env.len()).expect("environment table overflow");
        self.h.env.push(b);
        id
    }

    pub(crate) fn root(&mut self, params: List, us: List) -> Env {
        if params == 0 && us == 0 {
            return 0;
        }
        let sub = self.h.levels.bind(params, us);
        if self.h.roots.len() <= sub as usize {
            let id = self.h.env.len() as Env;
            let env = self.binding(Binding {
                slot: 0,
                jump: [id; 9],
                sub,
                pad: 0,
                top: 0,
            });
            self.h.roots.resize(sub as usize + 1, 0);
            self.h.roots[sub as usize] = env;
            return env;
        }
        self.h.roots[sub as usize]
    }

    pub(crate) fn fresh(&mut self, d: DeclEntry) -> (List, Env) {
        let args = self.h.levels.fresh(self.p, d.params);
        (args, self.root(d.params, args))
    }

    #[inline(always)]
    pub(crate) fn push(&mut self, env: Env, x: V) -> Env {
        if x == 1 {
            let v = self.h.env[env as usize].pad;
            if v != 0 {
                return v;
            }
        } else {
            let key = u64::from(x) | (u64::from(env) << 32);
            let hash = (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as u32;
            let nodes = &self.h.env;
            if let Some(id) = self.h.eids.register(nodes.len(), hash, |i| {
                nodes[i].jump[1] == env && nodes[i].slot == x
            }) {
                return id;
            }
        }
        let next_id = self.h.env.len() as Env;
        let parent = self.h.env[env as usize];
        let jump = [
            next_id,
            env,
            parent.jump[1],
            parent.jump[2],
            parent.jump[3],
            parent.jump[4],
            parent.jump[5],
            parent.jump[6],
            parent.jump[7],
        ];
        let b = Binding {
            slot: x,
            sub: parent.sub,
            jump,
            pad: 0,
            top: merge(parent.top, self.top(x)),
        };
        if x == 1 {
            self.h.env[env as usize].pad = next_id;
        }
        self.binding(b)
    }

    #[inline(always)]
    pub(crate) fn extend(&mut self, env: Env, x: V, body: E) -> Env {
        match self.p.uses[body as usize] & BVAR_MASK {
            0 => self.h.roots[self.h.env[env as usize].sub as usize],
            mask if (mask & 1) == 0 => self.push(env, 1),
            _ => self.push(env, x),
        }
    }

    #[inline(always)]
    pub(crate) fn inst(&mut self, s: Scope, arg: V) -> R<V> {
        if (s.0 & ABS) != 0 {
            return self.replace(s.1, s.0 & !ABS, arg);
        }
        let env = self.extend(s.1, arg, s.0);
        self.eval(s.0, env)
    }

    #[inline(always)]
    pub(crate) fn start(&mut self) -> R<()> {
        self.steps += 1;
        if self.steps >= self.budget {
            return Err(V2Error::BudgetExhausted);
        }
        if self.depth >= MAX_SEMANTIC_DEPTH {
            return Err(V2Error::declined("checker recursion depth limit"));
        }
        self.depth += 1;
        Ok(())
    }

    #[inline(always)]
    pub(crate) fn decl(&self, n: Name) -> R<DeclEntry> {
        let Some(&ix) = self.p.by_name.get(n as usize) else {
            return Err(V2Error::invalid(
                "UNKNOWN_CONST",
                format!("unknown constant {}", self.p.display_name(n)),
            ));
        };
        if ix >= self.limit {
            return Err(V2Error::invalid(
                "UNAVAILABLE_CONST",
                format!("unavailable constant {}", self.p.display_name(n)),
            ));
        }
        Ok(self.p.decls[ix as usize])
    }

    #[inline(always)]
    pub(crate) fn outer(&self, mut env: Env, mut n: u32) -> Env {
        while n >= 8 {
            env = self.h.env[env as usize].jump[8];
            n -= 8;
        }
        self.h.env[env as usize].jump[(n & 7) as usize]
    }

    #[inline(always)]
    pub(crate) fn slot(&self, env: Env, i: u32) -> R<V> {
        if i >= env {
            return Err(V2Error::invalid(
                "LOOSE_BVAR",
                format!("loose bound variable {i}"),
            ));
        }
        let e = self.outer(env, i);
        let v = self.h.env[e as usize].slot;
        if v == 0 {
            return Err(V2Error::invalid(
                "LOOSE_BVAR",
                format!("loose bound variable {i}"),
            ));
        }
        Ok(v)
    }

    #[inline(always)]
    fn eval_cache_key(&self, e: E, env: Env) -> Env {
        let usage = self.p.uses[e as usize];
        if (usage & BVAR_MASK) != 0 {
            if (usage & 1) != 0 {
                env
            } else {
                self.outer(env, usage.trailing_zeros())
            }
        } else if usage == 0 {
            0
        } else {
            self.h.env[env as usize].sub
        }
    }

    #[inline(always)]
    pub(crate) fn eval(&mut self, e: E, env: Env) -> R<V> {
        let node = self.p.expr(e);
        if node.tag() == TAG_BVAR {
            return self.slot(env, node.b());
        }
        let key = self.eval_cache_key(e, env);
        let cached = self.h.eval.get(e, key);
        if cached != 0 {
            return Ok(cached);
        }
        if self.depth >= NATIVE_DEPTH_LIMIT {
            return self.eval_iter(e, env);
        }
        if node.tag() == TAG_APP {
            self.eval_app(e, env, key, node)
        } else {
            self.evaluate(e, env, key, node)
        }
    }

    #[inline(never)]
    fn eval_app(&mut self, e: E, env: Env, key: Env, node: source::SrcExpr) -> R<V> {
        self.start()?;
        let v = self.eval_call(node, env)?;
        self.depth -= 1;
        self.h.eval.put(e, key, v);
        Ok(v)
    }

    #[inline(always)]
    fn eval_call(&mut self, mut call: source::SrcExpr, env: Env) -> R<V> {
        let last = self.eval(call.b(), env)?;
        let mut p = self.p.expr(call.a());
        if p.tag() != TAG_APP {
            let f = self.eval(call.a(), env)?;
            return Ok(self.fixed(f, &[last]));
        }
        let b = self.eval(p.b(), env)?;
        let mut f = p.a();
        p = self.p.expr(f);
        if p.tag() != TAG_APP {
            let head = self.eval(f, env)?;
            return Ok(self.fixed(head, &[b, last]));
        }
        let c = self.eval(p.b(), env)?;
        f = p.a();
        p = self.p.expr(f);
        if p.tag() != TAG_APP {
            let head = self.eval(f, env)?;
            return Ok(self.fixed(head, &[c, b, last]));
        }
        let d = self.eval(p.b(), env)?;
        f = p.a();
        p = self.p.expr(f);
        if p.tag() != TAG_APP {
            let head = self.eval(f, env)?;
            return Ok(self.fixed(head, &[d, c, b, last]));
        }
        let mut stack = [0u32; 16];
        stack[15] = last;
        stack[14] = b;
        stack[13] = c;
        stack[12] = d;
        call = p;
        for at in (0..12).rev() {
            stack[at] = self.eval(call.b(), env)?;
            let next_f = call.a();
            call = self.p.expr(next_f);
            if call.tag() != TAG_APP {
                let head = self.eval(next_f, env)?;
                return Ok(self.apps(head, &stack[at..]));
            }
        }
        let mut tail = SmallArgs::from_slice(&stack);
        tail.reverse();
        loop {
            tail.push(self.eval(call.b(), env)?);
            let next_f = call.a();
            call = self.p.expr(next_f);
            if call.tag() != TAG_APP {
                let head = self.eval(next_f, env)?;
                tail.reverse();
                return Ok(self.apps(head, &tail));
            }
        }
    }

    #[inline(never)]
    fn evaluate(&mut self, e: E, env: Env, key: Env, node: source::SrcExpr) -> R<V> {
        let (a, b) = (node.a(), node.b());
        if node.tag() == TAG_LET {
            return self.eval_let_chain(e, env, key);
        }
        self.start()?;
        let val = match node.tag() {
            TAG_CONST => {
                let d = self.decl(a)?;
                let sub = self.h.env[env as usize].sub;
                if self.p.lists.get(d.params).len() != self.p.lists.get(b).len() {
                    self.depth -= 1;
                    return Err(V2Error::invalid(
                        "LEVEL_ARITY",
                        format!("incorrect universe arity for {}", self.p.display_name(a)),
                    ));
                }
                let us = self.h.levels.apply(self.p, b, sub)?;
                Val::Const(a, us)
            }
            TAG_SORT => {
                let u = self
                    .h
                    .levels
                    .instantiate(self.p, b, self.h.env[env as usize].sub)?;
                Val::Sort(u)
            }
            TAG_LAM => {
                let dom = self.eval(a, env)?;
                let scope = self.capture(b, env)?;
                Val::Lam(dom, scope)
            }
            TAG_PI => {
                let dom = self.eval(a, env)?;
                let scope = self.capture(b, env)?;
                Val::Pi(dom, scope)
            }
            TAG_NAT => match a {
                NAT_INLINE_U32 => Val::Small(u64::from(b)),
                NAT_TABLE_U64 => Val::Small(self.p.nat64s[b as usize]),
                NAT_COLD_BIG => Val::Big(b | ABS),
                _ => {
                    self.depth -= 1;
                    return Err(V2Error::invalid("INVALID_NAT", "invalid nat encoding"));
                }
            },
            TAG_STR => Val::Str(b),
            TAG_PROJ => {
                let (n, idx) = self.p.projs[a as usize];
                let inner = self.eval(b, env)?;
                Val::Proj(n, idx, inner)
            }
            TAG_FVAR => {
                self.depth -= 1;
                return Err(V2Error::invalid("LOOSE_FVAR", "unexpected FVar in source"));
            }
            _ => {
                self.depth -= 1;
                return Err(V2Error::invalid("INVALID_EXPR", "missing expression"));
            }
        };
        self.depth -= 1;
        let v = self.v(val);
        self.h.eval.put(e, key, v);
        Ok(v)
    }

    /// Peel arbitrary-length `let x := v in body` chains iteratively in O(1) OS stack.
    fn eval_let_chain(&mut self, first_e: E, first_env: Env, first_key: Env) -> R<V> {
        let mut chain: Vec<(E, Env, V, V)> = Vec::new();
        let mut cur_e = first_e;
        let mut cur_env = first_env;
        let mut cur_key = first_key;
        let tail_val = loop {
            let node = self.p.expr(cur_e);
            if node.tag() != TAG_LET {
                break self.eval(cur_e, cur_env)?;
            }
            if !chain.is_empty() {
                cur_key = self.eval_cache_key(cur_e, cur_env);
                let cached = self.h.eval.get(cur_e, cur_key);
                if cached != 0 {
                    break cached;
                }
            }
            self.start()?;
            let (ty_e, val_e) = self.p.lets[node.a() as usize];
            let ty_v = self.eval(ty_e, cur_env)?;
            let val_v = self.eval(val_e, cur_env)?;
            self.depth -= 1;
            chain.push((cur_e, cur_key, ty_v, val_v));
            cur_env = self.push(cur_env, val_v);
            cur_e = node.b();
        };
        let mut acc = tail_val;
        for (e, k, ty_v, val_v) in chain.into_iter().rev() {
            acc = self.v(Val::Let(ty_v, val_v, acc));
            self.h.eval.put(e, k, acc);
        }
        Ok(acc)
    }

    /// Heap-backed iterative `eval` fallback triggered only when `self.depth >= NATIVE_DEPTH_LIMIT`.
    #[cold]
    fn eval_iter(&mut self, root_e: E, root_env: Env) -> R<V> {
        enum Frame {
            App {
                e: E,
                key: Env,
                env: Env,
                exprs: Vec<E>,
                vals: Vec<V>,
            },
            Lam {
                e: E,
                key: Env,
                env: Env,
                body: E,
            },
            Pi {
                e: E,
                key: Env,
                env: Env,
                body: E,
            },
            LetTy {
                e: E,
                key: Env,
                env: Env,
                val_e: E,
                body_e: E,
            },
            LetVal {
                e: E,
                key: Env,
                env: Env,
                ty_v: V,
                body_e: E,
            },
            LetBody {
                e: E,
                key: Env,
                ty_v: V,
                val_v: V,
            },
            Proj {
                e: E,
                key: Env,
                name: Name,
                idx: u32,
            },
        }

        let mut stack: Vec<Frame> = Vec::with_capacity(64);
        let mut cur_e = root_e;
        let mut cur_env = root_env;
        let mut result: V;

        'dispatch: loop {
            if stack.len() as u32 + self.depth >= MAX_SEMANTIC_DEPTH {
                return Err(V2Error::declined("checker recursion depth limit"));
            }
            self.steps += 1;
            if self.steps >= self.budget {
                return Err(V2Error::BudgetExhausted);
            }
            let node = self.p.expr(cur_e);
            if node.tag() == TAG_BVAR {
                result = self.slot(cur_env, node.b())?;
            } else {
                let key = self.eval_cache_key(cur_e, cur_env);
                let cached = self.h.eval.get(cur_e, key);
                if cached != 0 {
                    result = cached;
                } else {
                    match node.tag() {
                        TAG_APP => {
                            let mut exprs = Vec::with_capacity(4);
                            let mut cursor = node;
                            let head_e = loop {
                                exprs.push(cursor.b());
                                let next_f = cursor.a();
                                let fnode = self.p.expr(next_f);
                                if fnode.tag() != TAG_APP {
                                    break next_f;
                                }
                                cursor = fnode;
                            };
                            exprs.push(head_e);
                            let first = exprs.pop().unwrap();
                            let count = exprs.len() + 1;
                            stack.push(Frame::App {
                                e: cur_e,
                                key,
                                env: cur_env,
                                exprs,
                                vals: Vec::with_capacity(count),
                            });
                            cur_e = first;
                            continue 'dispatch;
                        }
                        TAG_LAM => {
                            stack.push(Frame::Lam {
                                e: cur_e,
                                key,
                                env: cur_env,
                                body: node.b(),
                            });
                            cur_e = node.a();
                            continue 'dispatch;
                        }
                        TAG_PI => {
                            stack.push(Frame::Pi {
                                e: cur_e,
                                key,
                                env: cur_env,
                                body: node.b(),
                            });
                            cur_e = node.a();
                            continue 'dispatch;
                        }
                        TAG_LET => {
                            let (ty_e, val_e) = self.p.lets[node.a() as usize];
                            stack.push(Frame::LetTy {
                                e: cur_e,
                                key,
                                env: cur_env,
                                val_e,
                                body_e: node.b(),
                            });
                            cur_e = ty_e;
                            continue 'dispatch;
                        }
                        TAG_PROJ => {
                            let (name, idx) = self.p.projs[node.a() as usize];
                            stack.push(Frame::Proj {
                                e: cur_e,
                                key,
                                name,
                                idx,
                            });
                            cur_e = node.b();
                            continue 'dispatch;
                        }
                        TAG_CONST => {
                            let d = self.decl(node.a())?;
                            let sub = self.h.env[cur_env as usize].sub;
                            if self.p.lists.get(d.params).len() != self.p.lists.get(node.b()).len()
                            {
                                return Err(V2Error::invalid(
                                    "LEVEL_ARITY",
                                    format!(
                                        "incorrect universe arity for {}",
                                        self.p.display_name(node.a())
                                    ),
                                ));
                            }
                            let us = self.h.levels.apply(self.p, node.b(), sub)?;
                            let v = self.v(Val::Const(node.a(), us));
                            self.h.eval.put(cur_e, key, v);
                            result = v;
                        }
                        TAG_SORT => {
                            let u = self.h.levels.instantiate(
                                self.p,
                                node.b(),
                                self.h.env[cur_env as usize].sub,
                            )?;
                            let v = self.v(Val::Sort(u));
                            self.h.eval.put(cur_e, key, v);
                            result = v;
                        }
                        TAG_NAT => {
                            let val = match node.a() {
                                NAT_INLINE_U32 => Val::Small(u64::from(node.b())),
                                NAT_TABLE_U64 => Val::Small(self.p.nat64s[node.b() as usize]),
                                NAT_COLD_BIG => Val::Big(node.b() | ABS),
                                _ => {
                                    return Err(V2Error::invalid(
                                        "INVALID_NAT",
                                        "invalid nat encoding",
                                    ));
                                }
                            };
                            let v = self.v(val);
                            self.h.eval.put(cur_e, key, v);
                            result = v;
                        }
                        TAG_STR => {
                            let v = self.v(Val::Str(node.b()));
                            self.h.eval.put(cur_e, key, v);
                            result = v;
                        }
                        TAG_FVAR => {
                            return Err(V2Error::invalid("LOOSE_FVAR", "unexpected FVar in source"));
                        }
                        _ => {
                            return Err(V2Error::invalid("INVALID_EXPR", "missing expression"));
                        }
                    }
                }
            }

            // Deliver `result` up the continuation stack.
            while let Some(frame) = stack.pop() {
                match frame {
                    Frame::App {
                        e,
                        key,
                        env,
                        mut exprs,
                        mut vals,
                    } => {
                        vals.push(result);
                        if let Some(next_e) = exprs.pop() {
                            stack.push(Frame::App {
                                e,
                                key,
                                env,
                                exprs,
                                vals,
                            });
                            cur_e = next_e;
                            cur_env = env;
                            continue 'dispatch;
                        }
                        let v = self.apps(vals[0], &vals[1..]);
                        self.h.eval.put(e, key, v);
                        result = v;
                    }
                    Frame::Lam { e, key, env, body } => {
                        let scope = self.capture(body, env)?;
                        let v = self.v(Val::Lam(result, scope));
                        self.h.eval.put(e, key, v);
                        result = v;
                    }
                    Frame::Pi { e, key, env, body } => {
                        let scope = self.capture(body, env)?;
                        let v = self.v(Val::Pi(result, scope));
                        self.h.eval.put(e, key, v);
                        result = v;
                    }
                    Frame::LetTy {
                        e,
                        key,
                        env,
                        val_e,
                        body_e,
                    } => {
                        stack.push(Frame::LetVal {
                            e,
                            key,
                            env,
                            ty_v: result,
                            body_e,
                        });
                        cur_e = val_e;
                        cur_env = env;
                        continue 'dispatch;
                    }
                    Frame::LetVal {
                        e,
                        key,
                        env,
                        ty_v,
                        body_e,
                    } => {
                        let next_env = self.push(env, result);
                        stack.push(Frame::LetBody {
                            e,
                            key,
                            ty_v,
                            val_v: result,
                        });
                        cur_e = body_e;
                        cur_env = next_env;
                        continue 'dispatch;
                    }
                    Frame::LetBody {
                        e,
                        key,
                        ty_v,
                        val_v,
                    } => {
                        let v = self.v(Val::Let(ty_v, val_v, result));
                        self.h.eval.put(e, key, v);
                        result = v;
                    }
                    Frame::Proj { e, key, name, idx } => {
                        let v = self.v(Val::Proj(name, idx, result));
                        self.h.eval.put(e, key, v);
                        result = v;
                    }
                }
            }
            return Ok(result);
        }
    }

    /// Capture-avoiding substitution `v[local := arg]` in the `Val` domain.
    pub(crate) fn replace(&mut self, v: V, local: V, arg: V) -> R<V> {
        if v == local {
            return Ok(arg);
        }
        if v < local || arg == local {
            return Ok(v);
        }
        if let Val::Local(i, _) = self.node(local) {
            if absent(self.top(v), i) {
                return Ok(v);
            }
        }
        if let Some(&r) = self.h.replaced.get(&(v, local, arg)) {
            return Ok(r);
        }
        if self.depth >= NATIVE_DEPTH_LIMIT {
            return self.replace_iter(v, local, arg);
        }
        self.start()?;
        let r = match self.node(v) {
            Val::App(f, ..) => {
                let mut xs = self.args(v);
                let g = self.replace(f, local, arg)?;
                for x in xs.iter_mut() {
                    *x = self.replace(*x, local, arg)?;
                }
                self.apps(g, &xs)
            }
            Val::Proj(n, i, x) => {
                let nx = self.replace(x, local, arg)?;
                self.v(Val::Proj(n, i, nx))
            }
            Val::Lam(d, s) => {
                let nd = self.replace(d, local, arg)?;
                let ns = self.replace_scope(s, local, arg)?;
                self.v(Val::Lam(nd, ns))
            }
            Val::Pi(d, s) => {
                let nd = self.replace(d, local, arg)?;
                let ns = self.replace_scope(s, local, arg)?;
                self.v(Val::Pi(nd, ns))
            }
            Val::Let(d, x, b) => {
                let nd = self.replace(d, local, arg)?;
                let nx = self.replace(x, local, arg)?;
                let nb = self.replace(b, local, arg)?;
                self.v(Val::Let(nd, nx, nb))
            }
            Val::Sort(_)
            | Val::Local(..)
            | Val::Const(..)
            | Val::Small(_)
            | Val::Big(_)
            | Val::Str(_) => v,
        };
        self.depth -= 1;
        self.h.replaced.insert((v, local, arg), r);
        Ok(r)
    }

    #[cold]
    fn replace_iter(&mut self, root: V, local: V, arg: V) -> R<V> {
        enum Frame {
            App {
                orig: V,
                pending: Vec<V>,
                done: Vec<V>,
            },
            Proj {
                orig: V,
                name: Name,
                idx: u32,
            },
            Let1 {
                orig: V,
                x: V,
                b: V,
            },
            Let2 {
                orig: V,
                nd: V,
                b: V,
            },
            Let3 {
                orig: V,
                nd: V,
                nx: V,
            },
            BinderDom {
                orig: V,
                is_pi: bool,
                scope: Scope,
            },
            BinderAbsBody {
                orig: V,
                is_pi: bool,
                nd: V,
                bound: V,
            },
            BinderEnv {
                orig: V,
                is_pi: bool,
                nd: V,
                body_e: E,
                root_env: Env,
                pending: Vec<V>,
                done: Vec<V>,
            },
        }

        let local_id = match self.node(local) {
            Val::Local(i, _) => Some(i),
            Val::Sort(_)
            | Val::Const(..)
            | Val::App(..)
            | Val::Pi(..)
            | Val::Lam(..)
            | Val::Let(..)
            | Val::Proj(..)
            | Val::Small(_)
            | Val::Big(_)
            | Val::Str(_) => None,
        };

        let mut stack: Vec<Frame> = Vec::with_capacity(64);
        let mut cur = root;
        let mut result: V;

        'dispatch: loop {
            if stack.len() as u32 + self.depth >= MAX_SEMANTIC_DEPTH {
                return Err(V2Error::declined("replace recursion depth limit"));
            }
            self.steps += 1;
            if self.steps >= self.budget {
                return Err(V2Error::BudgetExhausted);
            }
            if cur == local {
                result = arg;
            } else if cur < local
                || arg == local
                || local_id.is_some_and(|i| absent(self.top(cur), i))
            {
                result = cur;
            } else if let Some(&cached) = self.h.replaced.get(&(cur, local, arg)) {
                result = cached;
            } else {
                match self.node(cur) {
                    Val::App(f, ..) => {
                        let slice = self.slice(cur);
                        let mut pending = Vec::with_capacity(slice.len());
                        for &x in slice.iter().rev() {
                            pending.push(x);
                        }
                        let cap = slice.len() + 1;
                        stack.push(Frame::App {
                            orig: cur,
                            pending,
                            done: Vec::with_capacity(cap),
                        });
                        cur = f;
                        continue 'dispatch;
                    }
                    Val::Proj(name, idx, x) => {
                        stack.push(Frame::Proj {
                            orig: cur,
                            name,
                            idx,
                        });
                        cur = x;
                        continue 'dispatch;
                    }
                    Val::Let(d, x, b) => {
                        stack.push(Frame::Let1 { orig: cur, x, b });
                        cur = d;
                        continue 'dispatch;
                    }
                    Val::Lam(d, scope) => {
                        stack.push(Frame::BinderDom {
                            orig: cur,
                            is_pi: false,
                            scope,
                        });
                        cur = d;
                        continue 'dispatch;
                    }
                    Val::Pi(d, scope) => {
                        stack.push(Frame::BinderDom {
                            orig: cur,
                            is_pi: true,
                            scope,
                        });
                        cur = d;
                        continue 'dispatch;
                    }
                    Val::Sort(_)
                    | Val::Local(..)
                    | Val::Const(..)
                    | Val::Small(_)
                    | Val::Big(_)
                    | Val::Str(_) => {
                        result = cur;
                    }
                }
            }

            while let Some(frame) = stack.pop() {
                match frame {
                    Frame::App {
                        orig,
                        mut pending,
                        mut done,
                    } => {
                        done.push(result);
                        if let Some(next_v) = pending.pop() {
                            stack.push(Frame::App {
                                orig,
                                pending,
                                done,
                            });
                            cur = next_v;
                            continue 'dispatch;
                        }
                        let r = self.apps(done[0], &done[1..]);
                        self.h.replaced.insert((orig, local, arg), r);
                        result = r;
                    }
                    Frame::Proj { orig, name, idx } => {
                        let r = self.v(Val::Proj(name, idx, result));
                        self.h.replaced.insert((orig, local, arg), r);
                        result = r;
                    }
                    Frame::Let1 { orig, x, b } => {
                        stack.push(Frame::Let2 { orig, nd: result, b });
                        cur = x;
                        continue 'dispatch;
                    }
                    Frame::Let2 { orig, nd, b } => {
                        stack.push(Frame::Let3 {
                            orig,
                            nd,
                            nx: result,
                        });
                        cur = b;
                        continue 'dispatch;
                    }
                    Frame::Let3 { orig, nd, nx } => {
                        let r = self.v(Val::Let(nd, nx, result));
                        self.h.replaced.insert((orig, local, arg), r);
                        result = r;
                    }
                    Frame::BinderDom { orig, is_pi, scope } => {
                        let nd = result;
                        if (scope.0 & ABS) != 0 {
                            let y = scope.0 & !ABS;
                            if y == local {
                                let node = if is_pi {
                                    Val::Pi(nd, scope)
                                } else {
                                    Val::Lam(nd, scope)
                                };
                                let r = self.v(node);
                                self.h.replaced.insert((orig, local, arg), r);
                                result = r;
                            } else if !self.captures(arg, y) {
                                stack.push(Frame::BinderAbsBody {
                                    orig,
                                    is_pi,
                                    nd,
                                    bound: y,
                                });
                                cur = scope.1;
                                continue 'dispatch;
                            } else {
                                // Rare capture-avoiding alpha rename: run through `replace_scope`.
                                let ns = self.replace_scope(scope, local, arg)?;
                                let node = if is_pi {
                                    Val::Pi(nd, ns)
                                } else {
                                    Val::Lam(nd, ns)
                                };
                                let r = self.v(node);
                                self.h.replaced.insert((orig, local, arg), r);
                                result = r;
                            }
                        } else {
                            let mut env = scope.1;
                            let mut slots = Vec::new();
                            while self.h.env[env as usize].slot != 0 {
                                let row = self.h.env[env as usize];
                                slots.push(row.slot);
                                env = row.jump[1];
                            }
                            if let Some(first_slot) = slots.pop() {
                                let cap = slots.len() + 1;
                                stack.push(Frame::BinderEnv {
                                    orig,
                                    is_pi,
                                    nd,
                                    body_e: scope.0,
                                    root_env: env,
                                    pending: slots,
                                    done: Vec::with_capacity(cap),
                                });
                                cur = first_slot;
                                continue 'dispatch;
                            } else {
                                let node = if is_pi {
                                    Val::Pi(nd, scope)
                                } else {
                                    Val::Lam(nd, scope)
                                };
                                let r = self.v(node);
                                self.h.replaced.insert((orig, local, arg), r);
                                result = r;
                            }
                        }
                    }
                    Frame::BinderAbsBody {
                        orig,
                        is_pi,
                        nd,
                        bound,
                    } => {
                        let ns = Scope(ABS | bound, result);
                        let node = if is_pi {
                            Val::Pi(nd, ns)
                        } else {
                            Val::Lam(nd, ns)
                        };
                        let r = self.v(node);
                        self.h.replaced.insert((orig, local, arg), r);
                        result = r;
                    }
                    Frame::BinderEnv {
                        orig,
                        is_pi,
                        nd,
                        body_e,
                        root_env,
                        mut pending,
                        mut done,
                    } => {
                        done.push(result);
                        if let Some(next_slot) = pending.pop() {
                            stack.push(Frame::BinderEnv {
                                orig,
                                is_pi,
                                nd,
                                body_e,
                                root_env,
                                pending,
                                done,
                            });
                            cur = next_slot;
                            continue 'dispatch;
                        }
                        let mut env = root_env;
                        for &slot in &done {
                            env = self.push(env, slot);
                        }
                        let ns = Scope(body_e, env);
                        let node = if is_pi {
                            Val::Pi(nd, ns)
                        } else {
                            Val::Lam(nd, ns)
                        };
                        let r = self.v(node);
                        self.h.replaced.insert((orig, local, arg), r);
                        result = r;
                    }
                }
            }
            return Ok(result);
        }
    }

    pub(crate) fn captures(&self, v: V, y: V) -> bool {
        if v <= y {
            return v == y;
        }
        let Val::Local(i, _) = self.node(y) else {
            unreachable!("captures expects Local")
        };
        if absent(self.top(v), i) {
            return false;
        }
        let mut todo: Vec<V> = vec![v];
        let mut seen: Set<V> = Set::default();
        while let Some(t) = todo.pop() {
            if t == y {
                return true;
            }
            if t < y || !seen.insert(t) {
                continue;
            }
            match self.node(t) {
                Val::App(f, ..) => {
                    todo.push(f);
                    todo.extend_from_slice(self.slice(t));
                }
                Val::Proj(_, _, a) => todo.push(a),
                Val::Let(d, x, b) => {
                    todo.push(d);
                    todo.push(x);
                    todo.push(b);
                }
                Val::Lam(d, s) | Val::Pi(d, s) => {
                    todo.push(d);
                    if (s.0 & ABS) != 0 {
                        if (s.0 & !ABS) != y {
                            todo.push(s.1);
                        }
                    } else {
                        let mut env = s.1;
                        while self.h.env[env as usize].slot != 0 {
                            let row = self.h.env[env as usize];
                            todo.push(row.slot);
                            env = row.jump[1];
                        }
                    }
                }
                Val::Sort(_)
                | Val::Local(..)
                | Val::Const(..)
                | Val::Small(_)
                | Val::Big(_)
                | Val::Str(_) => {}
            }
        }
        false
    }

    fn replace_scope(&mut self, s: Scope, x: V, a: V) -> R<Scope> {
        if (s.0 & ABS) != 0 {
            let y = s.0 & !ABS;
            if x == y {
                return Ok(s);
            }
            if !self.captures(a, y) {
                return Ok(Scope(s.0, self.replace(s.1, x, a)?));
            }
            let Val::Local(_, ty) = self.node(y) else {
                unreachable!("Scope ABS must hold Local")
            };
            let d = self.replace(ty, x, a)?;
            let z = self.local(d);
            let t = self.replace(s.1, y, z)?;
            return Ok(Scope(ABS | z, self.replace(t, x, a)?));
        }
        let mut env = s.1;
        let mut args = SmallArgs::new();
        while self.h.env[env as usize].slot != 0 {
            let row = self.h.env[env as usize];
            args.push(self.replace(row.slot, x, a)?);
            env = row.jump[1];
        }
        for &k in args.iter().rev() {
            env = self.push(env, k);
        }
        Ok(Scope(s.0, env))
    }

    fn check_group(&mut self, g: source::Group) -> R<usize> {
        let first_decl = self.p.decls[g.first as usize];
        self.steps = 0;
        self.depth = 0;
        self.budget = u64::MAX;
        self.limit = g.first;
        let res = match first_decl.kind {
            DeclKind::Ind(_) => self.inductive(g),
            DeclKind::Axiom
            | DeclKind::Def { .. }
            | DeclKind::Thm(_)
            | DeclKind::Opaque(_)
            | DeclKind::Quot(_)
            | DeclKind::Ctor(_)
            | DeclKind::Rec(_) => self.declaration(first_decl),
        };
        if let Err(err) = res {
            let name = self.p.display_name(first_decl.name);
            return Err(err.at(&name));
        }
        if self.h.val.len() > 350_000
            || self.h.eval.len() > 700_000
            || self.h.big_bytes > (24 << 20)
        {
            self.h.clear();
        }
        Ok((g.end - g.first) as usize)
    }

    fn check_extra_theorem(&mut self, d: DeclEntry) -> R<()> {
        self.steps = 0;
        self.depth = 0;
        self.budget = u64::MAX;
        self.limit = self.p.decls.len() as u32;
        if let Err(err) = self.declaration(d) {
            let name = self.p.display_name(d.name);
            return Err(err.at(&name));
        }
        if self.h.val.len() > 350_000
            || self.h.eval.len() > 700_000
            || self.h.big_bytes > (24 << 20)
        {
            self.h.clear();
        }
        Ok(())
    }
}

#[derive(Clone, Copy)]
struct Timer {
    #[cfg(feature = "native-io")]
    start: Instant,
}

impl Timer {
    #[inline]
    fn now() -> Self {
        Self {
            #[cfg(feature = "native-io")]
            start: Instant::now(),
        }
    }

    #[inline]
    fn elapsed(self) -> Duration {
        #[cfg(feature = "native-io")]
        {
            self.start.elapsed()
        }
        #[cfg(not(feature = "native-io"))]
        {
            Duration::ZERO
        }
    }
}

#[inline]
fn resolve_threads(requested: usize) -> usize {
    #[cfg(feature = "native-io")]
    {
        let hw = std::thread::available_parallelism().map_or(1, |n| n.get());
        let ceiling = hw.clamp(16, 256);
        if requested == 0 {
            hw.clamp(1, ceiling)
        } else {
            requested.clamp(1, ceiling)
        }
    }
    #[cfg(not(feature = "native-io"))]
    {
        let _ = requested;
        1
    }
}

/// Verify an immutable `GlobalArena` using the unified single-value-domain `kernel_v2`.
pub fn check_arena_v2(arena: &GlobalArena, config: CheckConfig) -> (KernelOutcome, CheckStats) {
    let mut stats = CheckStats {
        total_decls: arena.decls.len(),
        ..CheckStats::default()
    };
    let setup_start = Timer::now();
    let program = match ProgramView::from_arena(arena, config.policy) {
        Ok(p) => p,
        Err(err) => {
            stats.dag_time = setup_start.elapsed();
            return (err.into_outcome(), stats);
        }
    };
    stats.unsafe_skipped = program.unsafe_skipped;
    stats.trust_axioms = program.trust_axioms;
    stats.inductive_block_count_set(program.inductive_block_count);
    stats.dag_time = setup_start.elapsed();

    let check_start = Timer::now();
    let prim = Primitives::new(&program);
    let naturals = SharedNaturals::default();
    let count = program.groups.len();
    let workers = resolve_threads(config.num_threads).min(count.max(1));

    let checked_res: R<usize> = if workers <= 1 || count <= 1 {
        let mut checker = Check::new(&program, prim, &naturals);
        let mut checked = 0usize;
        for &g in &program.groups {
            checked += match checker.check_group(g) {
                Ok(n) => n,
                Err(e) => {
                    stats.check_time = check_start.elapsed();
                    return (e.into_outcome(), stats);
                }
            };
        }
        for &td in &program.extra_theorems {
            if let Err(e) = checker.check_extra_theorem(td) {
                stats.check_time = check_start.elapsed();
                return (e.into_outcome(), stats);
            }
            checked += 1;
        }
        Ok(checked)
    } else {
        #[cfg(feature = "native-io")]
        {
            run_parallel(&program, &prim, &naturals, workers)
        }
        #[cfg(not(feature = "native-io"))]
        {
            unreachable!()
        }
    };

    stats.check_time = check_start.elapsed();
    match checked_res {
        Ok(checked) => {
            stats.safe_checked = checked;
            if let Some(decline_name) = program.first_decline {
                return (
                    KernelOutcome::Declined(format!(
                        "unsupported compiler axiom: {}",
                        format_name(arena, decline_name)
                    )),
                    stats,
                );
            }
            (KernelOutcome::Accepted, stats)
        }
        Err(e) => (e.into_outcome(), stats),
    }
}

trait StatsExt {
    fn inductive_block_count_set(&mut self, n: usize);
}

impl StatsExt for CheckStats {
    #[inline]
    fn inductive_block_count_set(&mut self, n: usize) {
        self.inductive_blocks = n;
    }
}

#[cfg(feature = "native-io")]
fn run_parallel(
    program: &ProgramView<'_>,
    prim: &Primitives,
    naturals: &SharedNaturals,
    workers: usize,
) -> R<usize> {
    const WORKER_STACK: usize = 8 * 1024 * 1024;
    let count = program.groups.len();
    let chunk = if count < 4096 {
        1
    } else if count < 80_000 {
        12
    } else {
        (count / (workers * 32)).clamp(256, 8192)
    };
    let next = AtomicUsize::new(0);
    let cancelled = AtomicBool::new(false);

    std::thread::scope(|scope| {
        let mut joins = Vec::with_capacity(workers);
        for worker_id in 0..workers {
            let next = &next;
            let cancelled = &cancelled;
            let prim = prim.clone();
            let join = std::thread::Builder::new()
                .name(format!("kernel-v2-{worker_id}"))
                .stack_size(WORKER_STACK)
                .spawn_scoped(scope, move || -> R<usize> {
                    let mut checker = Check::new(program, prim, naturals);
                    let mut checked = 0usize;
                    loop {
                        let lo = next.fetch_add(chunk, Ordering::Relaxed);
                        if lo >= count {
                            break;
                        }
                        let hi = (lo + chunk).min(count);
                        for i in lo..hi {
                            if cancelled.load(Ordering::Relaxed) {
                                return Ok(checked);
                            }
                            match checker.check_group(program.groups[i]) {
                                Ok(n) => checked += n,
                                Err(e) => {
                                    cancelled.store(true, Ordering::Relaxed);
                                    return Err(e);
                                }
                            }
                        }
                    }
                    Ok(checked)
                })
                .map_err(|e| V2Error::declined(format!("failed to spawn worker thread: {e}")))?;
            joins.push(join);
        }

        let mut first_err: Option<V2Error> = None;
        let mut total_checked = 0usize;
        for join in joins {
            let res = join
                .join()
                .unwrap_or_else(|_| Err(V2Error::declined("kernel_v2 worker thread panicked")));
            match res {
                Ok(n) => total_checked += n,
                Err(e) => {
                    if first_err.is_none() {
                        first_err = Some(e);
                    }
                }
            }
        }
        if let Some(err) = first_err {
            return Err(err);
        }
        if !program.extra_theorems.is_empty() {
            let mut checker = Check::new(program, prim.clone(), naturals);
            for &td in &program.extra_theorems {
                checker.check_extra_theorem(td)?;
                total_checked += 1;
            }
        }
        Ok(total_checked)
    })
}

/// Convenience wrapper for verifying an NDJSON file directly with `kernel_v2`.
#[cfg(feature = "native-io")]
pub fn check_file_v2(path: &str, config: CheckConfig) -> (KernelOutcome, CheckStats) {
    let (parse_result, summary) = match crate::parse::ndjson::parse_ndjson_file_bounded(
        std::path::Path::new(path),
        crate::parse::olean_loader::DEFAULT_MAX_NDJSON_FILE_BYTES,
        false,
    ) {
        Ok(res) => res,
        Err(e) if e.code == "NDJSON_LIMIT" => {
            return (KernelOutcome::Rejected(e), CheckStats::default());
        }
        Err(e) => {
            return (
                KernelOutcome::Declined(format!("[{}] {}", e.code, e.detail)),
                CheckStats::default(),
            );
        }
    };
    match parse_result {
        Ok(_) if !summary.has_records => {
            let msg = if summary.bytes_read == 0 {
                "empty file"
            } else {
                "empty ndjson input"
            };
            (
                KernelOutcome::Rejected(KernelError::new("EMPTY_INPUT", msg)),
                CheckStats::default(),
            )
        }
        Ok(mut arena) => {
            arena.finalize_readonly();
            check_arena_v2(&arena, config)
        }
        Err(e) if e.code == "UNIMPLEMENTED" => {
            (KernelOutcome::Declined(e.detail), CheckStats::default())
        }
        Err(e) => (KernelOutcome::Rejected(e), CheckStats::default()),
    }
}
