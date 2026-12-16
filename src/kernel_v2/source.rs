//! Compact hot/cold `ProgramView` adapter over `GlobalArena`.
//!
//! - **Hot view**: 8-byte `SrcExpr(u32, u32)` nodes (8 per 64B cache line),
//!   transparent `MData` dereferencing, zero-copy `&[u16]` `uses` bitmask,
//!   deduplicated flat `Lists`, and dense `by_name: Vec<u32>` table.
//! - **Cold view**: Retains `&'a GlobalArena` untouched so binder names,
//!   `BinderInfo`, `MData`, and hierarchical `NameNode`s remain available for
//!   diagnostics, LSP, and future elaborator integration.

use std::borrow::Cow;

use num_bigint::BigUint;
use rustc_hash::FxHashSet;

use super::index::{fold, mix, Index};
use super::readback::format_name;
use super::{V2Error, R};
use crate::arena::intern::{expr_uses, GlobalArena, WellKnownNames};
use crate::kernel::decl::expr_has_loose_bvar_exact;
use crate::kernel::CheckPolicy;
use crate::types::{
    expr_flags, Decl, DefinitionSafety, ExprId, ExprTag, LevelNode, NameId, NameNode, QuotKind,
    ReducibilityHints,
};

pub(crate) type E = u32;
pub(crate) type Name = u32;
pub(crate) type List = u32;

pub(crate) const TAG_BVAR: u32 = 0;
pub(crate) const TAG_SORT: u32 = 1;
pub(crate) const TAG_CONST: u32 = 2;
pub(crate) const TAG_APP: u32 = 3;
pub(crate) const TAG_LAM: u32 = 4;
pub(crate) const TAG_PI: u32 = 5;
pub(crate) const TAG_LET: u32 = 6;
pub(crate) const TAG_NAT: u32 = 7;
pub(crate) const TAG_STR: u32 = 8;
pub(crate) const TAG_PROJ: u32 = 9;
pub(crate) const TAG_FVAR: u32 = 10;
pub(crate) const TAG_INVALID: u32 = 15;

pub(crate) const NAT_INLINE_U32: u32 = 0;
pub(crate) const NAT_TABLE_U64: u32 = 1;
pub(crate) const NAT_COLD_BIG: u32 = 2;

const MAX_28BIT: usize = 1 << 28;
const A_MASK: u32 = (1 << 28) - 1;

pub(crate) const HIGH_USE: u16 = expr_uses::HIGH;
pub(crate) const OPEN_LEVELS: u16 = expr_uses::OPEN_LEVELS;
pub(crate) const BVAR_MASK: u16 = expr_uses::LOW_MASK | expr_uses::HIGH;

/// Compact 8-byte hot source expression node.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct SrcExpr(pub(crate) u32, pub(crate) u32);

const _: () = assert!(std::mem::size_of::<SrcExpr>() == 8);

impl SrcExpr {
    #[inline(always)]
    pub(crate) const fn new(tag: u32, a: u32, b: u32) -> Self {
        Self((tag << 28) | (a & A_MASK), b)
    }

    #[inline(always)]
    pub(crate) const fn tag(self) -> u32 {
        self.0 >> 28
    }

    #[inline(always)]
    pub(crate) const fn a(self) -> u32 {
        self.0 & A_MASK
    }

    #[inline(always)]
    pub(crate) const fn b(self) -> u32 {
        self.1
    }
}

/// Deduplicated flat pool of `u32` slices (used for universe parameter/argument lists).
/// List ID `0` is always the empty slice `&[]`.
#[derive(Default)]
pub(crate) struct Lists {
    items: Vec<u32>,
    spans: Vec<(u32, u32)>,
    index: Index,
}

impl Lists {
    pub(crate) fn new() -> Self {
        let mut s = Self::default();
        s.spans.push((0, 0));
        s
    }

    #[inline(always)]
    pub(crate) fn get(&self, id: List) -> &[u32] {
        let (start, len) = self.spans[id as usize];
        &self.items[start as usize..][..len as usize]
    }

    #[inline]
    pub(crate) fn intern(&mut self, slice: &[u32]) -> List {
        if slice.is_empty() {
            return 0;
        }
        let mut h = slice.len() as u32;
        for &x in slice {
            h = fold(h, x);
        }
        let hash = mix(h, slice.len() as u32);
        let items = &self.items;
        let spans = &self.spans;
        let next_id = spans.len();
        if let Some(existing) = self.index.register(next_id, hash, |id| {
            let (st, ln) = spans[id];
            &items[st as usize..][..ln as usize] == slice
        }) {
            return existing;
        }
        let start = u32::try_from(self.items.len()).expect("Lists item overflow");
        let len = u32::try_from(slice.len()).expect("Lists slice overflow");
        self.items.extend_from_slice(slice);
        self.spans.push((start, len));
        next_id as List
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum DeclKind {
    Axiom,
    Def { rhs: E, height: u32 },
    Thm(E),
    Opaque(E),
    Quot(QuotKind),
    Ind(u32),
    Ctor(u32),
    Rec(u32),
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct DeclEntry {
    pub(crate) name: Name,
    pub(crate) params: List,
    pub(crate) ty: E,
    pub(crate) kind: DeclKind,
    pub(crate) group: u32,
}

#[derive(Clone, Debug)]
pub(crate) struct IndEntry {
    pub(crate) params: u32,
    pub(crate) indices: u32,
    pub(crate) nested: u32,
    pub(crate) rec: bool,
    pub(crate) reflexive: bool,
    pub(crate) ctors: Box<[Name]>,
    pub(crate) all: Box<[Name]>,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct CtorEntry {
    pub(crate) induct: Name,
    pub(crate) idx: u32,
    pub(crate) params: u32,
    pub(crate) fields: u32,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct RecRuleEntry {
    pub(crate) ctor: Name,
    pub(crate) fields: u32,
    pub(crate) rhs: E,
}

#[derive(Clone, Debug)]
pub(crate) struct RecEntry {
    pub(crate) params: u32,
    pub(crate) indices: u32,
    pub(crate) motives: u32,
    pub(crate) minors: u32,
    pub(crate) k: bool,
    pub(crate) rules: Box<[RecRuleEntry]>,
    pub(crate) all: Box<[Name]>,
}

impl RecEntry {
    #[inline(always)]
    pub(crate) fn major(&self) -> usize {
        (self.params + self.motives + self.minors + self.indices) as usize
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Group {
    pub(crate) first: u32,
    pub(crate) end: u32,
}

pub(crate) struct ProgramView<'a> {
    pub(crate) arena: &'a GlobalArena,
    pub(crate) exprs: Vec<SrcExpr>,
    pub(crate) uses: Cow<'a, [u16]>,
    pub(crate) lets: Vec<(E, E)>,
    pub(crate) projs: Vec<(Name, u32)>,
    pub(crate) nat64s: Vec<u64>,
    pub(crate) big: &'a [BigUint],
    pub(crate) strings: &'a [Box<str>],
    pub(crate) levels: &'a [LevelNode],
    pub(crate) lists: Lists,
    pub(crate) decls: Vec<DeclEntry>,
    pub(crate) inds: Vec<IndEntry>,
    pub(crate) ctors: Vec<CtorEntry>,
    pub(crate) recs: Vec<RecEntry>,
    pub(crate) groups: Vec<Group>,
    pub(crate) by_name: Vec<u32>,
    pub(crate) extra_theorems: Vec<DeclEntry>,
    pub(crate) first_decline: Option<NameId>,
    pub(crate) unsafe_skipped: usize,
    pub(crate) trust_axioms: usize,
    pub(crate) inductive_block_count: usize,
    pub(crate) well_known: WellKnownNames,
    pub(crate) type_anns: [Option<Name>; 4],
}

#[inline]
fn strip_mdata(arena: &GlobalArena, mut id: u32) -> R<u32> {
    let mut hops = 0usize;
    loop {
        let Some(hot) = arena.expr_hot.get(id as usize) else {
            return Err(V2Error::invalid(
                "INVALID_EXPR",
                format!("ExprId({id}) out of bounds"),
            ));
        };
        if hot.tag != ExprTag::MData {
            return Ok(id);
        }
        id = hot.a;
        hops += 1;
        if hops > arena.expr_hot.len() {
            return Err(V2Error::invalid("INVALID_EXPR", "cyclic MData chain"));
        }
    }
}

fn check_dup_level_params(arena: &GlobalArena, decl_name: NameId, params: &[NameId]) -> R<()> {
    if params.len() <= 1 {
        return Ok(());
    }
    if params.len() <= 16 {
        for (i, &lp) in params.iter().enumerate() {
            if params[..i].contains(&lp) {
                return Err(V2Error::invalid(
                    "DUP_LEVEL_PARAM",
                    format!(
                        "duplicate level parameter {} in {}",
                        format_name(arena, lp),
                        format_name(arena, decl_name)
                    ),
                ));
            }
        }
    } else {
        let mut seen = FxHashSet::with_capacity_and_hasher(params.len(), Default::default());
        for &lp in params {
            if !seen.insert(lp) {
                return Err(V2Error::invalid(
                    "DUP_LEVEL_PARAM",
                    format!(
                        "duplicate level parameter {} in {}",
                        format_name(arena, lp),
                        format_name(arena, decl_name)
                    ),
                ));
            }
        }
    }
    Ok(())
}

fn check_decl_root_expr(
    arena: &GlobalArena,
    decl_name: NameId,
    level_params: &[NameId],
    expr: ExprId,
) -> R<E> {
    let Some(hot) = arena.expr_hot.get(expr.0 as usize) else {
        return Err(V2Error::invalid(
            "INVALID_EXPR",
            format!(
                "ExprId({}) out of bounds in {}",
                expr.0,
                format_name(arena, decl_name)
            ),
        ));
    };
    if hot.loose_bvar_range != 0
        && (hot.loose_bvar_range != u16::MAX || expr_has_loose_bvar_exact(arena, expr))
    {
        return Err(V2Error::invalid(
            "LOOSE_BVAR",
            format!(
                "expression in {} contains loose BVar (range={})",
                format_name(arena, decl_name),
                hot.loose_bvar_range
            ),
        ));
    }
    if (hot.flags & expr_flags::HAS_FVAR) != 0 {
        return Err(V2Error::invalid(
            "LOOSE_FVAR",
            format!(
                "expression in {} contains free variable (FVar)",
                format_name(arena, decl_name)
            ),
        ));
    }
    if level_params.is_empty() && (hot.flags & expr_flags::HAS_LEVEL_PARAM) != 0 {
        return Err(V2Error::invalid(
            "UNDECLARED_LEVEL_PARAM",
            format!(
                "expression in {} references undeclared universe parameter",
                format_name(arena, decl_name)
            ),
        ));
    }
    strip_mdata(arena, expr.0)
}

fn is_decl_unsafe(decl: &Decl) -> bool {
    match decl {
        Decl::Axiom { is_unsafe, .. } | Decl::Opaque { is_unsafe, .. } => *is_unsafe,
        Decl::Definition { safety, .. } => *safety == DefinitionSafety::Unsafe,
        Decl::Theorem { .. } | Decl::Quot { .. } => false,
        Decl::Inductive(i) => i.is_unsafe,
        Decl::Constructor(c) => c.is_unsafe,
        Decl::Recursor(r) => r.is_unsafe,
    }
}

fn expr_mentions_const(arena: &GlobalArena, root: ExprId, target: NameId) -> bool {
    let mut stack = vec![root];
    let mut seen = FxHashSet::default();
    while let Some(id) = stack.pop() {
        if !seen.insert(id) {
            continue;
        }
        let Some(e) = arena.expr_hot.get(id.0 as usize) else {
            continue;
        };
        match e.tag {
            ExprTag::Const => {
                if NameId(e.a) == target {
                    return true;
                }
            }
            ExprTag::Proj => stack.push(ExprId(e.c)),
            ExprTag::MData => stack.push(ExprId(e.a)),
            ExprTag::App | ExprTag::Lam | ExprTag::ForallE => {
                stack.push(ExprId(e.a));
                stack.push(ExprId(e.b));
            }
            ExprTag::LetE => {
                stack.push(ExprId(e.a));
                stack.push(ExprId(e.b));
                stack.push(ExprId(e.c));
            }
            ExprTag::BVar | ExprTag::Sort | ExprTag::LitNat | ExprTag::LitStr | ExprTag::FVar => {}
        }
    }
    false
}

fn is_compiler_partial(arena: &GlobalArena, decl: &Decl) -> bool {
    matches!(
        decl,
        Decl::Definition {
            name,
            val,
            safety: DefinitionSafety::Partial,
            ..
        } if matches!(
            arena.names.get(name.0 as usize),
            Some(NameNode::Str { s, .. }) if s.as_ref() == "_unsafe_rec"
        ) || expr_mentions_const(arena, *val, *name)
    )
}

fn compute_uses_fallback(exprs: &[SrcExpr], lets: &[(E, E)], levels: &[LevelNode], lists: &Lists) -> Vec<u16> {
    let mut level_open = vec![false; levels.len()];
    for (i, &ln) in levels.iter().enumerate() {
        level_open[i] = match ln {
            LevelNode::Zero => false,
            LevelNode::Param(_) => true,
            LevelNode::Succ(x) => level_open.get(x.0 as usize).copied().unwrap_or(false),
            LevelNode::Max(x, y) | LevelNode::IMax(x, y) => {
                level_open.get(x.0 as usize).copied().unwrap_or(false)
                    || level_open.get(y.0 as usize).copied().unwrap_or(false)
            }
        };
    }
    // Conservative fixed-point / bottom-up uses computation when arena.expr_uses wasn't populated.
    let n = exprs.len();
    let mut uses = vec![0u16; n];
    let mut visited = vec![0u8; n]; // 0 = unvisited, 1 = on-stack, 2 = done
    let mut stack: Vec<(usize, bool)> = Vec::new();
    for root in 0..n {
        if visited[root] == 2 {
            continue;
        }
        stack.push((root, false));
        while let Some((i, post)) = stack.pop() {
            if !post {
                if visited[i] == 2 {
                    continue;
                }
                visited[i] = 1;
                stack.push((i, true));
                let node = exprs[i];
                match node.tag() {
                    TAG_APP | TAG_LAM | TAG_PI => {
                        let a = node.a() as usize;
                        let b = node.b() as usize;
                        if a < n && visited[a] == 0 {
                            stack.push((a, false));
                        }
                        if b < n && visited[b] == 0 {
                            stack.push((b, false));
                        }
                    }
                    TAG_LET => {
                        let (ty, val) = lets[node.a() as usize];
                        for c in [ty as usize, val as usize, node.b() as usize] {
                            if c < n && visited[c] == 0 {
                                stack.push((c, false));
                            }
                        }
                    }
                    TAG_PROJ => {
                        let b = node.b() as usize;
                        if b < n && visited[b] == 0 {
                            stack.push((b, false));
                        }
                    }
                    _ => {}
                }
            } else {
                let node = exprs[i];
                uses[i] = match node.tag() {
                    TAG_BVAR => expr_uses::bvar(node.b()),
                    TAG_SORT => {
                        if level_open.get(node.b() as usize).copied().unwrap_or(false) {
                            OPEN_LEVELS
                        } else {
                            0
                        }
                    }
                    TAG_CONST => {
                        let open = lists
                            .get(node.b())
                            .iter()
                            .any(|&u| level_open.get(u as usize).copied().unwrap_or(false));
                        if open { OPEN_LEVELS } else { 0 }
                    }
                    TAG_APP => {
                        uses.get(node.a() as usize).copied().unwrap_or(0)
                            | uses.get(node.b() as usize).copied().unwrap_or(0)
                    }
                    TAG_LAM | TAG_PI => {
                        uses.get(node.a() as usize).copied().unwrap_or(0)
                            | expr_uses::under_binder(
                                uses.get(node.b() as usize).copied().unwrap_or(0),
                            )
                    }
                    TAG_LET => {
                        let (ty, val) = lets[node.a() as usize];
                        uses.get(ty as usize).copied().unwrap_or(0)
                            | uses.get(val as usize).copied().unwrap_or(0)
                            | expr_uses::under_binder(
                                uses.get(node.b() as usize).copied().unwrap_or(0),
                            )
                    }
                    TAG_PROJ => uses.get(node.b() as usize).copied().unwrap_or(0),
                    _ => 0,
                };
                visited[i] = 2;
            }
        }
    }
    uses
}

impl<'a> ProgramView<'a> {
    pub(crate) fn from_arena(arena: &'a GlobalArena, policy: CheckPolicy) -> R<Self> {
        if arena.expr_hot.len() >= MAX_28BIT {
            return Err(V2Error::declined(format!(
                "expression count {} exceeds 28-bit index limit",
                arena.expr_hot.len()
            )));
        }
        if arena.names.len() >= MAX_28BIT {
            return Err(V2Error::declined(format!(
                "name count {} exceeds 28-bit index limit",
                arena.names.len()
            )));
        }
        if arena.decls.len() >= u32::MAX as usize {
            return Err(V2Error::invalid(
                "TOO_MANY_DECLS",
                format!("declaration count {} exceeds u32 capacity", arena.decls.len()),
            ));
        }

        let well_known = WellKnownNames::from_arena(arena);
        let type_anns = [
            arena.lookup_name_path(&["outParam"]).map(|n| n.0),
            arena.lookup_name_path(&["semiOutParam"]).map(|n| n.0),
            arena.lookup_name_path(&["optParam"]).map(|n| n.0),
            arena.lookup_name_path(&["autoParam"]).map(|n| n.0),
        ];

        let mut lists = Lists::new();
        let mut lets: Vec<(E, E)> = Vec::new();
        let mut projs: Vec<(Name, u32)> = Vec::new();
        let mut nat64s: Vec<u64> = Vec::new();
        let mut lvl_buf: Vec<u32> = Vec::with_capacity(8);

        // Translate `arena.expr_hot` -> compact 8B `SrcExpr` in one linear pass,
        // transparently resolving any `MData` child references.
        let mut exprs: Vec<SrcExpr> = Vec::with_capacity(arena.expr_hot.len());
        let mut has_mdata = false;
        for (idx, hot) in arena.expr_hot.iter().enumerate() {
            let src = match hot.tag {
                ExprTag::BVar => SrcExpr::new(TAG_BVAR, 0, hot.a),
                ExprTag::Sort => {
                    if (hot.a as usize) >= arena.levels.len() {
                        return Err(V2Error::invalid(
                            "INVALID_LEVEL",
                            format!("LevelId({}) out of bounds in expr {idx}", hot.a),
                        ));
                    }
                    SrcExpr::new(TAG_SORT, 0, hot.a)
                }
                ExprTag::Const => {
                    let list_id = if hot.c == 0 {
                        0
                    } else {
                        let start = hot.b as usize;
                        let end = start.saturating_add(hot.c as usize);
                        let Some(slice) = arena.cold_levels.get(start..end) else {
                            return Err(V2Error::invalid(
                                "INVALID_LEVEL_SLICE",
                                format!("Const level slice out of bounds in expr {idx}"),
                            ));
                        };
                        lvl_buf.clear();
                        for &lid in slice {
                            if (lid.0 as usize) >= arena.levels.len() {
                                return Err(V2Error::invalid(
                                    "INVALID_LEVEL",
                                    format!("LevelId({}) out of bounds in Const expr {idx}", lid.0),
                                ));
                            }
                            lvl_buf.push(lid.0);
                        }
                        lists.intern(&lvl_buf)
                    };
                    SrcExpr::new(TAG_CONST, hot.a, list_id)
                }
                ExprTag::App => {
                    let f = strip_mdata(arena, hot.a)?;
                    let x = strip_mdata(arena, hot.b)?;
                    SrcExpr::new(TAG_APP, f, x)
                }
                ExprTag::Lam => {
                    let d = strip_mdata(arena, hot.a)?;
                    let b = strip_mdata(arena, hot.b)?;
                    SrcExpr::new(TAG_LAM, d, b)
                }
                ExprTag::ForallE => {
                    let d = strip_mdata(arena, hot.a)?;
                    let b = strip_mdata(arena, hot.b)?;
                    SrcExpr::new(TAG_PI, d, b)
                }
                ExprTag::LetE => {
                    let ty = strip_mdata(arena, hot.a)?;
                    let val = strip_mdata(arena, hot.b)?;
                    let body = strip_mdata(arena, hot.c)?;
                    let let_idx = lets.len();
                    if let_idx >= MAX_28BIT {
                        return Err(V2Error::declined("Let node count exceeds 28-bit limit"));
                    }
                    lets.push((ty, val));
                    SrcExpr::new(TAG_LET, let_idx as u32, body)
                }
                ExprTag::LitNat => {
                    if hot.c == 0 {
                        if hot.b == 0 {
                            SrcExpr::new(TAG_NAT, NAT_INLINE_U32, hot.a)
                        } else {
                            let v = u64::from(hot.a) | (u64::from(hot.b) << 32);
                            let idx64 = u32::try_from(nat64s.len()).expect("nat64 table overflow");
                            nat64s.push(v);
                            SrcExpr::new(TAG_NAT, NAT_TABLE_U64, idx64)
                        }
                    } else {
                        let big_idx = hot.c - 1;
                        if (big_idx as usize) >= arena.cold_bignats.len() {
                            return Err(V2Error::invalid(
                                "INVALID_BIGNAT",
                                format!("cold_bignats index {big_idx} out of bounds"),
                            ));
                        }
                        SrcExpr::new(TAG_NAT, NAT_COLD_BIG, big_idx)
                    }
                }
                ExprTag::LitStr => {
                    if (hot.a as usize) >= arena.cold_strings.len() {
                        return Err(V2Error::invalid(
                            "INVALID_STRING",
                            format!("cold_strings index {} out of bounds", hot.a),
                        ));
                    }
                    SrcExpr::new(TAG_STR, 0, hot.a)
                }
                ExprTag::Proj => {
                    let s = strip_mdata(arena, hot.c)?;
                    let proj_idx = projs.len();
                    if proj_idx >= MAX_28BIT {
                        return Err(V2Error::declined("Proj node count exceeds 28-bit limit"));
                    }
                    projs.push((hot.a, hot.b));
                    SrcExpr::new(TAG_PROJ, proj_idx as u32, s)
                }
                ExprTag::MData => {
                    has_mdata = true;
                    SrcExpr::new(TAG_INVALID, 0, 0)
                }
                ExprTag::FVar => SrcExpr::new(TAG_FVAR, 0, hot.a),
            };
            exprs.push(src);
        }

        // Fill `MData` slots with their resolved inner `SrcExpr` so direct lookup is always valid.
        if has_mdata {
            for idx in 0..arena.expr_hot.len() {
                if arena.expr_hot[idx].tag == ExprTag::MData {
                    let inner = strip_mdata(arena, idx as u32)?;
                    exprs[idx] = exprs[inner as usize];
                }
            }
        }

        let uses: Cow<'a, [u16]> = if arena.expr_uses.len() == exprs.len() {
            Cow::Borrowed(&arena.expr_uses)
        } else {
            Cow::Owned(compute_uses_fallback(&exprs, &lets, &arena.levels, &lists))
        };

        let mut decls: Vec<DeclEntry> = Vec::with_capacity(arena.decls.len());
        let mut inds: Vec<IndEntry> = Vec::new();
        let mut ctors: Vec<CtorEntry> = Vec::new();
        let mut recs: Vec<RecEntry> = Vec::new();
        let mut groups: Vec<Group> = Vec::with_capacity(arena.decls.len());
        let mut by_name: Vec<u32> = vec![u32::MAX; arena.names.len().max(1)];
        let mut seen_names: Vec<bool> = vec![false; arena.names.len().max(1)];
        let mut first_decline: Option<NameId> = None;
        let mut unsafe_skipped = 0usize;
        let mut trust_axioms = 0usize;
        let mut inductive_block_count = 0usize;

        let mut intern_name_list = |lists: &mut Lists, ns: &[NameId]| -> List {
            lvl_buf.clear();
            for &n in ns {
                lvl_buf.push(n.0);
            }
            lists.intern(&lvl_buf)
        };

        let register_name = |seen: &mut Vec<bool>, by_name: &mut Vec<u32>, name: NameId, decl_id: u32| -> R<()> {
            let ni = name.0 as usize;
            if ni >= seen.len() {
                seen.resize(ni + 1, false);
                by_name.resize(ni + 1, u32::MAX);
            }
            if seen[ni] {
                return Err(V2Error::invalid(
                    "DUP_DECL",
                    format!("duplicate declaration: {}", format_name(arena, name)),
                ));
            }
            seen[ni] = true;
            by_name[ni] = decl_id;
            Ok(())
        };

        let mut block_idx = 0usize;
        let mut decl_idx = 0usize;
        while decl_idx < arena.decls.len() {
            if let Some(span) = arena.inductive_blocks.get(block_idx).copied() {
                if span.types_start as usize == decl_idx {
                    if span.types_start >= span.types_end
                        || span.types_end > span.ctors_start
                        || span.ctors_start > span.ctors_end
                        || span.ctors_end > span.recs_start
                        || span.recs_start > span.recs_end
                        || (span.recs_end as usize) > arena.decls.len()
                    {
                        return Err(V2Error::invalid(
                            "INVALID_IND_BLOCK",
                            "malformed inductive block span",
                        ));
                    }
                    let block_slice = &arena.decls[span.types_start as usize..span.recs_end as usize];
                    let any_unsafe = block_slice.iter().any(is_decl_unsafe);
                    if any_unsafe {
                        match policy {
                            CheckPolicy::StrictArena => {
                                let uname = block_slice
                                    .iter()
                                    .find(|d| is_decl_unsafe(d))
                                    .map(|d| format_name(arena, d.name()))
                                    .unwrap_or_default();
                                return Err(V2Error::invalid(
                                    "UNSAFE_IND",
                                    format!("unsafe inductive declaration: {uname}"),
                                ));
                            }
                            CheckPolicy::OleanLibrary => {
                                unsafe_skipped += block_slice.len();
                                decl_idx = span.recs_end as usize;
                                block_idx += 1;
                                continue;
                            }
                        }
                    }

                    let group_id = groups.len() as u32;
                    let group_first = decls.len() as u32;
                    for raw_idx in span.types_start..span.recs_end {
                        let d = &arena.decls[raw_idx as usize];
                        let name = d.name();
                        let new_id = decls.len() as u32;
                        register_name(&mut seen_names, &mut by_name, name, new_id)?;
                        let entry = match d {
                            Decl::Inductive(info) => {
                                check_dup_level_params(arena, info.name, &info.level_params)?;
                                let ty = check_decl_root_expr(arena, info.name, &info.level_params, info.ty)?;
                                let params = intern_name_list(&mut lists, &info.level_params);
                                let ind_id = inds.len() as u32;
                                inds.push(IndEntry {
                                    params: info.num_params,
                                    indices: info.num_indices,
                                    nested: info.num_nested,
                                    rec: info.is_rec,
                                    reflexive: info.is_reflexive,
                                    ctors: info.ctors.iter().map(|c| c.0).collect(),
                                    all: info.all.iter().map(|a| a.0).collect(),
                                });
                                DeclEntry {
                                    name: info.name.0,
                                    params,
                                    ty,
                                    kind: DeclKind::Ind(ind_id),
                                    group: group_id,
                                }
                            }
                            Decl::Constructor(info) => {
                                check_dup_level_params(arena, info.name, &info.level_params)?;
                                let ty = check_decl_root_expr(arena, info.name, &info.level_params, info.ty)?;
                                let params = intern_name_list(&mut lists, &info.level_params);
                                let ctor_id = ctors.len() as u32;
                                ctors.push(CtorEntry {
                                    induct: info.indep_ind.0,
                                    idx: info.cidx,
                                    params: info.num_params,
                                    fields: info.num_fields,
                                });
                                DeclEntry {
                                    name: info.name.0,
                                    params,
                                    ty,
                                    kind: DeclKind::Ctor(ctor_id),
                                    group: group_id,
                                }
                            }
                            Decl::Recursor(info) => {
                                check_dup_level_params(arena, info.name, &info.level_params)?;
                                let ty = check_decl_root_expr(arena, info.name, &info.level_params, info.ty)?;
                                let params = intern_name_list(&mut lists, &info.level_params);
                                let mut rules = Vec::with_capacity(info.rules.len());
                                for rule in info.rules.iter() {
                                    let rhs = check_decl_root_expr(
                                        arena,
                                        info.name,
                                        &info.level_params,
                                        rule.rhs,
                                    )?;
                                    rules.push(RecRuleEntry {
                                        ctor: rule.ctor.0,
                                        fields: rule.nfields,
                                        rhs,
                                    });
                                }
                                let rec_id = recs.len() as u32;
                                recs.push(RecEntry {
                                    params: info.num_params,
                                    indices: info.num_indices,
                                    motives: info.num_motives,
                                    minors: info.num_minors,
                                    k: info.k,
                                    rules: rules.into_boxed_slice(),
                                    all: info.all.iter().map(|a| a.0).collect(),
                                });
                                DeclEntry {
                                    name: info.name.0,
                                    params,
                                    ty,
                                    kind: DeclKind::Rec(rec_id),
                                    group: group_id,
                                }
                            }
                            Decl::Axiom { .. }
                            | Decl::Definition { .. }
                            | Decl::Theorem { .. }
                            | Decl::Opaque { .. }
                            | Decl::Quot { .. } => {
                                return Err(V2Error::invalid(
                                    "INVALID_IND_BLOCK",
                                    "non-inductive declaration inside inductive block",
                                ));
                            }
                        };
                        decls.push(entry);
                    }
                    let group_end = decls.len() as u32;
                    groups.push(Group {
                        first: group_first,
                        end: group_end,
                    });
                    inductive_block_count += 1;
                    decl_idx = span.recs_end as usize;
                    block_idx += 1;
                    continue;
                }
            }

            let d = &arena.decls[decl_idx];
            match d {
                Decl::Axiom {
                    name,
                    level_params,
                    ty,
                    is_unsafe,
                } => {
                    if well_known.is_decline_axiom(*name) {
                        match policy {
                            CheckPolicy::StrictArena => {
                                first_decline = Some(*name);
                                break;
                            }
                            CheckPolicy::OleanLibrary => {
                                trust_axioms += 1;
                            }
                        }
                    }
                    if *is_unsafe {
                        match policy {
                            CheckPolicy::StrictArena => {
                                return Err(V2Error::invalid(
                                    "UNSAFE_AXIOM",
                                    format!("unsafe axiom: {}", format_name(arena, *name)),
                                ));
                            }
                            CheckPolicy::OleanLibrary => {
                                unsafe_skipped += 1;
                                decl_idx += 1;
                                continue;
                            }
                        }
                    }
                    let new_id = decls.len() as u32;
                    register_name(&mut seen_names, &mut by_name, *name, new_id)?;
                    check_dup_level_params(arena, *name, level_params)?;
                    let ty_src = check_decl_root_expr(arena, *name, level_params, *ty)?;
                    let params = intern_name_list(&mut lists, level_params);
                    let group_id = groups.len() as u32;
                    decls.push(DeclEntry {
                        name: name.0,
                        params,
                        ty: ty_src,
                        kind: DeclKind::Axiom,
                        group: group_id,
                    });
                    groups.push(Group {
                        first: new_id,
                        end: new_id + 1,
                    });
                }
                Decl::Definition {
                    name,
                    level_params,
                    ty,
                    val,
                    hints,
                    safety,
                    all: _,
                } => {
                    match (policy, *safety) {
                        (CheckPolicy::StrictArena, DefinitionSafety::Safe) => {}
                        (
                            CheckPolicy::StrictArena,
                            DefinitionSafety::Unsafe | DefinitionSafety::Partial,
                        ) => {
                            return Err(V2Error::invalid(
                                "UNSAFE_DEF",
                                format!(
                                    "non-safe definition {} ({safety:?})",
                                    format_name(arena, *name)
                                ),
                            ));
                        }
                        (CheckPolicy::OleanLibrary, DefinitionSafety::Unsafe) => {
                            unsafe_skipped += 1;
                            decl_idx += 1;
                            continue;
                        }
                        (CheckPolicy::OleanLibrary, DefinitionSafety::Partial) => {
                            if is_compiler_partial(arena, d) {
                                decl_idx += 1;
                                continue;
                            }
                        }
                        (CheckPolicy::OleanLibrary, DefinitionSafety::Safe) => {}
                    }
                    let new_id = decls.len() as u32;
                    register_name(&mut seen_names, &mut by_name, *name, new_id)?;
                    check_dup_level_params(arena, *name, level_params)?;
                    let ty_src = check_decl_root_expr(arena, *name, level_params, *ty)?;
                    let val_src = check_decl_root_expr(arena, *name, level_params, *val)?;
                    let params = intern_name_list(&mut lists, level_params);
                    let kind = if *safety == DefinitionSafety::Partial {
                        DeclKind::Opaque(val_src)
                    } else {
                        let height = match *hints {
                            ReducibilityHints::Opaque => 0,
                            ReducibilityHints::Abbrev => u32::MAX,
                            ReducibilityHints::Regular(h) => h,
                        };
                        DeclKind::Def {
                            rhs: val_src,
                            height,
                        }
                    };
                    let group_id = groups.len() as u32;
                    decls.push(DeclEntry {
                        name: name.0,
                        params,
                        ty: ty_src,
                        kind,
                        group: group_id,
                    });
                    groups.push(Group {
                        first: new_id,
                        end: new_id + 1,
                    });
                }
                Decl::Theorem {
                    name,
                    level_params,
                    ty,
                    val,
                    all: _,
                } => {
                    let new_id = decls.len() as u32;
                    register_name(&mut seen_names, &mut by_name, *name, new_id)?;
                    check_dup_level_params(arena, *name, level_params)?;
                    let ty_src = check_decl_root_expr(arena, *name, level_params, *ty)?;
                    let val_src = check_decl_root_expr(arena, *name, level_params, *val)?;
                    let params = intern_name_list(&mut lists, level_params);
                    let group_id = groups.len() as u32;
                    decls.push(DeclEntry {
                        name: name.0,
                        params,
                        ty: ty_src,
                        kind: DeclKind::Thm(val_src),
                        group: group_id,
                    });
                    groups.push(Group {
                        first: new_id,
                        end: new_id + 1,
                    });
                }
                Decl::Opaque {
                    name,
                    level_params,
                    ty,
                    val,
                    is_unsafe,
                    all: _,
                } => {
                    if *is_unsafe {
                        match policy {
                            CheckPolicy::StrictArena => {
                                return Err(V2Error::invalid(
                                    "UNSAFE_OPAQUE",
                                    format!("unsafe opaque: {}", format_name(arena, *name)),
                                ));
                            }
                            CheckPolicy::OleanLibrary => {
                                unsafe_skipped += 1;
                                decl_idx += 1;
                                continue;
                            }
                        }
                    }
                    let new_id = decls.len() as u32;
                    register_name(&mut seen_names, &mut by_name, *name, new_id)?;
                    check_dup_level_params(arena, *name, level_params)?;
                    let ty_src = check_decl_root_expr(arena, *name, level_params, *ty)?;
                    let val_src = check_decl_root_expr(arena, *name, level_params, *val)?;
                    let params = intern_name_list(&mut lists, level_params);
                    let group_id = groups.len() as u32;
                    decls.push(DeclEntry {
                        name: name.0,
                        params,
                        ty: ty_src,
                        kind: DeclKind::Opaque(val_src),
                        group: group_id,
                    });
                    groups.push(Group {
                        first: new_id,
                        end: new_id + 1,
                    });
                }
                Decl::Quot {
                    name,
                    level_params,
                    ty,
                    kind,
                } => {
                    let new_id = decls.len() as u32;
                    register_name(&mut seen_names, &mut by_name, *name, new_id)?;
                    check_dup_level_params(arena, *name, level_params)?;
                    let ty_src = check_decl_root_expr(arena, *name, level_params, *ty)?;
                    let params = intern_name_list(&mut lists, level_params);
                    let group_id = groups.len() as u32;
                    decls.push(DeclEntry {
                        name: name.0,
                        params,
                        ty: ty_src,
                        kind: DeclKind::Quot(*kind),
                        group: group_id,
                    });
                    groups.push(Group {
                        first: new_id,
                        end: new_id + 1,
                    });
                }
                Decl::Inductive(_) | Decl::Constructor(_) | Decl::Recursor(_) => {
                    return Err(V2Error::invalid(
                        "ORPHAN_IND_DECL",
                        "inductive/constructor/recursor declaration outside inductive block",
                    ));
                }
            }
            decl_idx += 1;
        }

        if first_decline.is_none() && block_idx != arena.inductive_blocks.len() {
            return Err(V2Error::invalid(
                "UNCONSUMED_IND_BLOCK",
                "inductive block span did not align with declaration stream",
            ));
        }

        let mut extra_theorems = Vec::with_capacity(arena.extra_theorems.len());
        if first_decline.is_none() {
            for td in &arena.extra_theorems {
                if let Decl::Theorem {
                    name,
                    level_params,
                    ty,
                    val,
                    all: _,
                } = td
                {
                    check_dup_level_params(arena, *name, level_params)?;
                    let ty_src = check_decl_root_expr(arena, *name, level_params, *ty)?;
                    let val_src = check_decl_root_expr(arena, *name, level_params, *val)?;
                    let params = intern_name_list(&mut lists, level_params);
                    extra_theorems.push(DeclEntry {
                        name: name.0,
                        params,
                        ty: ty_src,
                        kind: DeclKind::Thm(val_src),
                        group: groups.len() as u32,
                    });
                }
            }
        }

        Ok(Self {
            arena,
            exprs,
            uses,
            lets,
            projs,
            nat64s,
            big: &arena.cold_bignats,
            strings: &arena.cold_strings,
            levels: &arena.levels,
            lists,
            decls,
            inds,
            ctors,
            recs,
            groups,
            by_name,
            extra_theorems,
            first_decline,
            unsafe_skipped,
            trust_axioms,
            inductive_block_count,
            well_known,
            type_anns,
        })
    }

    #[inline(always)]
    pub(crate) fn expr(&self, e: E) -> SrcExpr {
        self.exprs[e as usize]
    }

    #[inline(always)]
    pub(crate) fn get(&self, n: Name) -> Option<DeclEntry> {
        let idx = *self.by_name.get(n as usize)?;
        if idx == u32::MAX {
            None
        } else {
            Some(self.decls[idx as usize])
        }
    }

    #[inline(always)]
    pub(crate) fn ind(&self, n: Name) -> Option<&IndEntry> {
        match self.get(n)?.kind {
            DeclKind::Ind(i) => Some(&self.inds[i as usize]),
            DeclKind::Axiom
            | DeclKind::Def { .. }
            | DeclKind::Thm(_)
            | DeclKind::Opaque(_)
            | DeclKind::Quot(_)
            | DeclKind::Ctor(_)
            | DeclKind::Rec(_) => None,
        }
    }

    #[inline(always)]
    pub(crate) fn ctor(&self, n: Name) -> Option<CtorEntry> {
        match self.get(n)?.kind {
            DeclKind::Ctor(i) => Some(self.ctors[i as usize]),
            DeclKind::Axiom
            | DeclKind::Def { .. }
            | DeclKind::Thm(_)
            | DeclKind::Opaque(_)
            | DeclKind::Quot(_)
            | DeclKind::Ind(_)
            | DeclKind::Rec(_) => None,
        }
    }

    /// Syntactic check: does a type expression visibly end in `Sort(l)` where `l`
    /// is syntactically guaranteed non-zero (`Succ`, or `Max` with a non-zero branch)?
    /// Used strictly as an optimization shortcut (conservative: false falls back to `prop()`).
    pub(crate) fn returns_type(&self, mut e: E) -> bool {
        let mut hops = 0usize;
        while hops < 1024 {
            let node = self.expr(e);
            if node.tag() == TAG_PI {
                e = node.b();
                hops += 1;
            } else {
                break;
            }
        }
        let node = self.expr(e);
        if node.tag() != TAG_SORT {
            return false;
        }
        self.level_syntactically_nonzero(node.b(), 0)
    }

    fn level_syntactically_nonzero(&self, l: u32, depth: usize) -> bool {
        if depth > 64 {
            return false;
        }
        match self.levels.get(l as usize).copied() {
            Some(LevelNode::Succ(_)) => true,
            Some(LevelNode::Max(a, b)) => {
                self.level_syntactically_nonzero(a.0, depth + 1)
                    || self.level_syntactically_nonzero(b.0, depth + 1)
            }
            Some(LevelNode::IMax(_, b)) => self.level_syntactically_nonzero(b.0, depth + 1),
            Some(LevelNode::Zero | LevelNode::Param(_)) | None => false,
        }
    }

    #[inline]
    pub(crate) fn atomic_text(&self, n: Name) -> Option<&str> {
        match self.arena.names.get(n as usize)? {
            NameNode::Str { parent, s } if *parent == NameId::ANONYMOUS => Some(s.as_ref()),
            NameNode::Anonymous | NameNode::Str { .. } | NameNode::Num { .. } => None,
        }
    }

    #[inline]
    pub(crate) fn lookup_child_str(&self, parent: Name, s: &str) -> Option<Name> {
        self.arena.lookup_name_str(NameId(parent), s).map(|id| id.0)
    }

    #[inline]
    pub(crate) fn lookup_path(&self, path: &[&str]) -> Option<Name> {
        self.arena.lookup_name_path(path).map(|id| id.0)
    }

    #[inline]
    pub(crate) fn display_name(&self, n: Name) -> String {
        format_name(self.arena, NameId(n))
    }
}
