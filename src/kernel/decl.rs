//! Top-level Declaration Checker & Arena Entry Points.
//! OWNER: Role 3 (`inductive-spec`) + Role 0 (`lead`) integration.

use crate::arena::intern::{GlobalArena, InductiveBlockSpan, WellKnownNames};
use crate::kernel::expr_pool::ExprStore;
use crate::kernel::inductive::{self, InductiveBlockRef};
use crate::kernel::quot;
use crate::kernel::{
    defeq, infer, is_compiler_partial, whnf, CheckPolicy, KernelEnv, ParallelEnv, TcState,
};
use crate::sched::{
    CacheStats, DeclDag, MonotonicSessionCache, ParallelDagExecutor, WeightedSchedule,
};
use crate::types::{
    ConstructorInfo, Decl, DeclId, DefinitionSafety, ExprId, ExprTag, InductiveInfo, KernelError,
    KernelOutcome, NameId, QuotKind, RecursorInfo,
};
use memmap2::Mmap;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::fs::File;
use std::ops::{Deref, DerefMut};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::{Duration, Instant};

/// Configuration for `check_arena_with_config`, `check_file_with_config`, and
/// `check_ndjson_bytes_with_config`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CheckConfig {
    /// Worker thread count (`0` = auto-detect all available cores, `1` = single-threaded).
    pub num_threads: usize,
    /// Policy governing `unsafe`/`partial` declarations and compiler-trust axioms.
    pub policy: CheckPolicy,
    /// Maximum entries per shard in `MonotonicSessionCache` (`0` disables caching).
    pub cache_shard_limit: usize,
}

impl Default for CheckConfig {
    fn default() -> Self {
        Self {
            num_threads: 1,
            policy: CheckPolicy::StrictArena,
            cache_shard_limit: 4096,
        }
    }
}

/// Summary statistics returned by `*_with_config` entry points.
#[derive(Clone, Copy, Debug, Default)]
pub struct CheckStats {
    pub total_decls: usize,
    pub safe_checked: usize,
    pub inductive_blocks: usize,
    pub unsafe_skipped: usize,
    pub trust_axioms: usize,
    pub dag_nodes: usize,
    pub dag_edges: usize,
    pub ideal_weighted_speedup: f64,
    pub cache_stats: CacheStats,
    pub dag_time: Duration,
    pub check_time: Duration,
}

pub fn check_file(path: &str) -> KernelOutcome {
    check_file_with_config(path, CheckConfig::default()).0
}

pub fn check_file_with_config(path: &str, config: CheckConfig) -> (KernelOutcome, CheckStats) {
    let file = match File::open(path) {
        Ok(f) => f,
        Err(e) => {
            return (
                KernelOutcome::Declined(format!("cannot open {path}: {e}")),
                CheckStats::default(),
            )
        }
    };
    let meta = match file.metadata() {
        Ok(m) => m,
        Err(e) => {
            return (
                KernelOutcome::Declined(format!("metadata error {path}: {e}")),
                CheckStats::default(),
            )
        }
    };
    if meta.len() == 0 {
        return (
            KernelOutcome::Rejected(KernelError::new("EMPTY_INPUT", "empty file")),
            CheckStats::default(),
        );
    }
    // SAFETY: read-only memory mapping of immutable input file during process lifetime.
    let mmap = match unsafe { Mmap::map(&file) } {
        Ok(m) => m,
        Err(e) => {
            return (
                KernelOutcome::Declined(format!("mmap error {path}: {e}")),
                CheckStats::default(),
            )
        }
    };
    check_ndjson_bytes_with_config(&mmap, config)
}

pub fn check_ndjson_bytes(bytes: &[u8]) -> KernelOutcome {
    check_ndjson_bytes_with_config(bytes, CheckConfig::default()).0
}

pub fn check_ndjson_bytes_with_config(
    bytes: &[u8],
    config: CheckConfig,
) -> (KernelOutcome, CheckStats) {
    if bytes
        .iter()
        .all(|&b| matches!(b, b' ' | b'\t' | b'\r' | b'\n'))
    {
        return (
            KernelOutcome::Rejected(KernelError::new("EMPTY_INPUT", "empty ndjson input")),
            CheckStats::default(),
        );
    }
    match crate::parse::ndjson::parse_ndjson(bytes) {
        Ok(arena) => check_arena_with_config(&arena, config),
        Err(e) if e.code == "UNIMPLEMENTED" => (KernelOutcome::Declined(e.detail), CheckStats::default()),
        Err(e) => (KernelOutcome::Rejected(e), CheckStats::default()),
    }
}

pub fn check_arena(arena: &GlobalArena) -> KernelOutcome {
    check_arena_sequential(arena).0
}

pub fn check_arena_parallel(arena: &GlobalArena, num_threads: usize) -> KernelOutcome {
    check_arena_with_config(
        arena,
        CheckConfig {
            num_threads,
            ..CheckConfig::default()
        },
    )
    .0
}

pub fn check_arena_with_config(
    arena: &GlobalArena,
    config: CheckConfig,
) -> (KernelOutcome, CheckStats) {
    let effective_threads = if config.num_threads == 0 {
        std::thread::available_parallelism().map_or(1, |n| n.get())
    } else {
        config.num_threads
    };
    if effective_threads <= 1 && config.policy == CheckPolicy::StrictArena {
        return check_arena_sequential(arena);
    }
    check_arena_dag_parallel(arena, config, effective_threads)
}

fn check_arena_sequential(arena: &GlobalArena) -> (KernelOutcome, CheckStats) {
    let start = Instant::now();
    let mut stats = CheckStats {
        total_decls: arena.decls.len(),
        ..CheckStats::default()
    };
    let mut env = KernelEnv::new(arena);
    let mut tc = TcState::new(arena);
    let mut block_idx = 0usize;
    let mut decl_idx = 0usize;

    while decl_idx < arena.decls.len() {
        // Check if an atomic `inductive` block starts at `decl_idx`.
        if let Some(span) = arena.inductive_blocks.get(block_idx).copied() {
            if span.types_start as usize == decl_idx {
                match check_inductive_span(&mut env, &mut tc, span) {
                    Ok(()) => {
                        let block_len = (span.recs_end - span.types_start) as usize;
                        stats.inductive_blocks += 1;
                        stats.safe_checked += block_len;
                        decl_idx = span.recs_end as usize;
                        block_idx += 1;
                        continue;
                    }
                    Err(e) if e.code == "UNIMPLEMENTED" => {
                        stats.check_time = start.elapsed();
                        return (KernelOutcome::Declined(e.detail), stats);
                    }
                    Err(mut e) => {
                        let ind_name = match &arena.decls[span.types_start as usize] {
                            Decl::Inductive(ind) => quot::name_to_string(arena, ind.name),
                            _ => format!("ind_block@{}", span.types_start),
                        };
                        prefix_decl_name(&mut e, &ind_name);
                        stats.check_time = start.elapsed();
                        return (KernelOutcome::Rejected(e), stats);
                    }
                }
            } else if (span.types_start as usize) < decl_idx {
                stats.check_time = start.elapsed();
                return (
                    KernelOutcome::Rejected(KernelError::new(
                        "INVALID_IND_BLOCK_SPAN",
                        "inductive block span out of order",
                    )),
                    stats,
                );
            }
        }

        let decl_id = DeclId(decl_idx as u32);
        match &arena.decls[decl_idx] {
            Decl::Axiom {
                name,
                level_params,
                ty,
                is_unsafe,
            } => {
                if env.well_known.is_decline_axiom(*name) {
                    stats.check_time = start.elapsed();
                    return (
                        KernelOutcome::Declined(format!(
                            "unsupported compiler axiom: {}",
                            quot::name_to_string(arena, *name)
                        )),
                        stats,
                    );
                }
                if *is_unsafe {
                    stats.check_time = start.elapsed();
                    return (
                        KernelOutcome::Rejected(KernelError::new(
                            "UNSAFE_AXIOM",
                            format!("unsafe axiom: {}", quot::name_to_string(arena, *name)),
                        )),
                        stats,
                    );
                }
                if let Err(mut e) =
                    check_common_header(arena, &env, tc.decl_cutoff, *name, level_params, &[*ty])
                {
                    prefix_decl_name(&mut e, &quot::name_to_string(arena, *name));
                    stats.check_time = start.elapsed();
                    return (KernelOutcome::Rejected(e), stats);
                }
                tc.reset_for_decl(&env, level_params);
                match infer_and_ensure_sort(&env, &mut tc, *ty) {
                    Ok(()) => {
                        env.registered.insert(*name, decl_id);
                        stats.safe_checked += 1;
                    }
                    Err(e) if e.code == "UNIMPLEMENTED" => {
                        stats.check_time = start.elapsed();
                        return (KernelOutcome::Declined(e.detail), stats);
                    }
                    Err(mut e) => {
                        prefix_decl_name(&mut e, &quot::name_to_string(arena, *name));
                        stats.check_time = start.elapsed();
                        return (KernelOutcome::Rejected(e), stats);
                    }
                }
            }
            Decl::Definition {
                name,
                level_params,
                ty,
                val,
                hints: _,
                safety,
                all: _,
            } => {
                if *safety != DefinitionSafety::Safe {
                    stats.check_time = start.elapsed();
                    return (
                        KernelOutcome::Rejected(KernelError::new(
                            "UNSAFE_DEF",
                            format!(
                                "non-safe definition {} ({safety:?})",
                                quot::name_to_string(arena, *name)
                            ),
                        )),
                        stats,
                    );
                }
                if let Err(mut e) = check_common_header(
                    arena,
                    &env,
                    tc.decl_cutoff,
                    *name,
                    level_params,
                    &[*ty, *val],
                ) {
                    prefix_decl_name(&mut e, &quot::name_to_string(arena, *name));
                    stats.check_time = start.elapsed();
                    return (KernelOutcome::Rejected(e), stats);
                }
                tc.reset_for_decl(&env, level_params);
                match check_typed_value(&env, &mut tc, *name, *ty, *val, false) {
                    Ok(()) => {
                        env.registered.insert(*name, decl_id);
                        stats.safe_checked += 1;
                    }
                    Err(e) if e.code == "UNIMPLEMENTED" => {
                        stats.check_time = start.elapsed();
                        return (KernelOutcome::Declined(e.detail), stats);
                    }
                    Err(mut e) => {
                        prefix_decl_name(&mut e, &quot::name_to_string(arena, *name));
                        stats.check_time = start.elapsed();
                        return (KernelOutcome::Rejected(e), stats);
                    }
                }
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
                    stats.check_time = start.elapsed();
                    return (
                        KernelOutcome::Rejected(KernelError::new(
                            "UNSAFE_OPAQUE",
                            format!("unsafe opaque: {}", quot::name_to_string(arena, *name)),
                        )),
                        stats,
                    );
                }
                if let Err(mut e) = check_common_header(
                    arena,
                    &env,
                    tc.decl_cutoff,
                    *name,
                    level_params,
                    &[*ty, *val],
                ) {
                    prefix_decl_name(&mut e, &quot::name_to_string(arena, *name));
                    stats.check_time = start.elapsed();
                    return (KernelOutcome::Rejected(e), stats);
                }
                tc.reset_for_decl(&env, level_params);
                match check_typed_value(&env, &mut tc, *name, *ty, *val, false) {
                    Ok(()) => {
                        env.registered.insert(*name, decl_id);
                        stats.safe_checked += 1;
                    }
                    Err(e) if e.code == "UNIMPLEMENTED" => {
                        stats.check_time = start.elapsed();
                        return (KernelOutcome::Declined(e.detail), stats);
                    }
                    Err(mut e) => {
                        prefix_decl_name(&mut e, &quot::name_to_string(arena, *name));
                        stats.check_time = start.elapsed();
                        return (KernelOutcome::Rejected(e), stats);
                    }
                }
            }
            Decl::Theorem {
                name,
                level_params,
                ty,
                val,
                all: _,
            } => {
                if let Err(mut e) = check_common_header(
                    arena,
                    &env,
                    tc.decl_cutoff,
                    *name,
                    level_params,
                    &[*ty, *val],
                ) {
                    prefix_decl_name(&mut e, &quot::name_to_string(arena, *name));
                    stats.check_time = start.elapsed();
                    return (KernelOutcome::Rejected(e), stats);
                }
                tc.reset_for_decl(&env, level_params);
                match check_typed_value(&env, &mut tc, *name, *ty, *val, true) {
                    Ok(()) => {
                        env.registered.insert(*name, decl_id);
                        stats.safe_checked += 1;
                    }
                    Err(e) if e.code == "UNIMPLEMENTED" => {
                        stats.check_time = start.elapsed();
                        return (KernelOutcome::Declined(e.detail), stats);
                    }
                    Err(mut e) => {
                        prefix_decl_name(&mut e, &quot::name_to_string(arena, *name));
                        stats.check_time = start.elapsed();
                        return (KernelOutcome::Rejected(e), stats);
                    }
                }
            }
            Decl::Quot {
                name,
                level_params,
                ty,
                kind,
            } => {
                if let Err(mut e) =
                    check_common_header(arena, &env, tc.decl_cutoff, *name, level_params, &[*ty])
                {
                    prefix_decl_name(&mut e, &quot::name_to_string(arena, *name));
                    stats.check_time = start.elapsed();
                    return (KernelOutcome::Rejected(e), stats);
                }
                if let Err(mut e) = quot::validate_quot_decl(
                    arena,
                    *name,
                    level_params,
                    *ty,
                    *kind,
                    &mut env.quot_state,
                ) {
                    prefix_decl_name(&mut e, &quot::name_to_string(arena, *name));
                    stats.check_time = start.elapsed();
                    return (KernelOutcome::Rejected(e), stats);
                }
                tc.reset_for_decl(&env, level_params);
                match infer_and_ensure_sort(&env, &mut tc, *ty) {
                    Ok(()) => {
                        env.registered.insert(*name, decl_id);
                        stats.safe_checked += 1;
                    }
                    Err(e) if e.code == "UNIMPLEMENTED" => {
                        stats.check_time = start.elapsed();
                        return (KernelOutcome::Declined(e.detail), stats);
                    }
                    Err(mut e) => {
                        prefix_decl_name(&mut e, &quot::name_to_string(arena, *name));
                        stats.check_time = start.elapsed();
                        return (KernelOutcome::Rejected(e), stats);
                    }
                }
            }
            Decl::Inductive(_) | Decl::Constructor(_) | Decl::Recursor(_) => {
                stats.check_time = start.elapsed();
                return (
                    KernelOutcome::Rejected(KernelError::new(
                        "ORPHAN_IND_DECL",
                        "inductive/constructor/recursor declaration outside inductive block",
                    )),
                    stats,
                );
            }
        }
        decl_idx += 1;
    }

    if block_idx != arena.inductive_blocks.len() {
        stats.check_time = start.elapsed();
        return (
            KernelOutcome::Rejected(KernelError::new(
                "INVALID_IND_BLOCK_SPAN",
                "unconsumed inductive block spans",
            )),
            stats,
        );
    }

    stats.check_time = start.elapsed();
    (KernelOutcome::Accepted, stats)
}

struct TcPool<'a> {
    arena: &'a GlobalArena,
    states: Mutex<Vec<TcState<'a>>>,
}

impl<'a> TcPool<'a> {
    fn new(arena: &'a GlobalArena, capacity: usize) -> Self {
        Self {
            arena,
            states: Mutex::new(Vec::with_capacity(capacity)),
        }
    }

    fn checkout(&self) -> TcLease<'_, 'a> {
        let tc = self
            .states
            .lock()
            .expect("TcPool lock")
            .pop()
            .unwrap_or_else(|| TcState::new(self.arena));
        TcLease {
            pool: self,
            tc: Some(tc),
        }
    }
}

struct TcLease<'p, 'a> {
    pool: &'p TcPool<'a>,
    tc: Option<TcState<'a>>,
}

impl<'a> Deref for TcLease<'_, 'a> {
    type Target = TcState<'a>;
    #[inline]
    fn deref(&self) -> &Self::Target {
        self.tc.as_ref().expect("TcLease active")
    }
}

impl<'a> DerefMut for TcLease<'_, 'a> {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.tc.as_mut().expect("TcLease active")
    }
}

impl Drop for TcLease<'_, '_> {
    fn drop(&mut self) {
        if std::thread::panicking() {
            return;
        }
        if let Some(tc) = self.tc.take() {
            if let Ok(mut guard) = self.pool.states.lock() {
                guard.push(tc);
            }
        }
    }
}

/// Reorder declarations in an `.olean`-loaded `GlobalArena` into a deterministic topological
/// order over atomic declaration units (single decls and inductive blocks) in place.
///
/// Lean 4 stores module constants in `SMap` hash-bucket order, and `.olean.private` reconciliation
/// appends private helper declarations after upgraded public declarations. This pass restores
/// dependency order for `.olean` verification while preserving strict soundness: any cyclic
/// malicious `.olean` cannot be topologically ordered and will still be rejected by prefix checks.
///
/// NEVER call this on `.ndjson` Arena inputs (which require strict sequential declaration order).
pub fn topo_sort_olean_arena(arena: &mut GlobalArena) -> Result<(), KernelError> {
    validate_inductive_block_spans(arena)?;
    if arena.decls.len() <= 1 {
        return Ok(());
    }

    enum UnitSpan {
        Single(u32),
        Block(InductiveBlockSpan),
    }

    let mut units: Vec<UnitSpan> = Vec::with_capacity(arena.decls.len());
    let mut unit_of_name: FxHashMap<NameId, usize> =
        FxHashMap::with_capacity_and_hasher(arena.decls.len(), Default::default());
    let mut quot_units: [Option<usize>; 4] = [None; 4];

    let mut block_idx = 0usize;
    let mut decl_idx = 0usize;
    while decl_idx < arena.decls.len() {
        if let Some(span) = arena.inductive_blocks.get(block_idx).copied() {
            if span.types_start as usize == decl_idx {
                let u_idx = units.len();
                for d in span.types_start..span.recs_end {
                    let name = arena.decls[d as usize].name();
                    unit_of_name.entry(name).or_insert(u_idx);
                }
                units.push(UnitSpan::Block(span));
                decl_idx = span.recs_end as usize;
                block_idx += 1;
                continue;
            }
        }
        let u_idx = units.len();
        let decl = &arena.decls[decl_idx];
        unit_of_name.entry(decl.name()).or_insert(u_idx);
        if let Decl::Quot { kind, .. } = decl {
            let qk = match kind {
                QuotKind::Type => 0,
                QuotKind::Ctor => 1,
                QuotKind::Lift => 2,
                QuotKind::Ind => 3,
            };
            quot_units[qk] = Some(u_idx);
        }
        units.push(UnitSpan::Single(decl_idx as u32));
        decl_idx += 1;
    }

    let num_units = units.len();
    let wk = WellKnownNames::from_arena(arena);

    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); num_units];
    let mut in_deg: Vec<usize> = vec![0; num_units];
    let mut stack: Vec<ExprId> = Vec::new();
    let mut marks: Vec<usize> = vec![usize::MAX; arena.num_exprs()];
    let mut deps: FxHashSet<usize> = FxHashSet::default();

    for (u_idx, unit) in units.iter().enumerate() {
        stack.clear();
        deps.clear();

        let add_opt = |opt: Option<NameId>, deps: &mut FxHashSet<usize>| {
            if let Some(n) = opt {
                if let Some(&dep) = unit_of_name.get(&n) {
                    if dep != u_idx {
                        deps.insert(dep);
                    }
                }
            }
        };

        match *unit {
            UnitSpan::Single(d_idx) => match &arena.decls[d_idx as usize] {
                Decl::Axiom { ty, is_unsafe, .. } => {
                    if !*is_unsafe {
                        stack.push(*ty);
                    }
                }
                decl @ Decl::Definition {
                    ty, val, safety, ..
                } => match safety {
                    DefinitionSafety::Safe => stack.extend([*ty, *val]),
                    DefinitionSafety::Partial if !is_compiler_partial(arena, decl) => {
                        stack.extend([*ty, *val]);
                    }
                    DefinitionSafety::Partial | DefinitionSafety::Unsafe => {}
                },
                Decl::Opaque {
                    ty, val, is_unsafe, ..
                } => {
                    if !*is_unsafe {
                        stack.extend([*ty, *val]);
                    }
                }
                Decl::Theorem { ty, val, .. } => stack.extend([*ty, *val]),
                Decl::Quot { ty, kind, .. } => {
                    stack.push(*ty);
                    add_opt(wk.eq, &mut deps);
                    let rank = match kind {
                        QuotKind::Type => 0,
                        QuotKind::Ctor => 1,
                        QuotKind::Lift => 2,
                        QuotKind::Ind => 3,
                    };
                    for prev in quot_units[..rank].iter().flatten() {
                        if *prev != u_idx {
                            deps.insert(*prev);
                        }
                    }
                }
                Decl::Inductive(_) | Decl::Constructor(_) | Decl::Recursor(_) => {}
            },
            UnitSpan::Block(span) => {
                let mut any_unsafe = false;
                for d in span.types_start..span.recs_end {
                    match &arena.decls[d as usize] {
                        Decl::Inductive(i) if i.is_unsafe => any_unsafe = true,
                        Decl::Constructor(c) if c.is_unsafe => any_unsafe = true,
                        Decl::Recursor(r) if r.is_unsafe => any_unsafe = true,
                        _ => {}
                    }
                }
                if !any_unsafe {
                    for d in span.types_start..span.recs_end {
                        match &arena.decls[d as usize] {
                            Decl::Inductive(i) => stack.push(i.ty),
                            Decl::Constructor(c) => stack.push(c.ty),
                            Decl::Recursor(r) => {
                                stack.push(r.ty);
                                stack.extend(r.rules.iter().map(|rule| rule.rhs));
                            }
                            _ => {}
                        }
                    }
                }
            }
        }

        let mut saw_lit_nat = false;
        let mut saw_lit_str = false;
        let mut saw_nat_cmp = false;

        while let Some(eid) = stack.pop() {
            let Some(mark) = marks.get_mut(eid.0 as usize) else {
                continue;
            };
            if *mark == u_idx {
                continue;
            }
            *mark = u_idx;
            let e = arena.get_expr(eid);
            match e.tag {
                ExprTag::Const => {
                    let cname = NameId(e.a);
                    if let Some(&dep) = unit_of_name.get(&cname) {
                        if dep != u_idx {
                            deps.insert(dep);
                        }
                    }
                    if Some(cname) == wk.nat_beq || Some(cname) == wk.nat_ble {
                        saw_nat_cmp = true;
                    }
                }
                ExprTag::Proj => {
                    if let Some(&dep) = unit_of_name.get(&NameId(e.a)) {
                        if dep != u_idx {
                            deps.insert(dep);
                        }
                    }
                    stack.push(ExprId(e.c));
                }
                ExprTag::MData => stack.push(ExprId(e.a)),
                ExprTag::App | ExprTag::Lam | ExprTag::ForallE => {
                    stack.extend([ExprId(e.a), ExprId(e.b)]);
                }
                ExprTag::LetE => stack.extend([ExprId(e.a), ExprId(e.b), ExprId(e.c)]),
                ExprTag::LitNat => saw_lit_nat = true,
                ExprTag::LitStr => saw_lit_str = true,
                ExprTag::Sort | ExprTag::BVar | ExprTag::FVar => {}
            }
        }

        if saw_lit_nat {
            add_opt(wk.nat, &mut deps);
        }
        if saw_lit_str {
            add_opt(wk.string, &mut deps);
            add_opt(wk.string_of_list, &mut deps);
            add_opt(wk.string_mk, &mut deps);
            add_opt(wk.list, &mut deps);
            add_opt(wk.char_, &mut deps);
            add_opt(wk.char_of_nat, &mut deps);
            add_opt(wk.nat, &mut deps);
        }
        if saw_nat_cmp {
            add_opt(wk.bool_, &mut deps);
        }

        in_deg[u_idx] = deps.len();
        for &dep in &deps {
            succs[dep].push(u_idx);
        }
    }

    let mut ready: BinaryHeap<Reverse<usize>> = BinaryHeap::new();
    for (u_idx, &deg) in in_deg.iter().enumerate() {
        if deg == 0 {
            ready.push(Reverse(u_idx));
        }
    }

    let mut emit_order: Vec<usize> = Vec::with_capacity(num_units);
    let mut emitted = vec![false; num_units];
    while let Some(Reverse(u_idx)) = ready.pop() {
        emitted[u_idx] = true;
        emit_order.push(u_idx);
        for &v in &succs[u_idx] {
            in_deg[v] -= 1;
            if in_deg[v] == 0 {
                ready.push(Reverse(v));
            }
        }
    }
    for (u_idx, &was_emitted) in emitted.iter().enumerate() {
        if !was_emitted {
            emit_order.push(u_idx);
        }
    }

    // Fast-path: already in topological order.
    if emit_order.iter().enumerate().all(|(i, &u)| i == u) {
        return Ok(());
    }

    let old_decls = std::mem::take(&mut arena.decls);
    let old_metas = std::mem::take(&mut arena.decl_meta);
    let mut decl_slots: Vec<Option<Decl>> = old_decls.into_iter().map(Some).collect();
    let mut meta_slots: Vec<Option<crate::arena::intern::DeclMeta>> =
        old_metas.into_iter().map(Some).collect();

    let mut new_decls = Vec::with_capacity(decl_slots.len());
    let mut new_metas = Vec::with_capacity(meta_slots.len());
    let mut new_blocks = Vec::with_capacity(arena.inductive_blocks.len());
    let mut new_by_name: FxHashMap<NameId, DeclId> =
        FxHashMap::with_capacity_and_hasher(decl_slots.len(), Default::default());

    for u_idx in emit_order {
        match units[u_idx] {
            UnitSpan::Single(old_idx) => {
                let new_id = DeclId(new_decls.len() as u32);
                let decl = decl_slots[old_idx as usize]
                    .take()
                    .expect("single decl emitted once");
                let meta = meta_slots[old_idx as usize]
                    .take()
                    .expect("single meta emitted once");
                new_by_name.entry(decl.name()).or_insert(new_id);
                new_decls.push(decl);
                new_metas.push(meta);
            }
            UnitSpan::Block(span) => {
                let types_start = new_decls.len() as u32;
                let types_len = span.types_end - span.types_start;
                let ctors_len = span.ctors_end - span.ctors_start;
                let recs_len = span.recs_end - span.recs_start;
                for old_idx in span.types_start..span.recs_end {
                    let new_id = DeclId(new_decls.len() as u32);
                    let decl = decl_slots[old_idx as usize]
                        .take()
                        .expect("block decl emitted once");
                    let meta = meta_slots[old_idx as usize]
                        .take()
                        .expect("block meta emitted once");
                    new_by_name.entry(decl.name()).or_insert(new_id);
                    new_decls.push(decl);
                    new_metas.push(meta);
                }
                let types_end = types_start + types_len;
                let ctors_end = types_end + ctors_len;
                let recs_end = ctors_end + recs_len;
                new_blocks.push(InductiveBlockSpan {
                    types_start,
                    types_end,
                    ctors_start: types_end,
                    ctors_end,
                    recs_start: ctors_end,
                    recs_end,
                });
            }
        }
    }

    arena.decls = new_decls;
    arena.decl_meta = new_metas;
    arena.decl_by_name = new_by_name;
    arena.inductive_blocks = new_blocks;
    Ok(())
}

fn validate_inductive_block_spans(arena: &GlobalArena) -> Result<(), KernelError> {
    let mut block_idx = 0usize;
    let mut decl_idx = 0usize;

    while decl_idx < arena.decls.len() {
        if let Some(span) = arena.inductive_blocks.get(block_idx).copied() {
            if span.types_start as usize == decl_idx {
                if !(span.types_start <= span.types_end
                    && span.types_end == span.ctors_start
                    && span.ctors_start <= span.ctors_end
                    && span.ctors_end == span.recs_start
                    && span.recs_start <= span.recs_end
                    && (span.recs_end as usize) <= arena.decls.len())
                {
                    return Err(KernelError::new(
                        "INVALID_IND_BLOCK_SPAN",
                        "malformed inductive block slice bounds",
                    ));
                }
                if span.types_start == span.types_end {
                    return Err(KernelError::new(
                        "IND_EMPTY_BLOCK",
                        "inductive block must contain at least one inductive type",
                    ));
                }
                for idx in span.types_start..span.types_end {
                    if !matches!(arena.decls[idx as usize], Decl::Inductive(_)) {
                        return Err(KernelError::new(
                            "INVALID_IND_BLOCK_SPAN",
                            "expected Inductive decl in types slice",
                        ));
                    }
                }
                for idx in span.ctors_start..span.ctors_end {
                    if !matches!(arena.decls[idx as usize], Decl::Constructor(_)) {
                        return Err(KernelError::new(
                            "INVALID_IND_BLOCK_SPAN",
                            "expected Constructor decl in ctors slice",
                        ));
                    }
                }
                for idx in span.recs_start..span.recs_end {
                    if !matches!(arena.decls[idx as usize], Decl::Recursor(_)) {
                        return Err(KernelError::new(
                            "INVALID_IND_BLOCK_SPAN",
                            "expected Recursor decl in recs slice",
                        ));
                    }
                }
                decl_idx = span.recs_end as usize;
                block_idx += 1;
                continue;
            } else if (span.types_start as usize) < decl_idx {
                return Err(KernelError::new(
                    "INVALID_IND_BLOCK_SPAN",
                    "inductive block span out of order",
                ));
            }
        }
        if matches!(
            arena.decls[decl_idx],
            Decl::Inductive(_) | Decl::Constructor(_) | Decl::Recursor(_)
        ) {
            return Err(KernelError::new(
                "ORPHAN_IND_DECL",
                "inductive/constructor/recursor declaration outside inductive block",
            ));
        }
        decl_idx += 1;
    }

    if block_idx != arena.inductive_blocks.len() {
        return Err(KernelError::new(
            "INVALID_IND_BLOCK_SPAN",
            "unconsumed inductive block spans",
        ));
    }

    Ok(())
}

fn check_arena_dag_parallel(
    arena: &GlobalArena,
    config: CheckConfig,
    num_threads: usize,
) -> (KernelOutcome, CheckStats) {
    let dag_start = Instant::now();
    let mut stats = CheckStats {
        total_decls: arena.decls.len(),
        ..CheckStats::default()
    };

    if let Err(e) = validate_inductive_block_spans(arena) {
        stats.dag_time = dag_start.elapsed();
        return (KernelOutcome::Rejected(e), stats);
    }

    let dag = DeclDag::from_arena_checked(arena);
    stats.dag_nodes = dag.stats().nodes;
    stats.dag_edges = dag.stats().edges;

    if let Some(first_dup) = dag.duplicates().first() {
        stats.dag_time = dag_start.elapsed();
        if config.policy == CheckPolicy::StrictArena {
            let well_known = WellKnownNames::from_arena(arena);
            for i in 0..(first_dup.repeated.0 as usize) {
                if let Decl::Axiom { name, .. } = &arena.decls[i] {
                    if well_known.is_decline_axiom(*name) {
                        return (
                            KernelOutcome::Declined(format!(
                                "unsupported compiler axiom: {}",
                                quot::name_to_string(arena, *name)
                            )),
                            stats,
                        );
                    }
                }
            }
        }
        let dup_name = quot::name_to_string(arena, first_dup.name);
        let mut e = KernelError::new("DUP_DECL", format!("duplicate declaration: {dup_name}"));
        prefix_decl_name(&mut e, &dup_name);
        return (KernelOutcome::Rejected(e), stats);
    }

    let schedule = WeightedSchedule::from_arena(arena, &dag);
    stats.ideal_weighted_speedup = schedule.stats().ideal_weighted_speedup;

    let mut parallel_env = ParallelEnv::new(arena);
    let session_cache = MonotonicSessionCache::new(arena, config.cache_shard_limit);
    let env = KernelEnv::new_parallel(arena, &parallel_env, Some(&session_cache), config.policy);
    stats.dag_time = dag_start.elapsed();

    let check_start = Instant::now();
    let tc_pool = TcPool::new(arena, num_threads);
    let safe_checked = AtomicUsize::new(0);
    let inductive_blocks = AtomicUsize::new(0);
    let unsafe_skipped = AtomicUsize::new(0);
    let trust_axioms = AtomicUsize::new(0);

    let exec_res = ParallelDagExecutor::new(num_threads).execute_weighted(&schedule, |_, node| {
        let mut tc = tc_pool.checkout();
        let cutoff = node.declarations.start;
        let decl_id = DeclId(cutoff);
        tc.set_decl_context(cutoff, decl_id);

        if let Ok(span_idx) = arena
            .inductive_blocks
            .binary_search_by_key(&cutoff, |s| s.types_start)
        {
            let span = arena.inductive_blocks[span_idx];
            return check_inductive_span_parallel(
                &env,
                &parallel_env,
                &mut tc,
                span,
                config.policy,
                &safe_checked,
                &inductive_blocks,
                &unsafe_skipped,
            );
        }

        if config.policy == CheckPolicy::OleanLibrary
            && is_compiler_partial(arena, arena.get_decl(decl_id))
        {
            return Ok(());
        }
        check_single_decl_parallel(
            &env,
            &parallel_env,
            &mut tc,
            decl_id,
            cutoff,
            config.policy,
            &safe_checked,
            &unsafe_skipped,
            &trust_axioms,
        )
    })
    .and_then(|()| {
        if config.policy == CheckPolicy::OleanLibrary {
            safe_checked.fetch_add(
                check_compiler_partials(arena, &mut parallel_env)?,
                Ordering::Relaxed,
            );
        }
        Ok(())
    });

    stats.check_time = check_start.elapsed();
    stats.safe_checked = safe_checked.load(Ordering::Relaxed);
    stats.inductive_blocks = inductive_blocks.load(Ordering::Relaxed);
    stats.unsafe_skipped = unsafe_skipped.load(Ordering::Relaxed);
    stats.trust_axioms = trust_axioms.load(Ordering::Relaxed);
    stats.cache_stats = session_cache.stats();

    let outcome = match exec_res {
        Ok(()) => KernelOutcome::Accepted,
        Err(outcome) => outcome,
    };
    (outcome, stats)
}

fn check_compiler_partials(
    arena: &GlobalArena,
    parallel_env: &mut ParallelEnv,
) -> Result<usize, KernelOutcome> {
    let partials: Vec<_> = arena
        .decls
        .iter()
        .enumerate()
        .filter(|(_, decl)| is_compiler_partial(arena, decl))
        .collect();
    if partials.is_empty() {
        return Ok(0);
    }

    let map_error = |name, mut err: KernelError| {
        if err.code == "UNIMPLEMENTED" {
            return KernelOutcome::Declined(err.detail);
        }
        prefix_decl_name(&mut err, &quot::name_to_string(arena, name));
        KernelOutcome::Rejected(err)
    };
    let mut tc = TcState::new(arena);
    let env = KernelEnv::new_parallel(arena, parallel_env, None, CheckPolicy::OleanLibrary);
    for &(_, decl) in &partials {
        let Decl::Definition {
            name, level_params, ty, val, ..
        } = decl else {
            unreachable!();
        };
        check_common_header(arena, &env, u32::MAX, *name, level_params, &[*ty, *val])
            .map_err(|err| map_error(*name, err))?;
        tc.reset_for_decl(&env, level_params);
        infer_and_ensure_sort(&env, &mut tc, *ty).map_err(|err| map_error(*name, err))?;
    }

    // Recursive implementation signatures are available only after logical checking is complete.
    // Use a separate type checker without the cache shared by logical declarations.
    drop(tc);
    parallel_env.first_decl_by_name.extend(
        partials
            .iter()
            .map(|&(idx, decl)| (decl.name(), DeclId(idx as u32))),
    );
    let env = KernelEnv::new_parallel(arena, parallel_env, None, CheckPolicy::OleanLibrary);
    let mut tc = TcState::new(arena);
    for &(_, decl) in &partials {
        let Decl::Definition {
            name, level_params, ty, val, ..
        } = decl else {
            unreachable!();
        };
        tc.reset_for_decl(&env, level_params);
        check_typed_value(&env, &mut tc, *name, *ty, *val, false)
            .map_err(|err| map_error(*name, err))?;
    }
    Ok(partials.len())
}

#[allow(clippy::too_many_arguments)]
fn check_single_decl_parallel<'a>(
    env: &KernelEnv<'a>,
    parallel_env: &ParallelEnv,
    tc: &mut TcState<'a>,
    decl_id: DeclId,
    cutoff: u32,
    policy: CheckPolicy,
    safe_checked: &AtomicUsize,
    unsafe_skipped: &AtomicUsize,
    trust_axioms: &AtomicUsize,
) -> Result<(), KernelOutcome> {
    let arena = env.arena;
    let map_err = |res: Result<(), KernelError>, name: NameId| -> Result<(), KernelOutcome> {
        match res {
            Ok(()) => Ok(()),
            Err(e) if e.code == "UNIMPLEMENTED" => Err(KernelOutcome::Declined(e.detail)),
            Err(mut e) => {
                prefix_decl_name(&mut e, &quot::name_to_string(arena, name));
                Err(KernelOutcome::Rejected(e))
            }
        }
    };

    match &arena.decls[decl_id.0 as usize] {
        Decl::Axiom {
            name,
            level_params,
            ty,
            is_unsafe,
        } => {
            if policy == CheckPolicy::StrictArena {
                if env.well_known.is_decline_axiom(*name) {
                    return Err(KernelOutcome::Declined(format!(
                        "unsupported compiler axiom: {}",
                        quot::name_to_string(arena, *name)
                    )));
                }
                if *is_unsafe {
                    return Err(KernelOutcome::Rejected(KernelError::new(
                        "UNSAFE_AXIOM",
                        format!("unsafe axiom: {}", quot::name_to_string(arena, *name)),
                    )));
                }
            } else if *is_unsafe {
                unsafe_skipped.fetch_add(1, Ordering::Relaxed);
                return Ok(());
            }

            map_err(
                check_common_header(arena, env, cutoff, *name, level_params, &[*ty]),
                *name,
            )?;
            tc.reset_for_decl(env, level_params);
            map_err(infer_and_ensure_sort(env, tc, *ty), *name)?;
            if policy == CheckPolicy::OleanLibrary && env.well_known.is_decline_axiom(*name) {
                trust_axioms.fetch_add(1, Ordering::Relaxed);
            }
            safe_checked.fetch_add(1, Ordering::Relaxed);
            Ok(())
        }
        Decl::Definition {
            name,
            level_params,
            ty,
            val,
            hints: _,
            safety,
            all: _,
        } => match (policy, *safety) {
            (CheckPolicy::StrictArena, DefinitionSafety::Unsafe | DefinitionSafety::Partial) => {
                Err(KernelOutcome::Rejected(KernelError::new(
                    "UNSAFE_DEF",
                    format!(
                        "non-safe definition {} ({safety:?})",
                        quot::name_to_string(arena, *name)
                    ),
                )))
            }
            (CheckPolicy::OleanLibrary, DefinitionSafety::Unsafe) => {
                unsafe_skipped.fetch_add(1, Ordering::Relaxed);
                Ok(())
            }
            (CheckPolicy::OleanLibrary, DefinitionSafety::Partial) | (_, DefinitionSafety::Safe) => {
                map_err(
                    check_common_header(arena, env, cutoff, *name, level_params, &[*ty, *val]),
                    *name,
                )?;
                tc.reset_for_decl(env, level_params);
                map_err(check_typed_value(env, tc, *name, *ty, *val, false), *name)?;
                safe_checked.fetch_add(1, Ordering::Relaxed);
                Ok(())
            }
        },
        Decl::Opaque {
            name,
            level_params,
            ty,
            val,
            is_unsafe,
            all: _,
        } => {
            if *is_unsafe {
                if policy == CheckPolicy::StrictArena {
                    return Err(KernelOutcome::Rejected(KernelError::new(
                        "UNSAFE_OPAQUE",
                        format!("unsafe opaque: {}", quot::name_to_string(arena, *name)),
                    )));
                }
                unsafe_skipped.fetch_add(1, Ordering::Relaxed);
                return Ok(());
            }
            map_err(
                check_common_header(arena, env, cutoff, *name, level_params, &[*ty, *val]),
                *name,
            )?;
            tc.reset_for_decl(env, level_params);
            map_err(check_typed_value(env, tc, *name, *ty, *val, false), *name)?;
            safe_checked.fetch_add(1, Ordering::Relaxed);
            Ok(())
        }
        Decl::Theorem {
            name,
            level_params,
            ty,
            val,
            all: _,
        } => {
            map_err(
                check_common_header(arena, env, cutoff, *name, level_params, &[*ty, *val]),
                *name,
            )?;
            tc.reset_for_decl(env, level_params);
            map_err(check_typed_value(env, tc, *name, *ty, *val, true), *name)?;
            safe_checked.fetch_add(1, Ordering::Relaxed);
            Ok(())
        }
        Decl::Quot {
            name,
            level_params,
            ty,
            kind,
        } => {
            map_err(
                check_common_header(arena, env, cutoff, *name, level_params, &[*ty]),
                *name,
            )?;
            let mut qs = env.quot_state_at(cutoff);
            map_err(
                quot::validate_quot_decl(arena, *name, level_params, *ty, *kind, &mut qs),
                *name,
            )?;
            tc.reset_for_decl(env, level_params);
            map_err(infer_and_ensure_sort(env, tc, *ty), *name)?;
            if !parallel_env.publish_quot(*kind, *name, decl_id) {
                let mut e = KernelError::new(
                    "QUOT_DUPLICATE",
                    format!(
                        "duplicate Quotient declaration for {}",
                        quot::expected_quot_name(*kind)
                    ),
                );
                prefix_decl_name(&mut e, &quot::name_to_string(arena, *name));
                return Err(KernelOutcome::Rejected(e));
            }
            safe_checked.fetch_add(1, Ordering::Relaxed);
            Ok(())
        }
        Decl::Inductive(_) | Decl::Constructor(_) | Decl::Recursor(_) => {
            Err(KernelOutcome::Rejected(KernelError::new(
                "ORPHAN_IND_DECL",
                "inductive/constructor/recursor declaration outside inductive block",
            )))
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_inductive_span_parallel<'a>(
    env: &KernelEnv<'a>,
    parallel_env: &ParallelEnv,
    tc: &mut TcState<'a>,
    span: InductiveBlockSpan,
    policy: CheckPolicy,
    safe_checked: &AtomicUsize,
    inductive_blocks: &AtomicUsize,
    unsafe_skipped: &AtomicUsize,
) -> Result<(), KernelOutcome> {
    let arena = env.arena;
    let block_len = (span.recs_end - span.types_start) as usize;

    // Fast safety scan before cloning block declarations.
    let mut any_unsafe = false;
    for idx in span.types_start..span.recs_end {
        match &arena.decls[idx as usize] {
            Decl::Inductive(info) if info.is_unsafe => {
                if policy == CheckPolicy::StrictArena {
                    let ind_name = quot::name_to_string(arena, info.name);
                    let mut e =
                        KernelError::new("UNSAFE_IND", format!("unsafe inductive: {ind_name}"));
                    prefix_decl_name(&mut e, &ind_name);
                    return Err(KernelOutcome::Rejected(e));
                }
                any_unsafe = true;
            }
            Decl::Constructor(info) if info.is_unsafe => {
                if policy == CheckPolicy::StrictArena {
                    let ctor_name = quot::name_to_string(arena, info.name);
                    let mut e =
                        KernelError::new("UNSAFE_CTOR", format!("unsafe constructor: {ctor_name}"));
                    prefix_decl_name(&mut e, &ctor_name);
                    return Err(KernelOutcome::Rejected(e));
                }
                any_unsafe = true;
            }
            Decl::Recursor(info) if info.is_unsafe => {
                if policy == CheckPolicy::StrictArena {
                    let rec_name = quot::name_to_string(arena, info.name);
                    let mut e =
                        KernelError::new("UNSAFE_REC", format!("unsafe recursor: {rec_name}"));
                    prefix_decl_name(&mut e, &rec_name);
                    return Err(KernelOutcome::Rejected(e));
                }
                any_unsafe = true;
            }
            _ => {}
        }
    }
    if any_unsafe {
        unsafe_skipped.fetch_add(block_len, Ordering::Relaxed);
        return Ok(());
    }

    let mut types: Vec<InductiveInfo> =
        Vec::with_capacity((span.types_end - span.types_start) as usize);
    for idx in span.types_start..span.types_end {
        match &arena.decls[idx as usize] {
            Decl::Inductive(info) => types.push(info.clone()),
            _ => {
                return Err(KernelOutcome::Rejected(KernelError::new(
                    "INVALID_IND_BLOCK_SPAN",
                    "expected Inductive decl in types slice",
                )));
            }
        }
    }

    let mut ctors: Vec<ConstructorInfo> =
        Vec::with_capacity((span.ctors_end - span.ctors_start) as usize);
    for idx in span.ctors_start..span.ctors_end {
        match &arena.decls[idx as usize] {
            Decl::Constructor(info) => ctors.push(info.clone()),
            _ => {
                return Err(KernelOutcome::Rejected(KernelError::new(
                    "INVALID_IND_BLOCK_SPAN",
                    "expected Constructor decl in ctors slice",
                )));
            }
        }
    }

    let mut recs: Vec<RecursorInfo> =
        Vec::with_capacity((span.recs_end - span.recs_start) as usize);
    for idx in span.recs_start..span.recs_end {
        match &arena.decls[idx as usize] {
            Decl::Recursor(info) => recs.push(info.clone()),
            _ => {
                return Err(KernelOutcome::Rejected(KernelError::new(
                    "INVALID_IND_BLOCK_SPAN",
                    "expected Recursor decl in recs slice",
                )));
            }
        }
    }

    let block_ref = InductiveBlockRef {
        types: &types,
        ctors: &ctors,
        recs: &recs,
    };

    let ind_name = || quot::name_to_string(arena, types[0].name);
    let mut summary = match inductive::check_inductive_block(env, tc, &block_ref) {
        Ok(s) => s,
        Err(e) if e.code == "UNIMPLEMENTED" => return Err(KernelOutcome::Declined(e.detail)),
        Err(mut e) => {
            prefix_decl_name(&mut e, &ind_name());
            return Err(KernelOutcome::Rejected(e));
        }
    };

    // Special prerequisite for `Eq` (`quot::validate_eq_prereq`).
    if types.len() == 1 && quot::name_matches_str_path(arena, types[0].name, &["Eq"]) {
        if let Err(mut e) = quot::validate_eq_prereq(arena, &types[0]) {
            prefix_decl_name(&mut e, &ind_name());
            return Err(KernelOutcome::Rejected(e));
        }
        if !parallel_env.publish_eq(types[0].name, DeclId(span.types_start)) {
            let mut e = KernelError::new("DUP_DECL", "duplicate Eq inductive");
            prefix_decl_name(&mut e, &ind_name());
            return Err(KernelOutcome::Rejected(e));
        }
    }

    // Persist `result_level` BEFORE publishing metadata so successors see valid persistent LevelIds.
    let persisted = parallel_env.persist_level(&tc.pool.levels, summary.raw_result_level);
    for meta in &mut summary.ind_metas {
        meta.result_level = persisted;
    }

    for (idx, (meta, ext_view)) in summary
        .ind_metas
        .into_iter()
        .zip(summary.external_views)
        .enumerate()
    {
        let decl_id = DeclId(span.types_start + idx as u32);
        parallel_env.publish_inductive(decl_id, meta, ext_view);
    }

    inductive_blocks.fetch_add(1, Ordering::Relaxed);
    safe_checked.fetch_add(block_len, Ordering::Relaxed);
    Ok(())
}

#[inline]
fn prefix_decl_name(err: &mut KernelError, name: &str) {
    let tag = format!("[decl={name}] ");
    if !err.detail.starts_with(&tag) {
        err.detail = format!("{tag}{}", err.detail);
    }
}

fn check_common_header(
    arena: &GlobalArena,
    env: &KernelEnv<'_>,
    tc_cutoff: u32,
    name: NameId,
    level_params: &[NameId],
    exprs: &[ExprId],
) -> Result<(), KernelError> {
    if env.is_registered(tc_cutoff, name) {
        return Err(KernelError::new(
            "DUP_DECL",
            format!("duplicate declaration: {}", quot::name_to_string(arena, name)),
        ));
    }
    let mut seen_lps = FxHashSet::default();
    for &lp in level_params {
        if !seen_lps.insert(lp) {
            return Err(KernelError::new(
                "DUP_LEVEL_PARAM",
                format!(
                    "duplicate level parameter {} in {}",
                    quot::name_to_string(arena, lp),
                    quot::name_to_string(arena, name)
                ),
            ));
        }
    }
    for &e in exprs {
        let Some(hot) = arena.expr_hot.get(e.0 as usize) else {
            return Err(KernelError::new(
                "INVALID_EXPR",
                format!(
                    "ExprId({}) out of bounds in {}",
                    e.0,
                    quot::name_to_string(arena, name)
                ),
            ));
        };
        if hot.loose_bvar_range != 0 {
            return Err(KernelError::new(
                "LOOSE_BVAR",
                format!(
                    "expression in {} contains loose BVar (range={})",
                    quot::name_to_string(arena, name),
                    hot.loose_bvar_range
                ),
            ));
        }
        inductive::check_expr_level_params_closed(arena, e, level_params)?;
    }
    Ok(())
}

fn infer_and_ensure_sort<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    ty: ExprId,
) -> Result<(), KernelError> {
    let sort_ty = infer::infer_type(env, tc, ty)?;
    let _ = infer::ensure_sort(env, tc, sort_ty)?;
    Ok(())
}

fn describe_whnf_head<'a>(env: &KernelEnv<'a>, tc: &mut TcState<'a>, e: ExprId) -> String {
    let w = whnf::whnf(env, tc, e).unwrap_or(e);
    let w = tc.pool.strip_mdata(w);
    let mut cur = w;
    let mut nargs = 0usize;
    while let Some(hot) = tc.pool.get_expr(cur) {
        if hot.tag == ExprTag::App {
            nargs += 1;
            cur = tc.pool.strip_mdata(ExprId(hot.a));
        } else {
            return match hot.tag {
                ExprTag::Const => format!(
                    "Const({}, args={nargs})",
                    quot::name_to_string(env.arena, NameId(hot.a))
                ),
                ExprTag::Sort => format!("Sort({:?}, args={nargs})", tc.pool.get_level(crate::types::LevelId(hot.a))),
                ExprTag::BVar => format!("BVar(#{}, args={nargs})", hot.a),
                ExprTag::FVar => format!("FVar({}, args={nargs})", hot.a),
                ExprTag::Proj => format!(
                    "Proj({}, #{}, args={nargs})",
                    quot::name_to_string(env.arena, NameId(hot.a)),
                    hot.b
                ),
                other => format!("{other:?}(args={nargs})"),
            };
        }
    }
    format!("OOB({})", cur.0)
}

fn check_typed_value<'a>(
    env: &KernelEnv<'a>,
    tc: &mut TcState<'a>,
    name: NameId,
    ty: ExprId,
    val: ExprId,
    require_prop: bool,
) -> Result<(), KernelError> {
    if require_prop {
        if !infer::is_prop(env, tc, ty)? {
            return Err(KernelError::new(
                "NON_PROP_THEOREM",
                format!(
                    "theorem {} type is not a Prop (Sort 0)",
                    quot::name_to_string(env.arena, name)
                ),
            ));
        }
    } else {
        infer_and_ensure_sort(env, tc, ty)?;
    }
    let val_ty = infer::infer_type(env, tc, val)?;
    if !defeq::is_def_eq(env, tc, val_ty, ty)? {
        let lhs_head = describe_whnf_head(env, tc, val_ty);
        let rhs_head = describe_whnf_head(env, tc, ty);
        return Err(KernelError::new(
            "TYPE_MISMATCH",
            format!(
                "declaration {} value type ({lhs_head}) is not definitionally equal to declared type ({rhs_head})",
                quot::name_to_string(env.arena, name)
            ),
        ));
    }
    Ok(())
}

fn check_inductive_span<'a>(
    env: &mut KernelEnv<'a>,
    tc: &mut TcState<'a>,
    span: crate::arena::intern::InductiveBlockSpan,
) -> Result<(), KernelError> {
    let arena = env.arena;
    if !(span.types_start <= span.types_end
        && span.types_end == span.ctors_start
        && span.ctors_start <= span.ctors_end
        && span.ctors_end == span.recs_start
        && span.recs_start <= span.recs_end
        && (span.recs_end as usize) <= arena.decls.len())
    {
        return Err(KernelError::new(
            "INVALID_IND_BLOCK_SPAN",
            "malformed inductive block slice bounds",
        ));
    }

    let mut types: Vec<InductiveInfo> =
        Vec::with_capacity((span.types_end - span.types_start) as usize);
    for idx in span.types_start..span.types_end {
        match &arena.decls[idx as usize] {
            Decl::Inductive(info) => {
                if info.is_unsafe {
                    return Err(KernelError::new(
                        "UNSAFE_IND",
                        format!("unsafe inductive: {}", quot::name_to_string(arena, info.name)),
                    ));
                }
                types.push(info.clone());
            }
            _ => {
                return Err(KernelError::new(
                    "INVALID_IND_BLOCK_SPAN",
                    "expected Inductive decl in types slice",
                ));
            }
        }
    }

    let mut ctors: Vec<ConstructorInfo> =
        Vec::with_capacity((span.ctors_end - span.ctors_start) as usize);
    for idx in span.ctors_start..span.ctors_end {
        match &arena.decls[idx as usize] {
            Decl::Constructor(info) => {
                if info.is_unsafe {
                    return Err(KernelError::new(
                        "UNSAFE_CTOR",
                        format!(
                            "unsafe constructor: {}",
                            quot::name_to_string(arena, info.name)
                        ),
                    ));
                }
                ctors.push(info.clone());
            }
            _ => {
                return Err(KernelError::new(
                    "INVALID_IND_BLOCK_SPAN",
                    "expected Constructor decl in ctors slice",
                ));
            }
        }
    }

    let mut recs: Vec<RecursorInfo> =
        Vec::with_capacity((span.recs_end - span.recs_start) as usize);
    for idx in span.recs_start..span.recs_end {
        match &arena.decls[idx as usize] {
            Decl::Recursor(info) => {
                if info.is_unsafe {
                    return Err(KernelError::new(
                        "UNSAFE_REC",
                        format!(
                            "unsafe recursor: {}",
                            quot::name_to_string(arena, info.name)
                        ),
                    ));
                }
                recs.push(info.clone());
            }
            _ => {
                return Err(KernelError::new(
                    "INVALID_IND_BLOCK_SPAN",
                    "expected Recursor decl in recs slice",
                ));
            }
        }
    }

    let block_ref = InductiveBlockRef {
        types: &types,
        ctors: &ctors,
        recs: &recs,
    };

    let mut summary = inductive::check_inductive_block(env, tc, &block_ref)?;
    let persisted = env.persist_level(&tc.pool.levels, summary.raw_result_level);
    for meta in &mut summary.ind_metas {
        meta.result_level = persisted;
    }

    // Special prerequisite for `Eq` (`quot::validate_eq_prereq`).
    if types.len() == 1 && quot::name_matches_str_path(arena, types[0].name, &["Eq"]) {
        if env.quot_state.eq_name.is_some() {
            return Err(KernelError::new("DUP_DECL", "duplicate Eq inductive"));
        }
        quot::validate_eq_prereq(arena, &types[0])?;
        env.quot_state.eq_name = Some(types[0].name);
    }

    // Register ONLY after all checks pass!
    for (idx, ind) in types.iter().enumerate() {
        let decl_id = DeclId(span.types_start + idx as u32);
        env.registered.insert(ind.name, decl_id);
        env.ind_metas
            .insert(ind.name, summary.ind_metas[idx].clone());
        env.external_views
            .insert(ind.name, summary.external_views[idx].clone());
    }
    for (idx, ctor) in ctors.into_iter().enumerate() {
        let decl_id = DeclId(span.ctors_start + idx as u32);
        env.registered.insert(ctor.name, decl_id);
        env.ctors.insert(ctor.name, ctor);
    }
    for (idx, rec) in recs.into_iter().enumerate() {
        let decl_id = DeclId(span.recs_start + idx as u32);
        env.registered.insert(rec.name, decl_id);
        env.recs.insert(rec.name, rec);
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{LevelId, LevelNode, ReducibilityHints};

    #[test]
    fn unsafe_and_partial_defs_return_rejected_exit_1() {
        // Mirrors `bad/tutorial/140_falseFromUnsafe.ndjson` and `141_falseFromPartial.ndjson`
        for safety in [DefinitionSafety::Unsafe, DefinitionSafety::Partial] {
            let mut arena = GlobalArena::new();
            let bad_n = arena.intern_name_str(NameId::ANONYMOUS, "badDef");
            let prop = arena.intern_sort(LevelId::ZERO);
            arena.push_decl(Decl::Definition {
                name: bad_n,
                level_params: Box::new([]),
                ty: prop,
                val: prop,
                hints: ReducibilityHints::Opaque,
                safety,
                all: Box::new([bad_n]),
            });
            let outcome = check_arena(&arena);
            assert!(
                matches!(outcome, KernelOutcome::Rejected(_)),
                "DefinitionSafety::{safety:?} must be Rejected (exit 1), got {outcome:?}"
            );
        }
    }

    #[test]
    fn olean_library_typechecks_partial_definition_values() {
        let mut arena = GlobalArena::new();
        let false_n = arena.intern_name_str(NameId::ANONYMOUS, "False");
        let false_ty = arena.intern_const(false_n, &[]);
        let prop = arena.intern_sort(LevelId::ZERO);
        let one = arena.intern_level(LevelNode::Succ(LevelId::ZERO));
        let type0 = arena.intern_sort(one);
        arena.push_decl(Decl::Axiom {
            name: false_n,
            level_params: Box::new([]),
            ty: prop,
            is_unsafe: false,
        });
        let name = arena.intern_name_str(NameId::ANONYMOUS, "partialDef");
        let id = arena.push_decl(Decl::Definition {
            name,
            level_params: Box::new([]),
            ty: type0,
            val: prop,
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Partial,
            all: Box::new([name]),
        });
        let partial_const = arena.intern_const(name, &[]);
        let config = CheckConfig {
            num_threads: 1,
            policy: CheckPolicy::OleanLibrary,
            ..CheckConfig::default()
        };
        assert!(matches!(
            check_arena_with_config(&arena, config).0,
            KernelOutcome::Accepted
        ));
        let parallel_env = ParallelEnv::new(&arena);
        let env = KernelEnv::new_parallel(&arena, &parallel_env, None, config.policy);
        let mut tc = TcState::new(&arena);
        assert_eq!(whnf::whnf(&env, &mut tc, partial_const).unwrap(), partial_const);
        assert!(!defeq::is_def_eq(&env, &mut tc, partial_const, prop).unwrap());

        let Decl::Definition { ty, .. } = &mut arena.decls[id.0 as usize] else {
            unreachable!();
        };
        *ty = false_ty;
        let outcome = check_arena_with_config(&arena, config).0;
        assert!(
            matches!(outcome, KernelOutcome::Rejected(ref err) if err.code == "TYPE_MISMATCH"),
            "{outcome:?}"
        );
    }

    #[test]
    fn olean_library_checks_compiler_recursion_outside_the_logical_environment() {
        let mut arena = GlobalArena::new();
        let false_n = arena.intern_name_str(NameId::ANONYMOUS, "False");
        let false_ty = arena.intern_const(false_n, &[]);
        let prop = arena.intern_sort(LevelId::ZERO);
        arena.push_decl(Decl::Axiom {
            name: false_n,
            level_params: Box::new([]),
            ty: prop,
            is_unsafe: false,
        });
        let loop_n = arena.intern_name_str(NameId::ANONYMOUS, "loop");
        let name = arena.intern_name_str(loop_n, "_unsafe_rec");
        let loop_const = arena.intern_const(name, &[]);
        let partial = |val| Decl::Definition {
            name,
            level_params: Box::new([]),
            ty: false_ty,
            val,
            hints: ReducibilityHints::Opaque,
            safety: DefinitionSafety::Partial,
            all: Box::new([name]),
        };
        let id = arena.push_decl(partial(prop));
        let config = CheckConfig {
            num_threads: 2,
            policy: CheckPolicy::OleanLibrary,
            ..CheckConfig::default()
        };
        assert!(matches!(
            check_arena_with_config(&arena, config).0,
            KernelOutcome::Rejected(err) if err.code == "TYPE_MISMATCH"
        ));
        arena.decls[id.0 as usize] = partial(loop_const);
        assert!(matches!(
            check_arena_with_config(&arena, config).0,
            KernelOutcome::Accepted
        ));

        let name = arena.intern_name_str(NameId::ANONYMOUS, "useLoop");
        arena.push_decl(Decl::Theorem {
            name,
            level_params: Box::new([]),
            ty: false_ty,
            val: loop_const,
            all: Box::new([name]),
        });
        assert!(matches!(
            check_arena_with_config(&arena, config).0,
            KernelOutcome::Rejected(err) if err.code == "UNKNOWN_CONST"
        ));
    }

    #[test]
    fn unsafe_axiom_and_unsafe_inductive_return_rejected_exit_1() {
        let mut arena = GlobalArena::new();
        let ax_n = arena.intern_name_str(NameId::ANONYMOUS, "badAx");
        let prop = arena.intern_sort(LevelId::ZERO);
        arena.push_decl(Decl::Axiom {
            name: ax_n,
            level_params: Box::new([]),
            ty: prop,
            is_unsafe: true,
        });
        assert!(matches!(check_arena(&arena), KernelOutcome::Rejected(_)));

        let mut arena2 = GlobalArena::new();
        let ind_n = arena2.intern_name_str(NameId::ANONYMOUS, "BadInd");
        let prop2 = arena2.intern_sort(LevelId::ZERO);
        arena2.push_inductive_block(
            vec![InductiveInfo {
                name: ind_n,
                level_params: Box::new([]),
                ty: prop2,
                num_params: 0,
                num_indices: 0,
                all: Box::new([ind_n]),
                ctors: Box::new([]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: true,
                is_reflexive: false,
            }],
            vec![],
            vec![],
        );
        assert!(matches!(check_arena(&arena2), KernelOutcome::Rejected(_)));
    }

    #[test]
    fn decline_axioms_return_declined_exit_2() {
        for ax_path in [
            &["Lean", "trustCompiler"][..],
            &["Lean", "ofReduceBool"][..],
            &["Lean", "ofReduceNat"][..],
        ] {
            let mut arena = GlobalArena::new();
            let mut cur = NameId::ANONYMOUS;
            for &seg in ax_path {
                cur = arena.intern_name_str(cur, seg);
            }
            let prop = arena.intern_sort(LevelId::ZERO);
            arena.push_decl(Decl::Axiom {
                name: cur,
                level_params: Box::new([]),
                ty: prop,
                is_unsafe: false,
            });
            let outcome = check_arena(&arena);
            assert!(
                matches!(outcome, KernelOutcome::Declined(_)),
                "compiler axiom {ax_path:?} must be Declined (exit 2), got {outcome:?}"
            );
        }
    }

    #[test]
    fn common_header_rejects_dup_level_params_loose_bvar_and_undeclared_level() {
        // 1. Duplicate level param (`019_tut06_bad01`)
        let mut arena = GlobalArena::new();
        let u = arena.intern_name_str(NameId::ANONYMOUS, "u");
        let f = arena.intern_name_str(NameId::ANONYMOUS, "f");
        let prop = arena.intern_sort(LevelId::ZERO);
        arena.push_decl(Decl::Definition {
            name: f,
            level_params: Box::new([u, u]),
            ty: prop,
            val: prop,
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            all: Box::new([f]),
        });
        assert!(matches!(check_arena(&arena), KernelOutcome::Rejected(_)));

        // 2. Loose BVar in value (`bugs/loose-bvar-value`)
        let mut arena2 = GlobalArena::new();
        let f2 = arena2.intern_name_str(NameId::ANONYMOUS, "f2");
        let prop2 = arena2.intern_sort(LevelId::ZERO);
        let b0 = arena2.intern_bvar(0);
        arena2.push_decl(Decl::Definition {
            name: f2,
            level_params: Box::new([]),
            ty: prop2,
            val: b0,
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            all: Box::new([f2]),
        });
        assert!(matches!(check_arena(&arena2), KernelOutcome::Rejected(_)));

        // 3. Undeclared universe param
        let mut arena3 = GlobalArena::new();
        let u3 = arena3.intern_name_str(NameId::ANONYMOUS, "u");
        let lu3 = arena3.intern_level(LevelNode::Param(u3));
        let sort_u3 = arena3.intern_sort(lu3);
        let f3 = arena3.intern_name_str(NameId::ANONYMOUS, "f3");
        arena3.push_decl(Decl::Axiom {
            name: f3,
            level_params: Box::new([]),
            ty: sort_u3,
            is_unsafe: false,
        });
        assert!(matches!(check_arena(&arena3), KernelOutcome::Rejected(_)));
    }

    #[test]
    fn ndjson_empty_and_parse_errors_rejected() {
        assert!(matches!(
            check_ndjson_bytes(b""),
            KernelOutcome::Rejected(_)
        ));
        assert!(matches!(
            check_ndjson_bytes(b"{not valid json}\n"),
            KernelOutcome::Rejected(_)
        ));
    }

    #[test]
    fn poisoned_out_param_and_opt_param_cannot_forge_recursor_or_prove_false() {
        use crate::types::{BinderInfo, InductiveInfo, RecursorInfo, RecursorRule};

        // 1. Poisoned `outParam.{u} (α : Sort u) : Sort u := ∀ (p : Prop), p → p`
        //    Then `inductive Evil : Prop | mk : outParam.{0} False → Evil`
        //    claiming `Evil.rec : (motive : Evil → Prop) → (∀ (a : False), motive (Evil.mk a)) → ∀ (t : Evil), motive t`.
        let mut arena = GlobalArena::new();
        let u = arena.intern_name_str(NameId::ANONYMOUS, "u");
        let lu = arena.intern_level(LevelNode::Param(u));
        let sort_u = arena.intern_sort(lu);
        let sort0 = arena.intern_sort(LevelId::ZERO);

        let false_n = arena.intern_name_str(NameId::ANONYMOUS, "False");
        let false_rec_n = arena.intern_name_str(false_n, "rec");
        let false_c = arena.intern_const(false_n, &[]);
        let b0 = arena.intern_bvar(0);
        let b1 = arena.intern_bvar(1);
        let b2 = arena.intern_bvar(2);

        // Minimal `False`
        let false_rec_ty = {
            let mot_dom = arena.intern_forall(NameId::ANONYMOUS, false_c, sort_u, BinderInfo::Default);
            let ret = arena.intern_app(b1, b0);
            let t_pi = arena.intern_forall(NameId::ANONYMOUS, false_c, ret, BinderInfo::Default);
            arena.intern_forall(NameId::ANONYMOUS, mot_dom, t_pi, BinderInfo::Default)
        };
        arena.push_inductive_block(
            vec![InductiveInfo {
                name: false_n,
                level_params: Box::new([]),
                ty: sort0,
                num_params: 0,
                num_indices: 0,
                all: Box::new([false_n]),
                ctors: Box::new([]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }],
            vec![],
            vec![RecursorInfo {
                name: false_rec_n,
                level_params: Box::new([u]),
                ty: false_rec_ty,
                all: Box::new([false_n]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 0,
                rules: Box::new([]),
                k: false,
                is_unsafe: false,
            }],
        );

        // `def outParam.{u} (α : Sort u) : Sort u := ∀ (p : Prop), p → p`
        let out_n = arena.intern_name_str(NameId::ANONYMOUS, "outParam");
        let out_ty = arena.intern_forall(NameId::ANONYMOUS, sort_u, sort_u, BinderInfo::Default);
        let id_prop = {
            let p_arrow_p = arena.intern_forall(NameId::ANONYMOUS, b0, b1, BinderInfo::Default);
            let all_p = arena.intern_forall(NameId::ANONYMOUS, sort0, p_arrow_p, BinderInfo::Default);
            arena.intern_lam(NameId::ANONYMOUS, sort_u, all_p, BinderInfo::Default)
        };
        arena.push_decl(Decl::Definition {
            name: out_n,
            level_params: Box::new([u]),
            ty: out_ty,
            val: id_prop,
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            all: Box::new([out_n]),
        });

        // `Evil : Prop | mk : outParam.{0} False → Evil` with forged `Evil.rec` expecting `False → ...`
        let evil_n = arena.intern_name_str(NameId::ANONYMOUS, "Evil");
        let evil_mk = arena.intern_name_str(evil_n, "mk");
        let evil_rec = arena.intern_name_str(evil_n, "rec");
        let evil_c = arena.intern_const(evil_n, &[]);
        let evil_mk_c = arena.intern_const(evil_mk, &[]);
        let out_0_c = arena.intern_const(out_n, &[LevelId::ZERO]);
        let out_false = arena.intern_app(out_0_c, false_c);
        let evil_mk_ty = arena.intern_forall(NameId::ANONYMOUS, out_false, evil_c, BinderInfo::Default);

        // Forged `Evil.rec.{u} : ∀ (motive : Evil → Sort u), (∀ (a : False), motive (Evil.mk a)) → ∀ (t : Evil), motive t`
        let forged_rec_ty = {
            let mot_dom = arena.intern_forall(NameId::ANONYMOUS, evil_c, sort_u, BinderInfo::Default);
            let mk_b0 = arena.intern_app(evil_mk_c, b0);
            let mot_mk = arena.intern_app(b1, mk_b0);
            let forged_minor = arena.intern_forall(NameId::ANONYMOUS, false_c, mot_mk, BinderInfo::Default);
            let t_ret = arena.intern_app(b2, b0);
            let t_pi = arena.intern_forall(NameId::ANONYMOUS, evil_c, t_ret, BinderInfo::Default);
            let s_pi = arena.intern_forall(NameId::ANONYMOUS, forged_minor, t_pi, BinderInfo::Default);
            arena.intern_forall(NameId::ANONYMOUS, mot_dom, s_pi, BinderInfo::Default)
        };
        let forged_rhs = {
            let mot_dom = arena.intern_forall(NameId::ANONYMOUS, evil_c, sort_u, BinderInfo::Default);
            let mk_b0 = arena.intern_app(evil_mk_c, b0);
            let mot_mk = arena.intern_app(b1, mk_b0);
            let forged_minor = arena.intern_forall(NameId::ANONYMOUS, false_c, mot_mk, BinderInfo::Default);
            let body = arena.intern_app(b1, b0);
            let l_a = arena.intern_lam(NameId::ANONYMOUS, false_c, body, BinderInfo::Default);
            let l_min = arena.intern_lam(NameId::ANONYMOUS, forged_minor, l_a, BinderInfo::Default);
            arena.intern_lam(NameId::ANONYMOUS, mot_dom, l_min, BinderInfo::Default)
        };
        arena.push_inductive_block(
            vec![InductiveInfo {
                name: evil_n,
                level_params: Box::new([]),
                ty: sort0,
                num_params: 0,
                num_indices: 0,
                all: Box::new([evil_n]),
                ctors: Box::new([evil_mk]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }],
            vec![ConstructorInfo {
                name: evil_mk,
                level_params: Box::new([]),
                ty: evil_mk_ty,
                indep_ind: evil_n,
                cidx: 0,
                num_params: 0,
                num_fields: 1,
                is_unsafe: false,
            }],
            vec![RecursorInfo {
                name: evil_rec,
                level_params: Box::new([u]),
                ty: forged_rec_ty,
                all: Box::new([evil_n]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 1,
                rules: Box::new([RecursorRule {
                    ctor: evil_mk,
                    nfields: 1,
                    rhs: forged_rhs,
                }]),
                k: false,
                is_unsafe: false,
            }],
        );

        let outcome = check_arena(&arena);
        assert!(
            matches!(outcome, KernelOutcome::Rejected(_)),
            "poisoned outParam must NOT strip `outParam False` into `False`, got {outcome:?}"
        );

        // 2. Poisoned `optParam.{u} (α : Sort u) (_ : α) : Sort u := ∀ (p : Prop), p → p`
        let mut arena2 = GlobalArena::new();
        let u2 = arena2.intern_name_str(NameId::ANONYMOUS, "u");
        let lu2 = arena2.intern_level(LevelNode::Param(u2));
        let sort_u2 = arena2.intern_sort(lu2);
        let sort0_2 = arena2.intern_sort(LevelId::ZERO);
        let b0_2 = arena2.intern_bvar(0);
        let b1_2 = arena2.intern_bvar(1);

        let false_n2 = arena2.intern_name_str(NameId::ANONYMOUS, "False");
        let false_rec_n2 = arena2.intern_name_str(false_n2, "rec");
        let false_c2 = arena2.intern_const(false_n2, &[]);
        let false_rec_ty2 = {
            let mot_dom = arena2.intern_forall(NameId::ANONYMOUS, false_c2, sort_u2, BinderInfo::Default);
            let ret = arena2.intern_app(b1_2, b0_2);
            let t_pi = arena2.intern_forall(NameId::ANONYMOUS, false_c2, ret, BinderInfo::Default);
            arena2.intern_forall(NameId::ANONYMOUS, mot_dom, t_pi, BinderInfo::Default)
        };
        arena2.push_inductive_block(
            vec![InductiveInfo {
                name: false_n2,
                level_params: Box::new([]),
                ty: sort0_2,
                num_params: 0,
                num_indices: 0,
                all: Box::new([false_n2]),
                ctors: Box::new([]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }],
            vec![],
            vec![RecursorInfo {
                name: false_rec_n2,
                level_params: Box::new([u2]),
                ty: false_rec_ty2,
                all: Box::new([false_n2]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 0,
                rules: Box::new([]),
                k: false,
                is_unsafe: false,
            }],
        );

        let opt_n = arena2.intern_name_str(NameId::ANONYMOUS, "optParam");
        let opt_ty = {
            let d1 = arena2.intern_forall(NameId::ANONYMOUS, b0_2, sort_u2, BinderInfo::Default);
            arena2.intern_forall(NameId::ANONYMOUS, sort_u2, d1, BinderInfo::Default)
        };
        let opt_bad_val = {
            let p_arrow_p = arena2.intern_forall(NameId::ANONYMOUS, b0_2, b1_2, BinderInfo::Default);
            let all_p = arena2.intern_forall(NameId::ANONYMOUS, sort0_2, p_arrow_p, BinderInfo::Default);
            let l1 = arena2.intern_lam(NameId::ANONYMOUS, b0_2, all_p, BinderInfo::Default);
            arena2.intern_lam(NameId::ANONYMOUS, sort_u2, l1, BinderInfo::Default)
        };
        arena2.push_decl(Decl::Definition {
            name: opt_n,
            level_params: Box::new([u2]),
            ty: opt_ty,
            val: opt_bad_val,
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            all: Box::new([opt_n]),
        });

        let true_n2 = arena2.intern_name_str(NameId::ANONYMOUS, "True");
        let true_intro2 = arena2.intern_name_str(true_n2, "intro");
        let true_rec2 = arena2.intern_name_str(true_n2, "rec");
        let true_c2 = arena2.intern_const(true_n2, &[]);
        let true_intro_c2 = arena2.intern_const(true_intro2, &[]);
        let true_rec_ty2 = {
            let mot_dom = arena2.intern_forall(NameId::ANONYMOUS, true_c2, sort_u2, BinderInfo::Default);
            let m_intro = arena2.intern_app(b0_2, true_intro_c2);
            let ret = arena2.intern_app(b1_2, b0_2);
            let t_pi = arena2.intern_forall(NameId::ANONYMOUS, true_c2, ret, BinderInfo::Default);
            let s_pi = arena2.intern_forall(NameId::ANONYMOUS, m_intro, t_pi, BinderInfo::Default);
            arena2.intern_forall(NameId::ANONYMOUS, mot_dom, s_pi, BinderInfo::Default)
        };
        let true_rhs2 = {
            let mot_dom = arena2.intern_forall(NameId::ANONYMOUS, true_c2, sort_u2, BinderInfo::Default);
            let m_intro = arena2.intern_app(b0_2, true_intro_c2);
            let l_m = arena2.intern_lam(NameId::ANONYMOUS, m_intro, b0_2, BinderInfo::Default);
            arena2.intern_lam(NameId::ANONYMOUS, mot_dom, l_m, BinderInfo::Default)
        };
        arena2.push_inductive_block(
            vec![InductiveInfo {
                name: true_n2,
                level_params: Box::new([]),
                ty: sort0_2,
                num_params: 0,
                num_indices: 0,
                all: Box::new([true_n2]),
                ctors: Box::new([true_intro2]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }],
            vec![ConstructorInfo {
                name: true_intro2,
                level_params: Box::new([]),
                ty: true_c2,
                indep_ind: true_n2,
                cidx: 0,
                num_params: 0,
                num_fields: 0,
                is_unsafe: false,
            }],
            vec![RecursorInfo {
                name: true_rec2,
                level_params: Box::new([u2]),
                ty: true_rec_ty2,
                all: Box::new([true_n2]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 1,
                rules: Box::new([RecursorRule {
                    ctor: true_intro2,
                    nfields: 0,
                    rhs: true_rhs2,
                }]),
                k: false,
                is_unsafe: false,
            }],
        );

        let opt_false = {
            let t = arena2.intern_const(opt_n, &[LevelId::ZERO]);
            let t = arena2.intern_app(t, true_c2);
            arena2.intern_app(t, true_intro_c2)
        };
        let evil2_n = arena2.intern_name_str(NameId::ANONYMOUS, "EvilOpt");
        let evil2_mk = arena2.intern_name_str(evil2_n, "mk");
        let evil2_rec = arena2.intern_name_str(evil2_n, "rec");
        let evil2_c = arena2.intern_const(evil2_n, &[]);
        let evil2_mk_c = arena2.intern_const(evil2_mk, &[]);
        let evil2_mk_ty = arena2.intern_forall(NameId::ANONYMOUS, opt_false, evil2_c, BinderInfo::Default);
        let b2_2 = arena2.intern_bvar(2);
        let forged_rec_ty2 = {
            let mot_dom = arena2.intern_forall(NameId::ANONYMOUS, evil2_c, sort_u2, BinderInfo::Default);
            let mk_b0 = arena2.intern_app(evil2_mk_c, b0_2);
            let mot_mk = arena2.intern_app(b1_2, mk_b0);
            let forged_minor = arena2.intern_forall(NameId::ANONYMOUS, true_c2, mot_mk, BinderInfo::Default);
            let t_ret = arena2.intern_app(b2_2, b0_2);
            let t_pi = arena2.intern_forall(NameId::ANONYMOUS, evil2_c, t_ret, BinderInfo::Default);
            let s_pi = arena2.intern_forall(NameId::ANONYMOUS, forged_minor, t_pi, BinderInfo::Default);
            arena2.intern_forall(NameId::ANONYMOUS, mot_dom, s_pi, BinderInfo::Default)
        };
        let forged_rhs2 = {
            let mot_dom = arena2.intern_forall(NameId::ANONYMOUS, evil2_c, sort_u2, BinderInfo::Default);
            let mk_b0 = arena2.intern_app(evil2_mk_c, b0_2);
            let mot_mk = arena2.intern_app(b1_2, mk_b0);
            let forged_minor = arena2.intern_forall(NameId::ANONYMOUS, true_c2, mot_mk, BinderInfo::Default);
            let body = arena2.intern_app(b1_2, b0_2);
            let l_a = arena2.intern_lam(NameId::ANONYMOUS, true_c2, body, BinderInfo::Default);
            let l_min = arena2.intern_lam(NameId::ANONYMOUS, forged_minor, l_a, BinderInfo::Default);
            arena2.intern_lam(NameId::ANONYMOUS, mot_dom, l_min, BinderInfo::Default)
        };
        arena2.push_inductive_block(
            vec![InductiveInfo {
                name: evil2_n,
                level_params: Box::new([]),
                ty: sort0_2,
                num_params: 0,
                num_indices: 0,
                all: Box::new([evil2_n]),
                ctors: Box::new([evil2_mk]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }],
            vec![ConstructorInfo {
                name: evil2_mk,
                level_params: Box::new([]),
                ty: evil2_mk_ty,
                indep_ind: evil2_n,
                cidx: 0,
                num_params: 0,
                num_fields: 1,
                is_unsafe: false,
            }],
            vec![RecursorInfo {
                name: evil2_rec,
                level_params: Box::new([u2]),
                ty: forged_rec_ty2,
                all: Box::new([evil2_n]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 1,
                rules: Box::new([RecursorRule {
                    ctor: evil2_mk,
                    nfields: 1,
                    rhs: forged_rhs2,
                }]),
                k: false,
                is_unsafe: false,
            }],
        );

        let outcome2 = check_arena(&arena2);
        assert!(
            matches!(outcome2, KernelOutcome::Rejected(_)),
            "poisoned optParam must NOT strip `optParam True True.intro` into `True`, got {outcome2:?}"
        );

        // 3. Genuine `def outParam.{u} (α : Sort u) : Sort u := α` MUST still verify & accept!
        let mut arena3 = GlobalArena::new();
        let u3 = arena3.intern_name_str(NameId::ANONYMOUS, "u");
        let lu3 = arena3.intern_level(LevelNode::Param(u3));
        let sort_u3 = arena3.intern_sort(lu3);
        let sort0_3 = arena3.intern_sort(LevelId::ZERO);
        let b0_3 = arena3.intern_bvar(0);
        let b1_3 = arena3.intern_bvar(1);
        let b2_3 = arena3.intern_bvar(2);

        let false_n3 = arena3.intern_name_str(NameId::ANONYMOUS, "False");
        let false_rec_n3 = arena3.intern_name_str(false_n3, "rec");
        let false_c3 = arena3.intern_const(false_n3, &[]);
        let false_rec_ty3 = {
            let mot_dom = arena3.intern_forall(NameId::ANONYMOUS, false_c3, sort_u3, BinderInfo::Default);
            let ret = arena3.intern_app(b1_3, b0_3);
            let t_pi = arena3.intern_forall(NameId::ANONYMOUS, false_c3, ret, BinderInfo::Default);
            arena3.intern_forall(NameId::ANONYMOUS, mot_dom, t_pi, BinderInfo::Default)
        };
        arena3.push_inductive_block(
            vec![InductiveInfo {
                name: false_n3,
                level_params: Box::new([]),
                ty: sort0_3,
                num_params: 0,
                num_indices: 0,
                all: Box::new([false_n3]),
                ctors: Box::new([]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }],
            vec![],
            vec![RecursorInfo {
                name: false_rec_n3,
                level_params: Box::new([u3]),
                ty: false_rec_ty3,
                all: Box::new([false_n3]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 0,
                rules: Box::new([]),
                k: false,
                is_unsafe: false,
            }],
        );

        let out_n3 = arena3.intern_name_str(NameId::ANONYMOUS, "outParam");
        let out_ty3 = arena3.intern_forall(NameId::ANONYMOUS, sort_u3, sort_u3, BinderInfo::Default);
        let out_val3 = arena3.intern_lam(NameId::ANONYMOUS, sort_u3, b0_3, BinderInfo::Default);
        arena3.push_decl(Decl::Definition {
            name: out_n3,
            level_params: Box::new([u3]),
            ty: out_ty3,
            val: out_val3,
            hints: ReducibilityHints::Regular(0),
            safety: DefinitionSafety::Safe,
            all: Box::new([out_n3]),
        });

        let good_n3 = arena3.intern_name_str(NameId::ANONYMOUS, "Good");
        let good_mk3 = arena3.intern_name_str(good_n3, "mk");
        let good_rec3 = arena3.intern_name_str(good_n3, "rec");
        let good_c3 = arena3.intern_const(good_n3, &[]);
        let good_mk_c3 = arena3.intern_const(good_mk3, &[]);
        let out_0_c3 = arena3.intern_const(out_n3, &[LevelId::ZERO]);
        let out_false3 = arena3.intern_app(out_0_c3, false_c3);
        let good_mk_ty3 = arena3.intern_forall(NameId::ANONYMOUS, out_false3, good_c3, BinderInfo::Default);
        let good_rec_ty3 = {
            let mot_dom = arena3.intern_forall(NameId::ANONYMOUS, good_c3, sort_u3, BinderInfo::Default);
            let mk_b0 = arena3.intern_app(good_mk_c3, b0_3);
            let mot_mk = arena3.intern_app(b1_3, mk_b0);
            let minor = arena3.intern_forall(NameId::ANONYMOUS, false_c3, mot_mk, BinderInfo::Default);
            let t_ret = arena3.intern_app(b2_3, b0_3);
            let t_pi = arena3.intern_forall(NameId::ANONYMOUS, good_c3, t_ret, BinderInfo::Default);
            let s_pi = arena3.intern_forall(NameId::ANONYMOUS, minor, t_pi, BinderInfo::Default);
            arena3.intern_forall(NameId::ANONYMOUS, mot_dom, s_pi, BinderInfo::Default)
        };
        let good_rhs3 = {
            let mot_dom = arena3.intern_forall(NameId::ANONYMOUS, good_c3, sort_u3, BinderInfo::Default);
            let mk_b0 = arena3.intern_app(good_mk_c3, b0_3);
            let mot_mk = arena3.intern_app(b1_3, mk_b0);
            let minor = arena3.intern_forall(NameId::ANONYMOUS, false_c3, mot_mk, BinderInfo::Default);
            let body = arena3.intern_app(b1_3, b0_3);
            let l_a = arena3.intern_lam(NameId::ANONYMOUS, false_c3, body, BinderInfo::Default);
            let l_min = arena3.intern_lam(NameId::ANONYMOUS, minor, l_a, BinderInfo::Default);
            arena3.intern_lam(NameId::ANONYMOUS, mot_dom, l_min, BinderInfo::Default)
        };
        arena3.push_inductive_block(
            vec![InductiveInfo {
                name: good_n3,
                level_params: Box::new([]),
                ty: sort0_3,
                num_params: 0,
                num_indices: 0,
                all: Box::new([good_n3]),
                ctors: Box::new([good_mk3]),
                num_nested: 0,
                is_rec: false,
                is_unsafe: false,
                is_reflexive: false,
            }],
            vec![ConstructorInfo {
                name: good_mk3,
                level_params: Box::new([]),
                ty: good_mk_ty3,
                indep_ind: good_n3,
                cidx: 0,
                num_params: 0,
                num_fields: 1,
                is_unsafe: false,
            }],
            vec![RecursorInfo {
                name: good_rec3,
                level_params: Box::new([u3]),
                ty: good_rec_ty3,
                all: Box::new([good_n3]),
                num_params: 0,
                num_indices: 0,
                num_motives: 1,
                num_minors: 1,
                rules: Box::new([RecursorRule {
                    ctor: good_mk3,
                    nfields: 1,
                    rhs: good_rhs3,
                }]),
                k: false,
                is_unsafe: false,
            }],
        );

        let outcome3 = check_arena(&arena3);
        assert!(
            matches!(outcome3, KernelOutcome::Accepted),
            "genuine identity outParam must be verified & stripped in recursor synthesis, got {outcome3:?}"
        );
    }
}
