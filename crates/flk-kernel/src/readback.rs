//! Cold-path diagnostic formatting and pretty-printing for `kernel_v2`.
//!
//! Reads cold metadata (`GlobalArena::names`, `GlobalArena::cold_binders`,
//! `GlobalArena::expr_hot`) ONLY when constructing error messages or diagnostic
//! output. Never called on the hot type-checking or reduction path.

use super::level::{LevelView, U};
use super::{Check, V2Error, Val, ABS, MAX_SEMANTIC_DEPTH, R, V};
use crate::arena::intern::GlobalArena;
use crate::types::{BinderInfo, ExprId, ExprTag, FVarId, LevelId, LevelNode, NameId, NameNode};
use num_bigint::BigUint;
use rustc_hash::FxHashMap as Map;

/// Format a `NameId` from `GlobalArena` as a dotted Lean name string.
pub(crate) fn format_name(arena: &GlobalArena, id: NameId) -> String {
    let mut parts: Vec<String> = Vec::new();
    let mut cur = id;
    let mut guard = 0usize;
    while cur != NameId::ANONYMOUS && guard < 1024 {
        guard += 1;
        match arena.names.get(cur.0 as usize) {
            Some(NameNode::Anonymous) | None => break,
            Some(NameNode::Str { parent, s }) => {
                parts.push(s.to_string());
                cur = *parent;
            }
            Some(NameNode::Num { parent, n }) => {
                parts.push(n.to_string());
                cur = *parent;
            }
        }
    }
    if parts.is_empty() {
        return "[anonymous]".to_string();
    }
    parts.reverse();
    parts.join(".")
}

/// Format a `LevelId` from `GlobalArena` into human-readable Lean universe syntax.
#[cold]
pub fn format_level(arena: &GlobalArena, root: LevelId) -> String {
    fn peel_offset(arena: &GlobalArena, mut id: LevelId) -> (LevelId, u32) {
        let mut off = 0u32;
        while off < 4096 {
            match arena.levels.get(id.0 as usize).copied() {
                Some(LevelNode::Succ(inner)) => {
                    id = inner;
                    off += 1;
                }
                _ => break,
            }
        }
        (id, off)
    }

    fn fmt(arena: &GlobalArena, id: LevelId, depth: usize, out: &mut String) {
        if depth == 0 {
            out.push_str("...");
            return;
        }
        let (base, off) = peel_offset(arena, id);
        match arena.levels.get(base.0 as usize).copied() {
            Some(LevelNode::Zero) | None => {
                out.push_str(&off.to_string());
            }
            Some(LevelNode::Param(n)) => {
                out.push_str(&format_name(arena, n));
                if off > 0 {
                    out.push_str(&format!("+{off}"));
                }
            }
            Some(LevelNode::Max(a, b)) => {
                if off > 0 {
                    out.push('(');
                }
                out.push_str("max ");
                fmt_atom(arena, a, depth - 1, out);
                out.push(' ');
                fmt_atom(arena, b, depth - 1, out);
                if off > 0 {
                    out.push_str(&format!(")+{off}"));
                }
            }
            Some(LevelNode::IMax(a, b)) => {
                if off > 0 {
                    out.push('(');
                }
                out.push_str("imax ");
                fmt_atom(arena, a, depth - 1, out);
                out.push(' ');
                fmt_atom(arena, b, depth - 1, out);
                if off > 0 {
                    out.push_str(&format!(")+{off}"));
                }
            }
            Some(LevelNode::Succ(_)) => {
                out.push_str("...");
            }
        }
    }

    fn fmt_atom(arena: &GlobalArena, id: LevelId, depth: usize, out: &mut String) {
        let (base, off) = peel_offset(arena, id);
        let compound = matches!(
            arena.levels.get(base.0 as usize),
            Some(LevelNode::Max(_, _) | LevelNode::IMax(_, _))
        ) || (off > 0 && matches!(arena.levels.get(base.0 as usize), Some(LevelNode::Param(_))));
        if compound {
            out.push('(');
            fmt(arena, id, depth, out);
            out.push(')');
        } else {
            fmt(arena, id, depth, out);
        }
    }

    let mut out = String::new();
    fmt(arena, root, 64, &mut out);
    out
}

#[inline]
fn binder_brackets(info: BinderInfo) -> (&'static str, &'static str) {
    match info {
        BinderInfo::Default => ("(", ")"),
        BinderInfo::Implicit => ("{", "}"),
        BinderInfo::StrictImplicit => ("⦃", "⦄"),
        BinderInfo::InstImplicit => ("[", "]"),
    }
}

/// Format a cold binder annotation for an enclosing `Lam` / `ForallE` `ExprId` if available.
fn cold_binder_prefix(
    arena: &GlobalArena,
    src_expr_id: u32,
) -> Option<(String, &'static str, &'static str)> {
    let hot = arena.expr_hot.get(src_expr_id as usize)?;
    if !matches!(hot.tag, ExprTag::Lam | ExprTag::ForallE) {
        return None;
    }
    let binder = arena.cold_binders.get(hot.c as usize)?;
    let name = if binder.name == NameId::ANONYMOUS {
        "_".to_string()
    } else {
        format_name(arena, binder.name)
    };
    let (open, close) = binder_brackets(binder.info);
    Some((name, open, close))
}

/// Cold-path Lean 4 expression pretty-printer operating directly over `GlobalArena`.
///
/// Formats binder telescopes, non-dependent arrows (`A → B`), `let`, `Sort`/`Type`,
/// `App` spines, `Const` universe lists, `Proj`, `Nat`/`Str` literals, `MData`,
/// and `BinderInfo` brackets (`()`, `{}`, `⦃⦄`, `[]`) under strict depth and node budgets.
pub struct PrettyPrinter<'a> {
    arena: &'a GlobalArena,
    max_depth: usize,
    node_budget: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Prec {
    Top = 0,
    ArrowLhs = 1,
    AppArg = 2,
}

impl<'a> PrettyPrinter<'a> {
    #[cold]
    pub fn new(arena: &'a GlobalArena) -> Self {
        Self {
            arena,
            max_depth: 32,
            node_budget: 4096,
        }
    }

    #[cold]
    pub fn with_max_depth(mut self, max_depth: usize) -> Self {
        self.max_depth = max_depth;
        self
    }

    #[cold]
    pub fn with_node_budget(mut self, node_budget: usize) -> Self {
        self.node_budget = node_budget;
        self
    }

    #[cold]
    pub fn format_expr(&self, root: ExprId) -> String {
        let mut out = String::new();
        let mut binders: Vec<String> = Vec::new();
        let mut budget = self.node_budget;
        self.fmt_expr(root, Prec::Top, self.max_depth, &mut budget, &mut binders, &mut out);
        out
    }

    fn expr_is_dep_body(&self, body: ExprId) -> bool {
        let idx = body.0 as usize;
        if let Some(&uses) = self.arena.expr_uses.get(idx) {
            return (uses & 1) != 0;
        }
        self.arena
            .expr_hot
            .get(idx)
            .is_some_and(|h| h.loose_bvar_range > 0)
    }

    fn fresh_binder_name(&self, raw: NameId, binders: &[String]) -> String {
        if raw == NameId::ANONYMOUS {
            return "_".to_string();
        }
        let base = format_name(self.arena, raw);
        if !binders.iter().any(|b| b == &base) {
            return base;
        }
        let mut suffix = 1usize;
        loop {
            let cand = format!("{base}_{suffix}");
            if !binders.iter().any(|b| b == &cand) {
                return cand;
            }
            suffix += 1;
        }
    }

    fn fmt_expr(
        &self,
        mut id: ExprId,
        prec: Prec,
        depth: usize,
        budget: &mut usize,
        binders: &mut Vec<String>,
        out: &mut String,
    ) {
        // Transparently unwrap MData layers (bounded against malformed cycles).
        for _ in 0..64 {
            match self.arena.expr_hot.get(id.0 as usize) {
                Some(h) if h.tag == ExprTag::MData => id = ExprId(h.a),
                _ => break,
            }
        }
        if depth == 0 || *budget == 0 {
            out.push_str("...");
            return;
        }
        *budget -= 1;

        let Some(&hot) = self.arena.expr_hot.get(id.0 as usize) else {
            out.push_str(&format!("<expr#{}>", id.0));
            return;
        };

        match hot.tag {
            ExprTag::BVar => {
                let idx = hot.a as usize;
                if idx < binders.len() {
                    let name = &binders[binders.len() - 1 - idx];
                    out.push_str(name);
                } else {
                    out.push_str(&format!("#{idx}"));
                }
            }
            ExprTag::Sort => {
                let lv = LevelId(hot.a);
                match self.arena.levels.get(lv.0 as usize).copied() {
                    Some(LevelNode::Zero) => out.push_str("Prop"),
                    Some(LevelNode::Succ(inner)) => {
                        if matches!(
                            self.arena.levels.get(inner.0 as usize),
                            Some(LevelNode::Zero)
                        ) {
                            out.push_str("Type");
                        } else {
                            let need_parens = prec >= Prec::AppArg;
                            if need_parens {
                                out.push('(');
                            }
                            out.push_str("Type ");
                            let s = format_level(self.arena, inner);
                            if s.contains(' ') {
                                out.push('(');
                                out.push_str(&s);
                                out.push(')');
                            } else {
                                out.push_str(&s);
                            }
                            if need_parens {
                                out.push(')');
                            }
                        }
                    }
                    _ => {
                        let need_parens = prec >= Prec::AppArg;
                        if need_parens {
                            out.push('(');
                        }
                        out.push_str("Sort ");
                        let s = format_level(self.arena, lv);
                        if s.contains(' ') {
                            out.push('(');
                            out.push_str(&s);
                            out.push(')');
                        } else {
                            out.push_str(&s);
                        }
                        if need_parens {
                            out.push(')');
                        }
                    }
                }
            }
            ExprTag::Const => {
                out.push_str(&format_name(self.arena, NameId(hot.a)));
                let levels = self.arena.get_const_levels_from_hot(hot);
                if !levels.is_empty() {
                    out.push_str(".{");
                    for (i, &lv) in levels.iter().enumerate() {
                        if i > 0 {
                            out.push_str(", ");
                        }
                        out.push_str(&format_level(self.arena, lv));
                    }
                    out.push('}');
                }
            }
            ExprTag::App => {
                let need_parens = prec >= Prec::AppArg;
                if need_parens {
                    out.push('(');
                }
                let mut spine = Vec::new();
                let mut head = id;
                for _ in 0..256 {
                    let mut unwrapped = head;
                    for _ in 0..16 {
                        match self.arena.expr_hot.get(unwrapped.0 as usize) {
                            Some(h) if h.tag == ExprTag::MData => unwrapped = ExprId(h.a),
                            _ => break,
                        }
                    }
                    match self.arena.expr_hot.get(unwrapped.0 as usize) {
                        Some(h) if h.tag == ExprTag::App => {
                            spine.push(ExprId(h.b));
                            head = ExprId(h.a);
                        }
                        _ => {
                            head = unwrapped;
                            break;
                        }
                    }
                }
                self.fmt_expr(head, Prec::AppArg, depth - 1, budget, binders, out);
                for &arg in spine.iter().rev() {
                    out.push(' ');
                    self.fmt_expr(arg, Prec::AppArg, depth - 1, budget, binders, out);
                }
                if need_parens {
                    out.push(')');
                }
            }
            ExprTag::Lam => {
                let need_parens = prec >= Prec::ArrowLhs;
                if need_parens {
                    out.push('(');
                }
                out.push_str("fun");
                let saved = binders.len();
                let mut cur = id;
                let mut steps = 0usize;
                while steps < depth && *budget > 0 {
                    let Some(&ch) = self.arena.expr_hot.get(cur.0 as usize) else {
                        break;
                    };
                    if ch.tag != ExprTag::Lam {
                        break;
                    }
                    let (bname, binfo) = self
                        .arena
                        .cold_binders
                        .get(ch.c as usize)
                        .map_or((NameId::ANONYMOUS, BinderInfo::Default), |b| (b.name, b.info));
                    let name = self.fresh_binder_name(bname, binders);
                    let (open, close) = binder_brackets(binfo);
                    out.push(' ');
                    out.push_str(open);
                    out.push_str(&name);
                    out.push_str(" : ");
                    self.fmt_expr(ExprId(ch.a), Prec::Top, depth - 1, budget, binders, out);
                    out.push_str(close);
                    binders.push(name);
                    cur = ExprId(ch.b);
                    steps += 1;
                }
                out.push_str(" => ");
                self.fmt_expr(
                    cur,
                    Prec::Top,
                    depth.saturating_sub(steps).max(1) - 1,
                    budget,
                    binders,
                    out,
                );
                binders.truncate(saved);
                if need_parens {
                    out.push(')');
                }
            }
            ExprTag::ForallE => {
                let need_parens = prec >= Prec::ArrowLhs;
                if need_parens {
                    out.push('(');
                }
                let binfo = self
                    .arena
                    .cold_binders
                    .get(hot.c as usize)
                    .map_or(BinderInfo::Default, |b| b.info);
                let body = ExprId(hot.b);
                if binfo == BinderInfo::Default && !self.expr_is_dep_body(body) {
                    self.fmt_expr(ExprId(hot.a), Prec::ArrowLhs, depth - 1, budget, binders, out);
                    out.push_str(" → ");
                    binders.push("_".to_string());
                    self.fmt_expr(body, Prec::Top, depth - 1, budget, binders, out);
                    binders.pop();
                } else {
                    out.push('∀');
                    let saved = binders.len();
                    let mut cur = id;
                    let mut steps = 0usize;
                    while steps < depth && *budget > 0 {
                        let Some(&ch) = self.arena.expr_hot.get(cur.0 as usize) else {
                            break;
                        };
                        if ch.tag != ExprTag::ForallE {
                            break;
                        }
                        let (bn, bi) = self
                            .arena
                            .cold_binders
                            .get(ch.c as usize)
                            .map_or((NameId::ANONYMOUS, BinderInfo::Default), |b| (b.name, b.info));
                        let cbody = ExprId(ch.b);
                        if steps > 0 && bi == BinderInfo::Default && !self.expr_is_dep_body(cbody) {
                            break;
                        }
                        let name = self.fresh_binder_name(bn, binders);
                        let (open, close) = binder_brackets(bi);
                        out.push(' ');
                        out.push_str(open);
                        if bi == BinderInfo::InstImplicit && bn == NameId::ANONYMOUS {
                            self.fmt_expr(ExprId(ch.a), Prec::Top, depth - 1, budget, binders, out);
                        } else {
                            out.push_str(&name);
                            out.push_str(" : ");
                            self.fmt_expr(ExprId(ch.a), Prec::Top, depth - 1, budget, binders, out);
                        }
                        out.push_str(close);
                        binders.push(name);
                        cur = cbody;
                        steps += 1;
                    }
                    out.push_str(", ");
                    self.fmt_expr(
                        cur,
                        Prec::Top,
                        depth.saturating_sub(steps).max(1) - 1,
                        budget,
                        binders,
                        out,
                    );
                    binders.truncate(saved);
                }
                if need_parens {
                    out.push(')');
                }
            }
            ExprTag::LetE => {
                let need_parens = prec >= Prec::ArrowLhs;
                if need_parens {
                    out.push('(');
                }
                let name = format!("_let{}", binders.len());
                out.push_str("let ");
                out.push_str(&name);
                out.push_str(" : ");
                self.fmt_expr(ExprId(hot.a), Prec::Top, depth - 1, budget, binders, out);
                out.push_str(" := ");
                self.fmt_expr(ExprId(hot.b), Prec::Top, depth - 1, budget, binders, out);
                out.push_str("; ");
                binders.push(name);
                self.fmt_expr(ExprId(hot.c), Prec::Top, depth - 1, budget, binders, out);
                binders.pop();
                if need_parens {
                    out.push(')');
                }
            }
            ExprTag::LitNat => {
                if let Some(n) = self.arena.get_lit_nat_u64(id) {
                    out.push_str(&n.to_string());
                } else if let Some(big) = self.arena.get_lit_bignat(id) {
                    out.push_str(&big.to_string());
                } else {
                    out.push_str("<nat?>");
                }
            }
            ExprTag::LitStr => {
                if (hot.a as usize) < self.arena.cold_strings.len() {
                    out.push_str(&format!("{:?}", self.arena.get_lit_str(id)));
                } else {
                    out.push_str("<str?>");
                }
            }
            ExprTag::Proj => {
                let need_parens = prec >= Prec::AppArg;
                if need_parens {
                    out.push('(');
                }
                out.push_str(&format_name(self.arena, NameId(hot.a)));
                out.push('.');
                out.push_str(&hot.b.to_string());
                out.push(' ');
                self.fmt_expr(ExprId(hot.c), Prec::AppArg, depth - 1, budget, binders, out);
                if need_parens {
                    out.push(')');
                }
            }
            ExprTag::MData => {
                out.push_str("...");
            }
            ExprTag::FVar => {
                out.push_str(&format!("_f{}", hot.a));
            }
        }
    }
}

/// Convenience cold-path helper to pretty-print a `GlobalArena` expression up to `max_depth`.
#[cold]
pub fn pretty_print_expr(arena: &GlobalArena, root: ExprId, max_depth: usize) -> String {
    PrettyPrinter::new(arena)
        .with_max_depth(max_depth)
        .format_expr(root)
}

impl Check<'_> {
    /// Human-readable cold-path description of a `Val` using preserved cold
    /// `GlobalArena` names and binder annotations recorded in `Memo::src`.
    #[cold]
    pub(crate) fn describe(&self, v: V, depth: u8) -> String {
        if depth == 0 {
            return format!("#{v}");
        }
        match self.node(v) {
            Val::Sort(0) => "Prop".to_string(),
            Val::Sort(1) => "Type".to_string(),
            Val::Sort(u) => format!("Sort({u})"),
            Val::Const(n, _) => format_name(self.p.arena, NameId(n)),
            Val::App(f, ..) => {
                let args = self.slice(v);
                let mut out = format!("({}", self.describe(f, depth - 1));
                for &x in args.iter().take(8) {
                    out.push(' ');
                    out.push_str(&self.describe(x, depth - 1));
                }
                if args.len() > 8 {
                    out.push_str(" ...");
                }
                out.push(')');
                out
            }
            Val::Local(i, _) => {
                if (i & ABS) != 0 {
                    format!("_f{}", i & !ABS)
                } else {
                    format!("_x{i}")
                }
            }
            Val::Lam(dom, _) => {
                let dom_str = self.describe(dom, depth - 1);
                let src = self.h.memo[v as usize].src;
                if src != u32::MAX {
                    if let Some((bname, open, close)) = cold_binder_prefix(self.p.arena, src) {
                        return format!("fun {open}{bname} : {dom_str}{close} => ...");
                    }
                }
                format!("fun (_ : {dom_str}) => ...")
            }
            Val::Pi(dom, _) => {
                let dom_str = self.describe(dom, depth - 1);
                let src = self.h.memo[v as usize].src;
                if src != u32::MAX {
                    if let Some((bname, open, close)) = cold_binder_prefix(self.p.arena, src) {
                        return format!("∀ {open}{bname} : {dom_str}{close}, ...");
                    }
                }
                format!("({dom_str} → ...)")
            }
            Val::Let(_, _, body) => self.describe(body, depth - 1),
            Val::Proj(n, i, x) => format!(
                "{}.{} {}",
                format_name(self.p.arena, NameId(n)),
                i,
                self.describe(x, depth - 1)
            ),
            Val::Small(k) => k.to_string(),
            Val::Big(i) => self.big(i).to_string(),
            Val::Str(i) => format!("{:?}", self.p.strings[i as usize]),
        }
    }

    /// Rich cold-path pretty-printer for a kernel `Val`, instantiating `Lam`/`Pi` closures
    /// with fresh display locals up to `max_depth` and recovering binder names from `Memo::src`.
    #[cold]
    #[allow(dead_code)]
    pub(crate) fn pretty_val(&mut self, v: V, max_depth: usize) -> String {
        let mut names: Vec<(u32, String)> = Vec::new();
        self.pretty_val_inner(v, max_depth, &mut names)
    }

    #[cold]
    fn pretty_val_inner(
        &mut self,
        v: V,
        depth: usize,
        local_names: &mut Vec<(u32, String)>,
    ) -> String {
        if depth == 0 {
            return "...".to_string();
        }
        match self.node(v) {
            Val::Sort(0) => "Prop".to_string(),
            Val::Sort(1) => "Type".to_string(),
            Val::Sort(u) => format!("Sort({u})"),
            Val::Const(n, _) => format_name(self.p.arena, NameId(n)),
            Val::App(f, ..) => {
                let args = self.args(v);
                let mut out = format!("({}", self.pretty_val_inner(f, depth - 1, local_names));
                for &x in args.iter().take(16) {
                    out.push(' ');
                    out.push_str(&self.pretty_val_inner(x, depth - 1, local_names));
                }
                if args.len() > 16 {
                    out.push_str(" ...");
                }
                out.push(')');
                out
            }
            Val::Local(i, _) => {
                if let Some((_, name)) = local_names.iter().rev().find(|(id, _)| *id == i) {
                    return name.clone();
                }
                if (i & ABS) != 0 {
                    format!("_f{}", i & !ABS)
                } else {
                    format!("_x{i}")
                }
            }
            Val::Lam(dom, scope) => {
                let dom_str = self.pretty_val_inner(dom, depth - 1, local_names);
                let src = self.h.memo[v as usize].src;
                let (bname, open, close) = if src != u32::MAX {
                    cold_binder_prefix(self.p.arena, src)
                        .unwrap_or_else(|| ("_".to_string(), "(", ")"))
                } else {
                    ("_".to_string(), "(", ")")
                };
                let x = self.local(dom);
                let Val::Local(x_id, _) = self.node(x) else {
                    unreachable!("local returns Val::Local")
                };
                let body_str = match self.inst(scope, x) {
                    Ok(body) => {
                        let display = if bname == "_" {
                            format!("_x{}", local_names.len())
                        } else {
                            bname.clone()
                        };
                        local_names.push((x_id, display));
                        let s = self.pretty_val_inner(body, depth - 1, local_names);
                        local_names.pop();
                        s
                    }
                    Err(_) => "...".to_string(),
                };
                format!("fun {open}{bname} : {dom_str}{close} => {body_str}")
            }
            Val::Pi(dom, scope) => {
                let dom_str = self.pretty_val_inner(dom, depth - 1, local_names);
                let src = self.h.memo[v as usize].src;
                let (bname, open, close) = if src != u32::MAX {
                    cold_binder_prefix(self.p.arena, src)
                        .unwrap_or_else(|| ("_".to_string(), "(", ")"))
                } else {
                    ("_".to_string(), "(", ")")
                };
                let x = self.local(dom);
                let Val::Local(x_id, _) = self.node(x) else {
                    unreachable!("local returns Val::Local")
                };
                let body_str = match self.inst(scope, x) {
                    Ok(body) => {
                        let display = if bname == "_" {
                            format!("_x{}", local_names.len())
                        } else {
                            bname.clone()
                        };
                        local_names.push((x_id, display));
                        let s = self.pretty_val_inner(body, depth - 1, local_names);
                        local_names.pop();
                        s
                    }
                    Err(_) => "...".to_string(),
                };
                if open == "(" && bname == "_" && !body_str.contains(&format!("_x{}", local_names.len()))
                {
                    format!("({dom_str} → {body_str})")
                } else {
                    format!("∀ {open}{bname} : {dom_str}{close}, {body_str}")
                }
            }
            Val::Let(_, _, body) => self.pretty_val_inner(body, depth - 1, local_names),
            Val::Proj(n, i, x) => format!(
                "{}.{} {}",
                format_name(self.p.arena, NameId(n)),
                i,
                self.pretty_val_inner(x, depth - 1, local_names)
            ),
            Val::Small(k) => k.to_string(),
            Val::Big(i) => self.big(i).to_string(),
            Val::Str(i) => format!("{:?}", self.p.strings[i as usize]),
        }
    }

    /// Cold-path readback of a kernel `Val` into a standalone `ReadbackExpr` tree
    /// that can be interned into a mutable `GlobalArena` after `Check` is dropped.
    #[cold]
    pub(crate) fn readback_val(
        &mut self,
        v: V,
        level_params: &[NameId],
        local_to_fvar: &Map<u32, FVarId>,
    ) -> R<ReadbackExpr> {
        let mut binders: Vec<u32> = Vec::new();
        self.readback_val_inner(v, level_params, local_to_fvar, &mut binders, 0)
    }

    #[cold]
    fn readback_level(&self, u: U, level_params: &[NameId], depth: u32) -> R<ReadbackLevel> {
        if depth >= 4096 {
            return Err(V2Error::declined("level readback depth limit exceeded"));
        }
        match self.h.levels.view_node(u) {
            LevelView::Zero => Ok(ReadbackLevel::Zero),
            LevelView::Succ(a) => Ok(ReadbackLevel::Succ(Box::new(
                self.readback_level(a, level_params, depth + 1)?,
            ))),
            LevelView::Max(a, b) => Ok(ReadbackLevel::Max(
                Box::new(self.readback_level(a, level_params, depth + 1)?),
                Box::new(self.readback_level(b, level_params, depth + 1)?),
            )),
            LevelView::IMax(a, b) => Ok(ReadbackLevel::IMax(
                Box::new(self.readback_level(a, level_params, depth + 1)?),
                Box::new(self.readback_level(b, level_params, depth + 1)?),
            )),
            LevelView::Param(p) => {
                if p >= 1 && (p as usize) <= level_params.len() {
                    Ok(ReadbackLevel::Param(level_params[(p - 1) as usize]))
                } else {
                    Ok(ReadbackLevel::Param(NameId(p)))
                }
            }
        }
    }

    #[cold]
    fn readback_binder_meta(&self, v: V) -> (NameId, BinderInfo) {
        let src = self.h.memo[v as usize].src;
        if src != u32::MAX {
            if let Some(hot) = self.p.arena.expr_hot.get(src as usize) {
                if matches!(hot.tag, ExprTag::Lam | ExprTag::ForallE) {
                    if let Some(b) = self.p.arena.cold_binders.get(hot.c as usize) {
                        return (b.name, b.info);
                    }
                }
            }
        }
        (NameId::ANONYMOUS, BinderInfo::Default)
    }

    #[cold]
    fn readback_val_inner(
        &mut self,
        v: V,
        level_params: &[NameId],
        local_to_fvar: &Map<u32, FVarId>,
        binders: &mut Vec<u32>,
        depth: u32,
    ) -> R<ReadbackExpr> {
        if depth >= MAX_SEMANTIC_DEPTH {
            return Err(V2Error::declined("readback depth limit exceeded"));
        }
        match self.node(v) {
            Val::Sort(u) => Ok(ReadbackExpr::Sort(self.readback_level(u, level_params, 0)?)),
            Val::Local(id, _) => {
                if let Some(pos) = binders.iter().rposition(|&b| b == id) {
                    let bvar = (binders.len() - 1 - pos) as u32;
                    return Ok(ReadbackExpr::BVar(bvar));
                }
                if let Some(&fvar) = local_to_fvar.get(&id) {
                    return Ok(ReadbackExpr::FVar(fvar));
                }
                Err(V2Error::invalid(
                    "INTERNAL_READBACK",
                    "unbound local encountered during value readback",
                ))
            }
            Val::Const(n, us) => {
                let raw_us = self.h.levels.lists.get(us).to_vec();
                let mut levels = Vec::with_capacity(raw_us.len());
                for u in raw_us {
                    levels.push(self.readback_level(u, level_params, 0)?);
                }
                Ok(ReadbackExpr::Const(NameId(n), levels))
            }
            Val::App(f, ..) => {
                let args = self.args(v);
                let mut acc =
                    self.readback_val_inner(f, level_params, local_to_fvar, binders, depth + 1)?;
                for &arg in args.iter() {
                    let arg_e = self.readback_val_inner(
                        arg,
                        level_params,
                        local_to_fvar,
                        binders,
                        depth + 1,
                    )?;
                    acc = ReadbackExpr::App(Box::new(acc), Box::new(arg_e));
                }
                Ok(acc)
            }
            Val::Lam(dom, scope) => {
                let (name, info) = self.readback_binder_meta(v);
                let dom_e =
                    self.readback_val_inner(dom, level_params, local_to_fvar, binders, depth + 1)?;
                let x = self.local(dom);
                let Val::Local(x_id, _) = self.node(x) else {
                    unreachable!("local returns Val::Local")
                };
                let body_v = self.inst(scope, x)?;
                binders.push(x_id);
                let body_e = self.readback_val_inner(
                    body_v,
                    level_params,
                    local_to_fvar,
                    binders,
                    depth + 1,
                );
                binders.pop();
                Ok(ReadbackExpr::Lam {
                    name,
                    info,
                    dom: Box::new(dom_e),
                    body: Box::new(body_e?),
                })
            }
            Val::Pi(dom, scope) => {
                let (name, info) = self.readback_binder_meta(v);
                let dom_e =
                    self.readback_val_inner(dom, level_params, local_to_fvar, binders, depth + 1)?;
                let x = self.local(dom);
                let Val::Local(x_id, _) = self.node(x) else {
                    unreachable!("local returns Val::Local")
                };
                let body_v = self.inst(scope, x)?;
                binders.push(x_id);
                let body_e = self.readback_val_inner(
                    body_v,
                    level_params,
                    local_to_fvar,
                    binders,
                    depth + 1,
                );
                binders.pop();
                Ok(ReadbackExpr::ForallE {
                    name,
                    info,
                    dom: Box::new(dom_e),
                    body: Box::new(body_e?),
                })
            }
            // `Val::Let` in `kernel_v2` has already substituted its binding into `body`.
            Val::Let(_, _, body) => {
                self.readback_val_inner(body, level_params, local_to_fvar, binders, depth + 1)
            }
            Val::Proj(n, idx, x) => {
                let inner =
                    self.readback_val_inner(x, level_params, local_to_fvar, binders, depth + 1)?;
                Ok(ReadbackExpr::Proj(NameId(n), idx, Box::new(inner)))
            }
            Val::Small(k) => Ok(ReadbackExpr::LitNatU64(k)),
            Val::Big(i) => Ok(ReadbackExpr::LitNatBig(self.big(i).clone())),
            Val::Str(i) => Ok(ReadbackExpr::LitStr(self.p.strings[i as usize].to_string())),
        }
    }
}

/// Owned cold-path universe level tree produced by `Check::readback_val`.
#[derive(Clone, Debug)]
pub(crate) enum ReadbackLevel {
    Zero,
    Succ(Box<ReadbackLevel>),
    Max(Box<ReadbackLevel>, Box<ReadbackLevel>),
    IMax(Box<ReadbackLevel>, Box<ReadbackLevel>),
    Param(NameId),
}

impl ReadbackLevel {
    #[cold]
    pub(crate) fn intern_into(&self, arena: &mut GlobalArena) -> LevelId {
        match self {
            Self::Zero => LevelId::ZERO,
            Self::Succ(a) => {
                let a = a.intern_into(arena);
                arena.intern_level(LevelNode::Succ(a))
            }
            Self::Max(a, b) => {
                let a = a.intern_into(arena);
                let b = b.intern_into(arena);
                arena.intern_level(LevelNode::Max(a, b))
            }
            Self::IMax(a, b) => {
                let a = a.intern_into(arena);
                let b = b.intern_into(arena);
                arena.intern_level(LevelNode::IMax(a, b))
            }
            Self::Param(n) => arena.intern_level(LevelNode::Param(*n)),
        }
    }
}

/// Owned cold-path expression tree produced by `Check::readback_val` so it can be
/// interned back into `GlobalArena` without holding an immutable borrow on the arena.
#[derive(Clone, Debug)]
pub(crate) enum ReadbackExpr {
    BVar(u32),
    Sort(ReadbackLevel),
    Const(NameId, Vec<ReadbackLevel>),
    App(Box<ReadbackExpr>, Box<ReadbackExpr>),
    Lam {
        name: NameId,
        info: BinderInfo,
        dom: Box<ReadbackExpr>,
        body: Box<ReadbackExpr>,
    },
    ForallE {
        name: NameId,
        info: BinderInfo,
        dom: Box<ReadbackExpr>,
        body: Box<ReadbackExpr>,
    },
    LitNatU64(u64),
    LitNatBig(BigUint),
    LitStr(String),
    Proj(NameId, u32, Box<ReadbackExpr>),
    FVar(FVarId),
}

impl ReadbackExpr {
    #[cold]
    pub(crate) fn intern_into(&self, arena: &mut GlobalArena) -> ExprId {
        let uninterned = arena.is_uninterned_exprs();
        match self {
            Self::BVar(i) => {
                if uninterned {
                    arena.push_uninterned_bvar(*i)
                } else {
                    arena.intern_bvar(*i)
                }
            }
            Self::Sort(u) => {
                let lv = u.intern_into(arena);
                if uninterned {
                    arena.push_uninterned_sort(lv)
                } else {
                    arena.intern_sort(lv)
                }
            }
            Self::Const(name, us) => {
                let levels: Vec<LevelId> = us.iter().map(|u| u.intern_into(arena)).collect();
                if uninterned {
                    arena.push_uninterned_const(*name, &levels)
                } else {
                    arena.intern_const(*name, &levels)
                }
            }
            Self::App(f, a) => {
                let f = f.intern_into(arena);
                let a = a.intern_into(arena);
                if uninterned {
                    arena.push_uninterned_app(f, a)
                } else {
                    arena.intern_app(f, a)
                }
            }
            Self::Lam {
                name,
                info,
                dom,
                body,
            } => {
                let dom = dom.intern_into(arena);
                let body = body.intern_into(arena);
                if uninterned {
                    arena.push_uninterned_lam(*name, dom, body, *info)
                } else {
                    arena.intern_lam(*name, dom, body, *info)
                }
            }
            Self::ForallE {
                name,
                info,
                dom,
                body,
            } => {
                let dom = dom.intern_into(arena);
                let body = body.intern_into(arena);
                if uninterned {
                    arena.push_uninterned_forall(*name, dom, body, *info)
                } else {
                    arena.intern_forall(*name, dom, body, *info)
                }
            }
            Self::LitNatU64(k) => {
                if uninterned {
                    arena.push_uninterned_nat_u64(*k)
                } else {
                    arena.intern_nat_u64(*k)
                }
            }
            Self::LitNatBig(big) => {
                if uninterned {
                    arena.push_uninterned_nat_big(big)
                } else {
                    arena.intern_nat_big(big)
                }
            }
            Self::LitStr(s) => {
                if uninterned {
                    arena.push_uninterned_str(s)
                } else {
                    arena.intern_str(s)
                }
            }
            Self::Proj(name, idx, inner) => {
                let inner = inner.intern_into(arena);
                if uninterned {
                    arena.push_uninterned_proj(*name, *idx, inner)
                } else {
                    arena.intern_proj(*name, *idx, inner)
                }
            }
            Self::FVar(id) => {
                if uninterned {
                    arena.push_uninterned_fvar(*id)
                } else {
                    arena.intern_fvar(*id)
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        CheckPolicy, NATIVE_DEPTH_LIMIT,
        compute::SharedNaturals,
        nat::Primitives,
        source::OwnedProgram,
        types::FVarId,
    };
    use num_bigint::BigUint;

    #[test]
    fn describe_recovers_outer_binder_from_memo_src_on_recursive_and_iter_eval() {
        let mut a = GlobalArena::new();
        let outer_name = a.intern_name_str(NameId::ANONYMOUS, "alpha");
        let inner_name = a.intern_name_str(NameId::ANONYMOUS, "beta");
        let prop = a.intern_sort(LevelId::ZERO);
        let b0 = a.intern_bvar(0);
        // Inner binder: `(beta : Prop) => #0` (Default)
        let inner_lam = a.intern_lam(inner_name, prop, b0, BinderInfo::Default);
        // Outer binder: `{alpha : Prop} => inner_lam` (Implicit!)
        // Under the old `scope.0` bug, `describe(outer_lam)` read `inner_lam`'s binder (`beta`, Default)!
        let outer_lam = a.intern_lam(outer_name, prop, inner_lam, BinderInfo::Implicit);

        let inner_pi = a.intern_forall(inner_name, prop, b0, BinderInfo::InstImplicit);
        let outer_pi = a.intern_forall(outer_name, prop, inner_pi, BinderInfo::StrictImplicit);

        a.finalize_readonly();
        let owned = OwnedProgram::from_arena(&a, CheckPolicy::StrictArena, 1).unwrap();
        let view = owned.view(&a);
        let prim = Primitives::new(&view);
        let nats = SharedNaturals::default();

        // 1. Recursive eval path
        let mut c = Check::new(&view, prim.clone(), &nats);
        let v_lam = c.eval(outer_lam.0, 0).unwrap();
        let v_pi = c.eval(outer_pi.0, 0).unwrap();
        assert_eq!(c.describe(v_lam, 4), "fun {alpha : Prop} => ...");
        assert_eq!(c.describe(v_pi, 4), "∀ ⦃alpha : Prop⦄, ...");
        assert_eq!(
            c.pretty_val(v_lam, 6),
            "fun {alpha : Prop} => fun (beta : Prop) => beta"
        );
        assert_eq!(
            c.pretty_val(v_pi, 6),
            "∀ ⦃alpha : Prop⦄, ∀ [beta : Prop], beta"
        );

        // 2. Iterative `eval_iter` fallback path (force `depth = NATIVE_DEPTH_LIMIT`)
        let mut c_iter = Check::new(&view, prim, &nats);
        c_iter.depth = NATIVE_DEPTH_LIMIT;
        let v_lam_iter = c_iter.eval(outer_lam.0, 0).unwrap();
        let v_pi_iter = c_iter.eval(outer_pi.0, 0).unwrap();
        assert_eq!(c_iter.describe(v_lam_iter, 4), "fun {alpha : Prop} => ...");
        assert_eq!(c_iter.describe(v_pi_iter, 4), "∀ ⦃alpha : Prop⦄, ...");
    }

    #[test]
    fn pretty_printer_formats_telescopes_arrows_lets_sorts_literals_and_proj() {
        let mut a = GlobalArena::new();
        let u_name = a.intern_name_str(NameId::ANONYMOUS, "u");
        let v_name = a.intern_name_str(NameId::ANONYMOUS, "v");
        let x_name = a.intern_name_str(NameId::ANONYMOUS, "x");
        let y_name = a.intern_name_str(NameId::ANONYMOUS, "y");
        let f_name = a.intern_name_str(NameId::ANONYMOUS, "f");
        let prod_name = a.intern_name_str(NameId::ANONYMOUS, "Prod");

        let u = a.intern_level(LevelNode::Param(u_name));
        let v = a.intern_level(LevelNode::Param(v_name));
        let l1 = a.intern_level(LevelNode::Succ(LevelId::ZERO));
        let succ_u = a.intern_level(LevelNode::Succ(u));
        let max_uv = a.intern_level(LevelNode::Max(u, v));

        let prop = a.intern_sort(LevelId::ZERO);
        let type0 = a.intern_sort(l1);
        let type_u = a.intern_sort(succ_u);
        let sort_max = a.intern_sort(max_uv);

        assert_eq!(pretty_print_expr(&a, prop, 8), "Prop");
        assert_eq!(pretty_print_expr(&a, type0, 8), "Type");
        assert_eq!(pretty_print_expr(&a, type_u, 8), "Type u");
        assert_eq!(pretty_print_expr(&a, sort_max, 8), "Sort (max u v)");

        // Telescope `fun (x : Prop) {y : Type} => x`
        let b1 = a.intern_bvar(1);
        let inner = a.intern_lam(y_name, type0, b1, BinderInfo::Implicit);
        let outer = a.intern_lam(x_name, prop, inner, BinderInfo::Default);
        assert_eq!(
            pretty_print_expr(&a, outer, 16),
            "fun (x : Prop) {y : Type} => x"
        );

        // Non-dependent arrow `(Prop → Type) → Prop`
        let arr1 = a.intern_forall(NameId::ANONYMOUS, prop, type0, BinderInfo::Default);
        let arr2 = a.intern_forall(NameId::ANONYMOUS, arr1, prop, BinderInfo::Default);
        assert_eq!(pretty_print_expr(&a, arr2, 16), "(Prop → Type) → Prop");

        // Dependent forall with InstImplicit anonymous binder: `∀ {x : Type} [Prop], x`
        let b1_for_pi = a.intern_bvar(1);
        let inst_pi =
            a.intern_forall(NameId::ANONYMOUS, prop, b1_for_pi, BinderInfo::InstImplicit);
        let dep_pi = a.intern_forall(x_name, type0, inst_pi, BinderInfo::Implicit);
        assert_eq!(pretty_print_expr(&a, dep_pi, 16), "∀ {x : Type} [Prop], x");

        // Let, App, Const with levels, Proj, Nat (small + big), Str, MData, FVar
        let f_const = a.intern_const(f_name, &[u]);
        let n42 = a.intern_nat_u64(42);
        let big = a.intern_nat_big(&BigUint::from(1u128 << 100));
        let s_hi = a.intern_str("hi");
        let app1 = a.intern_app(f_const, n42);
        let app2 = a.intern_app(app1, s_hi);
        let mdata = a.intern_mdata(app2);
        assert_eq!(pretty_print_expr(&a, mdata, 16), "f.{u} 42 \"hi\"");
        assert_eq!(
            pretty_print_expr(&a, big, 8),
            "1267650600228229401496703205376"
        );

        let fv = a.intern_fvar(FVarId(7));
        let proj = a.intern_proj(prod_name, 0, fv);
        assert_eq!(pretty_print_expr(&a, proj, 8), "Prod.0 _f7");

        let b0 = a.intern_bvar(0);
        let let_e = a.intern_let(NameId::ANONYMOUS, type0, prop, b0, false);
        assert_eq!(
            pretty_print_expr(&a, let_e, 16),
            "let _let0 : Type := Prop; _let0"
        );

        // Depth cap produces ellipsis cleanly.
        assert_eq!(pretty_print_expr(&a, outer, 0), "...");
    }
}
