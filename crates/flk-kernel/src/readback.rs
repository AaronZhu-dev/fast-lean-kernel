//! Cold-path diagnostic formatting for `kernel_v2`.
//!
//! Reads cold metadata (`GlobalArena::names`, `GlobalArena::cold_binders`,
//! `GlobalArena::expr_hot`) ONLY when constructing error messages or trace
//! output. Never called on the hot type-checking or reduction path.

use super::{Check, Val, ABS, V};
use crate::arena::intern::GlobalArena;
use crate::types::{BinderInfo, ExprTag, NameId, NameNode};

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

/// Format a cold binder annotation for a source expression if available.
fn cold_binder_prefix(arena: &GlobalArena, src_expr_id: u32) -> Option<(String, &'static str, &'static str)> {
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
    let (open, close) = match binder.info {
        BinderInfo::Default => ("(", ")"),
        BinderInfo::Implicit => ("{", "}"),
        BinderInfo::StrictImplicit => ("⦃", "⦄"),
        BinderInfo::InstImplicit => ("[", "]"),
    };
    Some((name, open, close))
}

impl Check<'_> {
    /// Human-readable cold-path description of a `Val` using preserved cold
    /// `GlobalArena` names and binder annotations.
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
            Val::Lam(dom, scope) => {
                let dom_str = self.describe(dom, depth - 1);
                if (scope.0 & ABS) == 0 {
                    if let Some((bname, open, close)) =
                        cold_binder_prefix(self.p.arena, scope.0)
                    {
                        return format!("fun {open}{bname} : {dom_str}{close} => ...");
                    }
                }
                format!("fun (_ : {dom_str}) => ...")
            }
            Val::Pi(dom, scope) => {
                let dom_str = self.describe(dom, depth - 1);
                if (scope.0 & ABS) == 0 {
                    if let Some((bname, open, close)) =
                        cold_binder_prefix(self.p.arena, scope.0)
                    {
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
}
