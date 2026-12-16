//! Weak-head normalization (`core`, `whnf`, `delta`, `iota`, `Quot`) in the `Val` domain.
//!
//! All reduction results are memoized directly into the flat parallel `Heap::memo[v]`
//! array (`core`, `wh`, `delta`) with zero hash lookups.

use super::nat::NatStep;
use super::source::{DeclEntry, DeclKind, List, Name, RecEntry, RecRuleEntry, E, TAG_LAM};
use super::{Check, Env, SmallArgs, V2Error, Val, ABS, MAX_SEMANTIC_DEPTH, NATIVE_DEPTH_LIMIT, R, V};
use crate::types::QuotKind;

enum CoreStep {
    Done(V),
    Continue(V),
}

impl Check<'_> {
    /// Apply a checked source expression body directly to `args`, peeling raw
    /// source `Lam` binders with `extend` and avoiding intermediate closure allocation.
    pub(crate) fn apply_source(&mut self, mut e: E, mut env: Env, args: &[V]) -> R<V> {
        let mut i = 0usize;
        while i < args.len() {
            let raw = self.p.expr(e);
            if raw.tag() != TAG_LAM {
                break;
            }
            env = self.extend(env, args[i], raw.b());
            e = raw.b();
            i += 1;
        }
        let body = self.eval(e, env)?;
        Ok(self.apps(body, &args[i..]))
    }

    fn apply_rule(
        &mut self,
        rule: RecRuleEntry,
        us: List,
        d: DeclEntry,
        prefix: &[V],
        fields: &[V],
        tail: &[V],
    ) -> R<CoreStep> {
        let mut env = self.root(d.params, us);
        let mut rhs = rule.rhs;
        for &arg in prefix.iter().chain(fields) {
            let raw = self.p.expr(rhs);
            if raw.tag() != TAG_LAM {
                return Err(V2Error::invalid(
                    "BAD_REC_RULE",
                    "unabstracted recursor equation",
                ));
            }
            env = self.extend(env, arg, raw.b());
            rhs = raw.b();
        }
        let result = self.apply_source(rhs, env, tail)?;
        Ok(CoreStep::Continue(result))
    }

    /// Weak-head reduction without delta unfolding (`beta`, `zeta`, `proj`, `iota`, `quot`).
    /// Tail-peels `Let`, `Proj`, `beta`, `iota`, and `Quot` chains iteratively in O(1) OS stack.
    pub(crate) fn core(&mut self, root: V) -> R<V> {
        let cached = self.h.memo[root as usize].core;
        if cached != 0 {
            return Ok(cached);
        }
        if self.depth >= NATIVE_DEPTH_LIMIT {
            return self.whnf_core_iter(root, false);
        }
        self.start()?;
        let mut t = root;
        let v = loop {
            let c = self.h.memo[t as usize].core;
            if c != 0 {
                break c;
            }
            match self.node(t) {
                Val::Let(_, _, b) => {
                    self.steps += 1;
                    if self.steps >= self.budget {
                        self.depth -= 1;
                        return Err(V2Error::BudgetExhausted);
                    }
                    t = b;
                    continue;
                }
                Val::Proj(_, i, x) => {
                    let a = self.whnf(x)?;
                    let a = self.expand_literal(a)?;
                    match self.node(self.head(a)) {
                        Val::Const(k, _) => {
                            if let Some(ctor) = self.p.ctor(k) {
                                let args = self.args(a);
                                let Some(&field) = args.get((ctor.params + i) as usize) else {
                                    self.depth -= 1;
                                    return Err(V2Error::invalid(
                                        "PROJ_MISSING_FIELD",
                                        "constructor field missing",
                                    ));
                                };
                                self.steps += 1;
                                if self.steps >= self.budget {
                                    self.depth -= 1;
                                    return Err(V2Error::BudgetExhausted);
                                }
                                t = field;
                                continue;
                            }
                            break t;
                        }
                        Val::Sort(_)
                        | Val::Local(..)
                        | Val::App(..)
                        | Val::Pi(..)
                        | Val::Lam(..)
                        | Val::Let(..)
                        | Val::Proj(..)
                        | Val::Small(_)
                        | Val::Big(_)
                        | Val::Str(_) => break t,
                    }
                }
                Val::App(..) => match self.reduce_app(t)? {
                    CoreStep::Done(res) => break res,
                    CoreStep::Continue(next) => {
                        self.steps += 1;
                        if self.steps >= self.budget {
                            self.depth -= 1;
                            return Err(V2Error::BudgetExhausted);
                        }
                        t = next;
                        continue;
                    }
                },
                Val::Sort(_)
                | Val::Local(..)
                | Val::Const(..)
                | Val::Pi(..)
                | Val::Lam(..)
                | Val::Small(_)
                | Val::Big(_)
                | Val::Str(_) => break t,
            }
        };
        self.depth -= 1;
        self.h.memo[root as usize].core = v;
        if t != root && self.h.memo[t as usize].core == 0 {
            self.h.memo[t as usize].core = v;
        }
        Ok(v)
    }

    fn reduce_app(&mut self, t: V) -> R<CoreStep> {
        let head = self.head(t);
        match self.node(head) {
            Val::Const(n, args) => {
                let d = self.decl(n)?;
                match d.kind {
                    DeclKind::Rec(i) => self.iota(t, d, &self.p.recs[i as usize], args),
                    DeclKind::Quot(qk @ (QuotKind::Lift | QuotKind::Ind)) => {
                        let xs = self.args(t);
                        let pos = if qk == QuotKind::Lift { 5 } else { 4 };
                        if xs.len() <= pos {
                            return Ok(CoreStep::Done(t));
                        }
                        let q = self.whnf(xs[pos])?;
                        if let Val::Const(name, _) = self.node(self.head(q)) {
                            if matches!(self.decl(name)?.kind, DeclKind::Quot(QuotKind::Ctor)) {
                                if let [_, _, a] = *self.slice(q) {
                                    let f = self.app(xs[3], a);
                                    let r = self.apps(f, &xs[pos + 1..]);
                                    return Ok(CoreStep::Continue(r));
                                }
                            }
                        }
                        Ok(CoreStep::Done(t))
                    }
                    DeclKind::Axiom
                    | DeclKind::Def { .. }
                    | DeclKind::Thm(_)
                    | DeclKind::Opaque(_)
                    | DeclKind::Quot(QuotKind::Type | QuotKind::Ctor)
                    | DeclKind::Ind(_)
                    | DeclKind::Ctor(_) => Ok(CoreStep::Done(t)),
                }
            }
            Val::Lam(..) | Val::Let(..) | Val::Proj(..) => {
                let xs = self.args(t);
                let mut f = head;
                for (i, &x) in xs.iter().enumerate() {
                    f = self.core(f)?;
                    match self.node(f) {
                        Val::Lam(_, s) if (s.0 & ABS) == 0 => {
                            let env = self.extend(s.1, x, s.0);
                            let y = self.apply_source(s.0, env, &xs[i + 1..])?;
                            return Ok(CoreStep::Continue(y));
                        }
                        Val::Lam(_, s) => f = self.inst(s, x)?,
                        Val::Sort(_)
                        | Val::Local(..)
                        | Val::Const(..)
                        | Val::App(..)
                        | Val::Pi(..)
                        | Val::Let(..)
                        | Val::Proj(..)
                        | Val::Small(_)
                        | Val::Big(_)
                        | Val::Str(_) => {
                            let r = self.apps(f, &xs[i..]);
                            if r == t {
                                return Ok(CoreStep::Done(t));
                            }
                            return Ok(CoreStep::Continue(r));
                        }
                    }
                }
                Ok(CoreStep::Continue(f))
            }
            Val::Sort(_)
            | Val::Local(..)
            | Val::App(..)
            | Val::Pi(..)
            | Val::Small(_)
            | Val::Big(_)
            | Val::Str(_) => Ok(CoreStep::Done(t)),
        }
    }

    /// Returns `(ctor_name, num_fields)` iff `n` is a non-recursive, unindexed
    /// single-constructor inductive structure eligible for structure-eta.
    #[inline]
    pub(crate) fn structure(&self, n: Name) -> Option<(Name, u32)> {
        let info = self.p.ind(n)?;
        if info.all.len() != 1
            || info.nested != 0
            || info.rec
            || info.indices != 0
            || info.ctors.len() != 1
        {
            return None;
        }
        let ctor = info.ctors[0];
        Some((ctor, self.p.ctor(ctor)?.fields))
    }

    fn iota(&mut self, t: V, d: DeclEntry, r: &RecEntry, us: List) -> R<CoreStep> {
        let xs = self.args(t);
        let pos = r.major();
        if pos >= xs.len() {
            return Ok(CoreStep::Done(t));
        }
        let item = xs[pos];

        // Fast structure-eta shortcut for non-Prop non-recursive structures:
        // avoids normalizing `major` when its family syntactically lives in `Type`.
        if let [rule] = r.rules.as_ref() {
            let already_ctor =
                matches!(self.node(self.head(item)), Val::Const(k, _) if k == rule.ctor);
            if !r.k && !already_ctor {
                if let Some(c) = self.p.ctor(rule.ctor) {
                    if self.structure(c.induct).is_some() {
                        if let Some(fam) = self.p.get(c.induct) {
                            if self.p.returns_type(fam.ty) && d.group == fam.group {
                                let mut fields = SmallArgs::new();
                                for i in 0..rule.fields {
                                    fields.push(self.v(Val::Proj(c.induct, i, item)));
                                }
                                return self.apply_rule(
                                    *rule,
                                    us,
                                    d,
                                    &xs[..pos],
                                    &fields,
                                    &xs[pos + 1..],
                                );
                            }
                        }
                    }
                }
            }
        }

        // For K-reduction, inspect the major's type before forcing the proof term.
        let mut major = if r.k {
            item
        } else {
            let m = self.whnf(item)?;
            self.expand_literal(m)?
        };

        if r.rules.len() == 1
            && (r.k
                || !matches!(
                    self.node(self.head(major)),
                    Val::Const(n, _) if self.p.ctor(n).is_some()
                ))
        {
            let name = r.rules[0].ctor;
            let info = self
                .p
                .ctor(name)
                .ok_or_else(|| V2Error::invalid("BAD_REC_CTOR", "recursor for non-constructor"))?;
            let ind = info.induct;
            if r.k || self.structure(ind).is_some() {
                let ty = self.known_type(item)?;
                let ty = self.whnf(ty)?;
                if let Val::Const(owner, ls) = self.node(self.head(ty)) {
                    if owner == ind {
                        let args = self.args(ty);
                        let ctor = self.v(Val::Const(name, ls));
                        let Some(params) = args.get(..info.params as usize) else {
                            return Err(V2Error::invalid(
                                "UNSATURATED_MAJOR",
                                "unsaturated major premise type",
                            ));
                        };
                        let mut c = self.apps(ctor, params);
                        if r.k {
                            let ct = self.known_type(c)?;
                            if self.eq(ct, ty)? {
                                major = c;
                            }
                        } else if !self.prop(ty)? {
                            for i in 0..info.fields {
                                let p = self.v(Val::Proj(ind, i, major));
                                c = self.app(c, p);
                            }
                            major = c;
                        }
                    }
                }
            }
        }

        if r.k && major == item {
            major = self.whnf(item)?;
        }

        let Val::Const(k, _) = self.node(self.head(major)) else {
            return Ok(CoreStep::Done(t));
        };
        let Some(&rule) = r.rules.iter().find(|rule| rule.ctor == k) else {
            return Ok(CoreStep::Done(t));
        };
        let fields = self.args(major);
        let Some(start) = fields.len().checked_sub(rule.fields as usize) else {
            return Ok(CoreStep::Done(t));
        };
        self.apply_rule(
            rule,
            us,
            d,
            &xs[..pos - r.indices as usize],
            &fields[start..],
            &xs[pos + 1..],
        )
    }

    #[inline(always)]
    pub(crate) fn delta_height(&self, t: V) -> Option<u32> {
        let Val::Const(n, _) = self.node(self.head(t)) else {
            return None;
        };
        let d = self.p.get(n)?;
        match d.kind {
            DeclKind::Def { height, .. } => Some(height),
            DeclKind::Thm(_) => Some(0),
            DeclKind::Axiom
            | DeclKind::Opaque(_)
            | DeclKind::Quot(_)
            | DeclKind::Ind(_)
            | DeclKind::Ctor(_)
            | DeclKind::Rec(_) => None,
        }
    }

    pub(crate) fn delta(&mut self, t: V) -> R<V> {
        let cached = self.h.memo[t as usize].delta;
        if cached != 0 {
            return Ok(cached);
        }
        let Val::Const(n, us) = self.node(self.head(t)) else {
            return Ok(t);
        };
        let d = self.decl(n)?;
        match d.kind {
            DeclKind::Def { rhs, .. } | DeclKind::Thm(rhs) => {
                let root = self.root(d.params, us);
                let args = self.args(t);
                let r = self.apply_source(rhs, root, &args)?;
                self.h.memo[t as usize].delta = r;
                Ok(r)
            }
            DeclKind::Axiom
            | DeclKind::Opaque(_)
            | DeclKind::Quot(_)
            | DeclKind::Ind(_)
            | DeclKind::Ctor(_)
            | DeclKind::Rec(_) => Ok(t),
        }
    }

    /// Full weak-head normal form (`core` + native `Nat` + `delta`), with Brent cycle detection.
    pub(crate) fn whnf(&mut self, t: V) -> R<V> {
        let cached = self.h.memo[t as usize].wh;
        if cached != 0 {
            return Ok(cached);
        }
        if self.depth >= NATIVE_DEPTH_LIMIT {
            return self.whnf_core_iter(t, true);
        }
        self.start()?;
        let mut v = self.core(t)?;
        let mut anchor = v;
        let mut steps = 0u64;
        loop {
            let prev = self.h.memo[v as usize].wh;
            if prev != 0 {
                v = prev;
                break;
            }
            match self.reduce_nat(v)? {
                NatStep::Reduced(n) => {
                    v = n;
                    break;
                }
                NatStep::DeferDelta => {
                    break;
                }
                NatStep::Fallback => {}
            }
            let next = self.delta(v)?;
            if next == v {
                break;
            }
            v = self.core(next)?;
            if v == anchor {
                break;
            }
            steps += 1;
            if steps.is_power_of_two() {
                anchor = v;
            }
        }
        self.depth -= 1;
        self.h.memo[t as usize].wh = v;
        Ok(v)
    }

    /// Heap-backed iterative `whnf` / `core` engine triggered when `self.depth >= NATIVE_DEPTH_LIMIT`.
    /// Eliminates all native stack recursion across `Proj -> whnf`, `iota -> whnf`, `Quot -> whnf`,
    /// `reduce_app -> core`, and `whnf -> delta -> core`, guaranteeing O(1) OS stack up to
    /// `MAX_SEMANTIC_DEPTH`.
    #[cold]
    fn whnf_core_iter(&mut self, root: V, full_whnf: bool) -> R<V> {
        enum Frame {
            CoreFinish {
                orig: V,
                last_t: V,
            },
            WhnfAfterInitCore {
                orig: V,
            },
            WhnfAfterStepCore {
                orig: V,
                anchor: V,
                steps: u64,
            },
            Proj {
                t: V,
                field_idx: u32,
            },
            Quot {
                t: V,
                f_arg: V,
                tail: SmallArgs,
            },
            AppHead {
                t: V,
                xs: SmallArgs,
                idx: usize,
            },
            IotaMajor {
                t: V,
                d: DeclEntry,
                rec_idx: u32,
                us: List,
                item: V,
                second_pass: bool,
            },
            IotaKType {
                t: V,
                d: DeclEntry,
                rec_idx: u32,
                us: List,
                item: V,
                major: V,
            },
        }

        enum Work {
            CoreStart(V),
            CoreStep(V),
            WhnfStart(V),
            WhnfLoop {
                orig: V,
                v: V,
                anchor: V,
                steps: u64,
            },
            Deliver(V),
        }

        let mut stack: Vec<Frame> = Vec::with_capacity(128);
        let mut work = if full_whnf {
            Work::WhnfStart(root)
        } else {
            Work::CoreStart(root)
        };

        loop {
            if stack.len() as u32 + self.depth >= MAX_SEMANTIC_DEPTH {
                return Err(V2Error::declined("checker recursion depth limit"));
            }
            self.steps += 1;
            if self.steps >= self.budget {
                return Err(V2Error::BudgetExhausted);
            }

            match work {
                Work::WhnfStart(t) => {
                    let cached = self.h.memo[t as usize].wh;
                    if cached != 0 {
                        work = Work::Deliver(cached);
                        continue;
                    }
                    stack.push(Frame::WhnfAfterInitCore { orig: t });
                    work = Work::CoreStart(t);
                }

                Work::WhnfLoop {
                    orig,
                    v,
                    anchor,
                    steps,
                } => {
                    let prev = self.h.memo[v as usize].wh;
                    if prev != 0 {
                        self.h.memo[orig as usize].wh = prev;
                        work = Work::Deliver(prev);
                        continue;
                    }
                    match self.reduce_nat(v)? {
                        NatStep::Reduced(n) => {
                            self.h.memo[orig as usize].wh = n;
                            work = Work::Deliver(n);
                            continue;
                        }
                        NatStep::DeferDelta => {
                            self.h.memo[orig as usize].wh = v;
                            work = Work::Deliver(v);
                            continue;
                        }
                        NatStep::Fallback => {}
                    }
                    let next = self.delta(v)?;
                    if next == v {
                        self.h.memo[orig as usize].wh = v;
                        work = Work::Deliver(v);
                        continue;
                    }
                    stack.push(Frame::WhnfAfterStepCore {
                        orig,
                        anchor,
                        steps,
                    });
                    work = Work::CoreStart(next);
                }

                Work::CoreStart(orig) => {
                    let cached = self.h.memo[orig as usize].core;
                    if cached != 0 {
                        work = Work::Deliver(cached);
                        continue;
                    }
                    stack.push(Frame::CoreFinish { orig, last_t: orig });
                    work = Work::CoreStep(orig);
                }

                Work::CoreStep(mut t) => {
                    // Peel Let / cached steps inline without pushing frames.
                    loop {
                        let c = self.h.memo[t as usize].core;
                        if c != 0 {
                            if let Some(Frame::CoreFinish { last_t, .. }) = stack.last_mut() {
                                *last_t = t;
                            }
                            work = Work::Deliver(c);
                            break;
                        }
                        match self.node(t) {
                            Val::Let(_, _, b) => {
                                self.steps += 1;
                                if self.steps >= self.budget {
                                    return Err(V2Error::BudgetExhausted);
                                }
                                t = b;
                                continue;
                            }
                            Val::Proj(_, i, x) => {
                                if let Some(Frame::CoreFinish { last_t, .. }) = stack.last_mut() {
                                    *last_t = t;
                                }
                                stack.push(Frame::Proj { t, field_idx: i });
                                work = Work::WhnfStart(x);
                                break;
                            }
                            Val::App(..) => {
                                if let Some(Frame::CoreFinish { last_t, .. }) = stack.last_mut() {
                                    *last_t = t;
                                }
                                let head = self.head(t);
                                match self.node(head) {
                                    Val::Const(n, args) => {
                                        let d = self.decl(n)?;
                                        match d.kind {
                                            DeclKind::Rec(ri) => {
                                                let xs = self.args(t);
                                                let r = &self.p.recs[ri as usize];
                                                let pos = r.major();
                                                if pos >= xs.len() {
                                                    work = Work::Deliver(t);
                                                    break;
                                                }
                                                let item = xs[pos];
                                                // Structure-eta fast path (matches `iota`).
                                                if let [rule] = r.rules.as_ref() {
                                                    let already_ctor = matches!(
                                                        self.node(self.head(item)),
                                                        Val::Const(k, _) if k == rule.ctor
                                                    );
                                                    if !r.k && !already_ctor {
                                                        if let Some(c) = self.p.ctor(rule.ctor) {
                                                            if self.structure(c.induct).is_some() {
                                                                if let Some(fam) = self.p.get(c.induct) {
                                                                    if self.p.returns_type(fam.ty)
                                                                        && d.group == fam.group
                                                                    {
                                                                        let mut fields = SmallArgs::new();
                                                                        for fi in 0..rule.fields {
                                                                            fields.push(self.v(Val::Proj(
                                                                                c.induct, fi, item,
                                                                            )));
                                                                        }
                                                                        let CoreStep::Continue(next) =
                                                                            self.apply_rule(
                                                                                *rule,
                                                                                args,
                                                                                d,
                                                                                &xs[..pos],
                                                                                &fields,
                                                                                &xs[pos + 1..],
                                                                            )?
                                                                        else {
                                                                            work = Work::Deliver(t);
                                                                            break;
                                                                        };
                                                                        t = next;
                                                                        continue;
                                                                    }
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                                if r.k && r.rules.len() == 1 {
                                                    // K-reduction inspects type first without forcing `item`.
                                                    let ty = self.known_type(item)?;
                                                    stack.push(Frame::IotaKType {
                                                        t,
                                                        d,
                                                        rec_idx: ri,
                                                        us: args,
                                                        item,
                                                        major: item,
                                                    });
                                                    work = Work::WhnfStart(ty);
                                                    break;
                                                }
                                                stack.push(Frame::IotaMajor {
                                                    t,
                                                    d,
                                                    rec_idx: ri,
                                                    us: args,
                                                    item,
                                                    second_pass: false,
                                                });
                                                work = Work::WhnfStart(item);
                                                break;
                                            }
                                            DeclKind::Quot(qk @ (QuotKind::Lift | QuotKind::Ind)) => {
                                                let xs = self.args(t);
                                                let pos = if qk == QuotKind::Lift { 5 } else { 4 };
                                                if xs.len() <= pos {
                                                    work = Work::Deliver(t);
                                                    break;
                                                }
                                                let f_arg = xs[3];
                                                let q_arg = xs[pos];
                                                let tail = SmallArgs::from_slice(&xs[pos + 1..]);
                                                stack.push(Frame::Quot { t, f_arg, tail });
                                                work = Work::WhnfStart(q_arg);
                                                break;
                                            }
                                            DeclKind::Axiom
                                            | DeclKind::Def { .. }
                                            | DeclKind::Thm(_)
                                            | DeclKind::Opaque(_)
                                            | DeclKind::Quot(QuotKind::Type | QuotKind::Ctor)
                                            | DeclKind::Ind(_)
                                            | DeclKind::Ctor(_) => {
                                                work = Work::Deliver(t);
                                                break;
                                            }
                                        }
                                    }
                                    Val::Lam(..) | Val::Let(..) | Val::Proj(..) => {
                                        let xs = self.args(t);
                                        if xs.is_empty() {
                                            t = head;
                                            continue;
                                        }
                                        stack.push(Frame::AppHead { t, xs, idx: 0 });
                                        work = Work::CoreStart(head);
                                        break;
                                    }
                                    Val::Sort(_)
                                    | Val::Local(..)
                                    | Val::App(..)
                                    | Val::Pi(..)
                                    | Val::Small(_)
                                    | Val::Big(_)
                                    | Val::Str(_) => {
                                        work = Work::Deliver(t);
                                        break;
                                    }
                                }
                            }
                            Val::Sort(_)
                            | Val::Local(..)
                            | Val::Const(..)
                            | Val::Pi(..)
                            | Val::Lam(..)
                            | Val::Small(_)
                            | Val::Big(_)
                            | Val::Str(_) => {
                                if let Some(Frame::CoreFinish { last_t, .. }) = stack.last_mut() {
                                    *last_t = t;
                                }
                                work = Work::Deliver(t);
                                break;
                            }
                        }
                    }
                }

                Work::Deliver(res) => {
                    let Some(frame) = stack.pop() else {
                        return Ok(res);
                    };
                    match frame {
                        Frame::CoreFinish { orig, last_t } => {
                            self.h.memo[orig as usize].core = res;
                            if last_t != orig && self.h.memo[last_t as usize].core == 0 {
                                self.h.memo[last_t as usize].core = res;
                            }
                            work = Work::Deliver(res);
                        }
                        Frame::WhnfAfterInitCore { orig } => {
                            work = Work::WhnfLoop {
                                orig,
                                v: res,
                                anchor: res,
                                steps: 0,
                            };
                        }
                        Frame::WhnfAfterStepCore {
                            orig,
                            mut anchor,
                            mut steps,
                        } => {
                            if res == anchor {
                                self.h.memo[orig as usize].wh = res;
                                work = Work::Deliver(res);
                                continue;
                            }
                            steps += 1;
                            if steps.is_power_of_two() {
                                anchor = res;
                            }
                            work = Work::WhnfLoop {
                                orig,
                                v: res,
                                anchor,
                                steps,
                            };
                        }
                        Frame::Proj { t, field_idx } => {
                            let a = self.expand_literal(res)?;
                            match self.node(self.head(a)) {
                                Val::Const(k, _) => {
                                    if let Some(ctor) = self.p.ctor(k) {
                                        let args = self.args(a);
                                        let Some(&field) =
                                            args.get((ctor.params + field_idx) as usize)
                                        else {
                                            return Err(V2Error::invalid(
                                                "PROJ_MISSING_FIELD",
                                                "constructor field missing",
                                            ));
                                        };
                                        work = Work::CoreStep(field);
                                        continue;
                                    }
                                    work = Work::Deliver(t);
                                }
                                Val::Sort(_)
                                | Val::Local(..)
                                | Val::App(..)
                                | Val::Pi(..)
                                | Val::Lam(..)
                                | Val::Let(..)
                                | Val::Proj(..)
                                | Val::Small(_)
                                | Val::Big(_)
                                | Val::Str(_) => {
                                    work = Work::Deliver(t);
                                }
                            }
                        }
                        Frame::Quot { t, f_arg, tail } => {
                            if let Val::Const(name, _) = self.node(self.head(res)) {
                                if matches!(self.decl(name)?.kind, DeclKind::Quot(QuotKind::Ctor))
                                {
                                    if let [_, _, a] = *self.slice(res) {
                                        let f = self.app(f_arg, a);
                                        let next = self.apps(f, &tail);
                                        work = Work::CoreStep(next);
                                        continue;
                                    }
                                }
                            }
                            work = Work::Deliver(t);
                        }
                        Frame::AppHead { t, xs, idx } => match self.node(res) {
                            Val::Lam(_, s) if (s.0 & ABS) == 0 => {
                                let env = self.extend(s.1, xs[idx], s.0);
                                let next = self.apply_source(s.0, env, &xs[idx + 1..])?;
                                work = Work::CoreStep(next);
                            }
                            Val::Lam(_, s) => {
                                let f = self.inst(s, xs[idx])?;
                                if idx + 1 < xs.len() {
                                    stack.push(Frame::AppHead {
                                        t,
                                        xs,
                                        idx: idx + 1,
                                    });
                                    work = Work::CoreStart(f);
                                } else {
                                    work = Work::CoreStep(f);
                                }
                            }
                            Val::Sort(_)
                            | Val::Local(..)
                            | Val::Const(..)
                            | Val::App(..)
                            | Val::Pi(..)
                            | Val::Let(..)
                            | Val::Proj(..)
                            | Val::Small(_)
                            | Val::Big(_)
                            | Val::Str(_) => {
                                let r = self.apps(res, &xs[idx..]);
                                if r == t {
                                    work = Work::Deliver(t);
                                } else {
                                    work = Work::CoreStep(r);
                                }
                            }
                        },
                        Frame::IotaMajor {
                            t,
                            d,
                            rec_idx,
                            us,
                            item,
                            second_pass,
                        } => {
                            let major = if second_pass {
                                res
                            } else {
                                self.expand_literal(res)?
                            };
                            let r = &self.p.recs[rec_idx as usize];
                            if !second_pass
                                && r.rules.len() == 1
                                && !matches!(
                                    self.node(self.head(major)),
                                    Val::Const(n, _) if self.p.ctor(n).is_some()
                                )
                            {
                                let name = r.rules[0].ctor;
                                let ind = self
                                    .p
                                    .ctor(name)
                                    .ok_or_else(|| {
                                        V2Error::invalid("UNKNOWN_CTOR", "missing constructor")
                                    })?
                                    .induct;
                                if r.k || self.structure(ind).is_some() {
                                    let ty = self.known_type(item)?;
                                    stack.push(Frame::IotaKType {
                                        t,
                                        d,
                                        rec_idx,
                                        us,
                                        item,
                                        major,
                                    });
                                    work = Work::WhnfStart(ty);
                                    continue;
                                }
                            }
                            work = match self.iota_apply_major_iter(t, d, rec_idx, us, major)? {
                                WhnfWork::CoreStep(next) => Work::CoreStep(next),
                                WhnfWork::Deliver(v) => Work::Deliver(v),
                            };
                        }
                        Frame::IotaKType {
                            t,
                            d,
                            rec_idx,
                            us,
                            item,
                            mut major,
                        } => {
                            let r = &self.p.recs[rec_idx as usize];
                            let name = r.rules[0].ctor;
                            let info = self.p.ctor(name).ok_or_else(|| {
                                V2Error::invalid("UNKNOWN_CTOR", "missing constructor")
                            })?;
                            let ind = info.induct;
                            let ty = res;
                            if let Val::Const(owner, ls) = self.node(self.head(ty)) {
                                if owner == ind {
                                    let args = self.args(ty);
                                    let ctor = self.v(Val::Const(name, ls));
                                    let Some(params) = args.get(..info.params as usize) else {
                                        return Err(V2Error::invalid(
                                            "UNSATURATED_MAJOR",
                                            "unsaturated major premise type",
                                        ));
                                    };
                                    let mut c = self.apps(ctor, params);
                                    if r.k {
                                        let ct = self.known_type(c)?;
                                        if self.eq(ct, ty)? {
                                            major = c;
                                        }
                                    } else if !self.prop(ty)? {
                                        for fi in 0..info.fields {
                                            let p = self.v(Val::Proj(ind, fi, major));
                                            c = self.app(c, p);
                                        }
                                        major = c;
                                    }
                                }
                            }
                            if r.k && major == item {
                                stack.push(Frame::IotaMajor {
                                    t,
                                    d,
                                    rec_idx,
                                    us,
                                    item,
                                    second_pass: true,
                                });
                                work = Work::WhnfStart(item);
                                continue;
                            }
                            work = match self.iota_apply_major_iter(t, d, rec_idx, us, major)? {
                                WhnfWork::CoreStep(next) => Work::CoreStep(next),
                                WhnfWork::Deliver(v) => Work::Deliver(v),
                            };
                        }
                    }
                }
            }
        }
    }

    fn iota_apply_major_iter(
        &mut self,
        t: V,
        d: DeclEntry,
        rec_idx: u32,
        us: List,
        major: V,
    ) -> R<WhnfWork> {
        let Val::Const(k, _) = self.node(self.head(major)) else {
            return Ok(WhnfWork::Deliver(t));
        };
        let r = &self.p.recs[rec_idx as usize];
        let Some(&rule) = r.rules.iter().find(|rule| rule.ctor == k) else {
            return Ok(WhnfWork::Deliver(t));
        };
        let fields = self.args(major);
        let Some(start) = fields.len().checked_sub(rule.fields as usize) else {
            return Ok(WhnfWork::Deliver(t));
        };
        let xs = self.args(t);
        let pos = r.major();
        match self.apply_rule(
            rule,
            us,
            d,
            &xs[..pos - r.indices as usize],
            &fields[start..],
            &xs[pos + 1..],
        )? {
            CoreStep::Done(v) => Ok(WhnfWork::Deliver(v)),
            CoreStep::Continue(next) => Ok(WhnfWork::CoreStep(next)),
        }
    }
}

enum WhnfWork {
    CoreStep(V),
    Deliver(V),
}
