//! Isolated demand-driven call-by-need scalar evaluator for closed `Nat`/`Bool`
//! observations in `kernel_v2`.
//!
//! Soundness invariants:
//! - Only returns concrete `Val::Small` / `Val::Big` or `Bool.true` / `Bool.false`.
//! - Any unfamiliar, open, stuck, or over-budget term cleanly returns `Ok(None)`,
//!   handing control back to the general checker with zero state pollution.
//! - Uses `crate::kernel::nat_fast` for big-integer arithmetic and enforces the
//!   same `MAX_BITS` / `shift_count` / `power_count` limits as `nat.rs`.

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};

use num_bigint::BigUint;
use num_traits::ToPrimitive;
use rustc_hash::FxHashMap as Map;

use super::nat::{power_count, shift_count, NatOp, Primitives, MAX_BITS};
use super::source::{
    DeclKind, Name, ProgramView, BVAR_MASK, E, NAT_COLD_BIG, NAT_INLINE_U32, NAT_TABLE_U64,
    TAG_APP, TAG_BVAR, TAG_CONST, TAG_LAM, TAG_LET, TAG_NAT, TAG_PI, TAG_PROJ, TAG_SORT,
};
use super::{Check, Val, R, V};
use crate::kernel::nat_fast::{self, NatVal};
use crate::types::QuotKind;

type T = u32;
const KIND: u32 = 3 << 30;
const ID_MASK: u32 = !KIND;
const NUM_TAG: u32 = 2 << 30;

/// Cross-worker immutable cache for large closed `Nat` constants (optional).
#[derive(Default)]
pub(crate) struct SharedNaturals {
    active: AtomicBool,
    store: Mutex<(usize, Map<Name, Arc<BigUint>>)>,
}

impl SharedNaturals {
    fn get(&self, name: Name) -> Option<Arc<BigUint>> {
        if !self.active.load(Ordering::Relaxed) {
            return None;
        }
        self.store.lock().ok()?.1.get(&name).cloned()
    }

    fn save(&self, name: Name, n: &BigUint) {
        let bytes = (n.bits() as usize).div_ceil(8);
        if bytes < 256 {
            return;
        }
        let Ok(mut guard) = self.store.lock() else {
            return;
        };
        if guard.0 + bytes > (64 << 20) || guard.1.contains_key(&name) {
            return;
        }
        guard.0 += bytes;
        guard.1.insert(name, Arc::new(n.clone()));
        self.active.store(true, Ordering::Relaxed);
    }
}

#[derive(Clone, Copy, Debug, Default)]
struct Fields {
    start: u32,
    len: u32,
}

impl Fields {
    #[inline]
    fn slice(self, packed: &[T]) -> &[T] {
        &packed[self.start as usize..][..self.len as usize]
    }

    #[inline]
    fn append(packed: &mut Vec<T>, xs: &[T]) -> Self {
        let start = u32::try_from(packed.len()).expect("scalar field offset overflow");
        let len = u32::try_from(xs.len()).expect("scalar field count overflow");
        packed.extend_from_slice(xs);
        Self { start, len }
    }
}

#[derive(Clone, Copy, Debug)]
enum Cell {
    Thunk(E, T),
    Lam(E, T),
    Const(Name),
    App(T, T),
    Proj(u32, T),
    Data(Name, Fields),
    Slot(T, T),
    Wide(u64),
    Big(u32),
    Saved(u32),
    Alias(T),
    Moved(T),
    Busy,
    Empty,
}

#[derive(Clone, Copy, Debug)]
enum Control {
    Atom(T),
    Code(E, T),
}

#[derive(Clone, Copy, Debug)]
enum Need {
    Memo(T, T),
    Observe(Name),
    Succ,
    Left(NatOp),
    Right(NatOp, T),
    Project(u32),
    Rec(u32),
    Quot,
    KLeft,
    KRight(T),
}

struct Frame {
    need: Need,
    base: usize,
    update: T,
}

enum Scalar {
    Small(u64),
    Big(BigUint),
    Bool(bool),
}

struct Machine<'a> {
    p: &'a ProgramView<'a>,
    prim: &'a Primitives,
    naturals: &'a SharedNaturals,
    limit: u32,
    cells: Vec<Cell>,
    packed: Vec<T>,
    bigs: Vec<Option<BigUint>>,
    saved: Vec<Arc<BigUint>>,
    big_bytes: usize,
    byte_target: usize,
    threshold: usize,
    args: Vec<T>,
    arg_fns: Vec<T>,
    frames: Vec<Frame>,
    base: usize,
    update: T,
    fuel: u64,
    gc_count: u32,
    closed: Map<E, T>,
    applications: Map<(T, T), T>,
    short_probe: bool,
}

impl<'a> Machine<'a> {
    fn new(c: &'a Check<'_>, short_probe: bool) -> Self {
        Self {
            p: c.p,
            prim: &c.prim,
            naturals: c.naturals,
            limit: c.limit,
            cells: vec![Cell::Empty],
            packed: Vec::new(),
            bigs: Vec::new(),
            saved: Vec::new(),
            big_bytes: 0,
            byte_target: 64 << 20,
            threshold: 1 << 20,
            args: Vec::with_capacity(64),
            arg_fns: Vec::new(),
            frames: Vec::with_capacity(64),
            base: 0,
            update: 0,
            fuel: if short_probe { 4096 } else { 200_000_000 },
            gc_count: 0,
            closed: Map::default(),
            applications: Map::default(),
            short_probe,
        }
    }

    #[inline(always)]
    fn alloc(&mut self, cell: Cell) -> Option<T> {
        if self.cells.len() >= (ID_MASK as usize - 16) {
            return None;
        }
        let id = self.cells.len() as T;
        self.cells.push(cell);
        Some(id)
    }

    #[inline(always)]
    fn num(&mut self, n: u64) -> Option<T> {
        if n <= u64::from(ID_MASK) {
            Some(NUM_TAG | (n as u32))
        } else {
            self.alloc(Cell::Wide(n))
        }
    }

    fn bigint(&mut self, n: BigUint) -> Option<T> {
        if let Some(k) = n.to_u64() {
            return self.num(k);
        }
        if n.bits() > MAX_BITS {
            return None;
        }
        let bytes = (n.bits() as usize).div_ceil(8);
        self.big_bytes += bytes;
        let idx = u32::try_from(self.bigs.len()).ok()?;
        self.bigs.push(Some(n));
        self.alloc(Cell::Big(idx))
    }

    fn nat_val_to_t(&mut self, nv: NatVal) -> Option<T> {
        match nv {
            NatVal::Small(k) => self.num(k),
            NatVal::Big(b) => self.bigint(b),
        }
    }

    #[inline(always)]
    fn deref(&self, mut t: T) -> T {
        while (t & KIND) == 0 {
            if let Cell::Alias(next) = self.cells[t as usize] {
                t = next;
            } else {
                break;
            }
        }
        t
    }

    fn as_u64(&self, t: T) -> Option<u64> {
        let t = self.deref(t);
        if (t & KIND) == NUM_TAG {
            return Some(u64::from(t & ID_MASK));
        }
        if (t & KIND) != 0 {
            return None;
        }
        match self.cells[t as usize] {
            Cell::Wide(k) => Some(k),
            Cell::Data(n, f) if n == self.prim.zero && n != 0 && f.len == 0 => Some(0),
            Cell::Thunk(..)
            | Cell::Lam(..)
            | Cell::Const(_)
            | Cell::App(..)
            | Cell::Proj(..)
            | Cell::Data(..)
            | Cell::Slot(..)
            | Cell::Big(_)
            | Cell::Saved(_)
            | Cell::Alias(_)
            | Cell::Moved(_)
            | Cell::Busy
            | Cell::Empty => None,
        }
    }

    fn as_nat_val(&self, t: T) -> Option<NatVal> {
        let t = self.deref(t);
        if (t & KIND) == NUM_TAG {
            return Some(NatVal::Small(u64::from(t & ID_MASK)));
        }
        if (t & KIND) != 0 {
            return None;
        }
        match self.cells[t as usize] {
            Cell::Wide(k) => Some(NatVal::Small(k)),
            Cell::Big(i) => self.bigs[i as usize].clone().map(NatVal::Big),
            Cell::Saved(i) => Some(NatVal::Big((*self.saved[i as usize]).clone())),
            Cell::Data(n, f) if n == self.prim.zero && n != 0 && f.len == 0 => {
                Some(NatVal::Small(0))
            }
            Cell::Thunk(..)
            | Cell::Lam(..)
            | Cell::Const(_)
            | Cell::App(..)
            | Cell::Proj(..)
            | Cell::Data(..)
            | Cell::Slot(..)
            | Cell::Alias(_)
            | Cell::Moved(_)
            | Cell::Busy
            | Cell::Empty => None,
        }
    }

    fn boolean(&mut self, b: bool) -> Option<T> {
        let n = if b { self.prim.yes } else { self.prim.no };
        if n == 0 {
            return None;
        }
        let ix = *self.p.by_name.get(n as usize)?;
        if ix >= self.limit {
            return None;
        }
        self.alloc(Cell::Data(n, Fields::default()))
    }

    fn translate_val(&mut self, c: &Check<'_>, root: V, memo: &mut Map<V, T>) -> Option<T> {
        if let Some(&t) = memo.get(&root) {
            return Some(t);
        }
        if memo.len() > 250_000 {
            return None;
        }
        let t = match c.node(root) {
            Val::Small(k) => self.num(k)?,
            Val::Big(i) => self.bigint(c.big(i).clone())?,
            Val::Sort(_) | Val::Pi(..) => self.num(0)?,
            Val::Local(..) => {
                if self.short_probe {
                    self.alloc(Cell::Empty)?
                } else {
                    return None;
                }
            }
            Val::Str(_) => return None,
            Val::Const(n, _) => {
                let ix = *self.p.by_name.get(n as usize)?;
                if ix >= self.limit {
                    return None;
                }
                self.alloc(Cell::Const(n))?
            }
            Val::Let(_, _, body) => self.translate_val(c, body, memo)?,
            Val::Proj(_, idx, x) => {
                let inner = self.translate_val(c, x, memo)?;
                self.alloc(Cell::Proj(idx, inner))?
            }
            Val::Lam(_, scope) => {
                if (scope.0 & super::ABS) != 0 {
                    return None;
                }
                let env_t = self.translate_env(c, scope.1, memo)?;
                self.alloc(Cell::Lam(scope.0, env_t))?
            }
            Val::App(head, _, _) => {
                let args = c.slice(root);
                let mut acc = self.translate_val(c, head, memo)?;
                for &a in args {
                    let at = self.translate_val(c, a, memo)?;
                    acc = self.alloc(Cell::App(acc, at))?;
                }
                acc
            }
        };
        memo.insert(root, t);
        Some(t)
    }

    fn translate_env(&mut self, c: &Check<'_>, env: super::Env, memo: &mut Map<V, T>) -> Option<T> {
        let mut slots = Vec::new();
        let mut cur = env;
        while c.h.env[cur as usize].slot != 0 {
            let row = c.h.env[cur as usize];
            slots.push(row.slot);
            cur = row.jump[1];
        }
        let mut t_env = 0u32;
        for &slot in slots.iter().rev() {
            let v = if slot == 1 {
                self.num(0)?
            } else {
                self.translate_val(c, slot, memo)?
            };
            t_env = self.alloc(Cell::Slot(v, t_env))?;
        }
        Some(t_env)
    }

    #[inline(always)]
    fn push_frame(&mut self, need: Need) {
        self.frames.push(Frame {
            need,
            base: self.base,
            update: self.update,
        });
        self.base = self.args.len();
        self.update = 0;
    }

    #[inline(always)]
    fn push_arg(&mut self, t: T) {
        self.args.push(t);
    }

    #[inline(always)]
    fn pop_arg(&mut self) -> Option<T> {
        let t = self.args.pop()?;
        if self.arg_fns.len() > self.args.len() {
            self.arg_fns.truncate(self.args.len());
        }
        Some(t)
    }

    #[inline(always)]
    fn truncate_args(&mut self, len: usize) {
        self.args.truncate(len);
        if self.arg_fns.len() > len {
            self.arg_fns.truncate(len);
        }
    }

    #[inline(always)]
    fn mark_fn(&mut self, cell_id: T) {
        let n = self.args.len();
        if n > self.base {
            if self.arg_fns.len() < n {
                self.arg_fns.resize(n, 0);
            }
            self.arg_fns[n - 1] = cell_id;
        }
    }

    #[inline(always)]
    fn bind_lam_arg(&mut self, body: E, env: T) -> Option<T> {
        let n = self.args.len();
        if self.arg_fns.len() == n {
            if let Some(fn_cell) = self.arg_fns.pop() {
                if fn_cell != 0 {
                    self.cells[fn_cell as usize] = Cell::Lam(body, env);
                }
            }
        }
        self.args.pop()
    }

    #[inline(always)]
    fn begin_value_update(&mut self, cell_id: T) {
        if self.args.len() != self.base {
            self.mark_fn(cell_id);
            return;
        }
        if self.update != 0 {
            self.push_frame(Need::Memo(0, 0));
        }
        self.cells[cell_id as usize] = Cell::Busy;
        self.update = cell_id;
    }

    #[inline(always)]
    fn finish_value(&mut self, val: T) -> Option<Control> {
        if self.update != 0 {
            let u = self.update;
            self.update = 0;
            self.cells[u as usize] = Cell::Alias(val);
        }
        let Some(frame) = self.frames.pop() else {
            return Some(Control::Atom(val));
        };
        self.base = frame.base;
        self.update = frame.update;
        match frame.need {
            Need::Memo(f, x) => {
                if f != 0 && self.applications.len() < 131_072 {
                    self.applications.insert((f, x), val);
                }
                Some(Control::Atom(val))
            }
            Need::Observe(name) => {
                if (val & KIND) == 0 {
                    if let Cell::Big(i) = self.cells[val as usize] {
                        if let Some(b) = &self.bigs[i as usize] {
                            self.naturals.save(name, b);
                        }
                    }
                }
                Some(Control::Atom(val))
            }
            Need::Succ => {
                let res = if let Some(k) = self.as_u64(val) {
                    if k != u64::MAX {
                        self.num(k + 1)?
                    } else {
                        self.bigint(BigUint::from(k) + 1u32)?
                    }
                } else {
                    let nv = self.as_nat_val(val)?;
                    self.nat_val_to_t(nv.succ())?
                };
                Some(Control::Atom(res))
            }
            Need::Left(op) => {
                let rhs = self.pop_arg()?;
                self.push_frame(Need::Right(op, val));
                Some(Control::Atom(rhs))
            }
            Need::Right(op, lhs) => {
                let res = self.eval_nat_op(op, lhs, val)?;
                Some(Control::Atom(res))
            }
            Need::Project(idx) => {
                let v = self.deref(val);
                if (v & KIND) != 0 {
                    return None;
                }
                let Cell::Data(_, fields) = self.cells[v as usize] else {
                    return None;
                };
                // Fields are stored in reverse order (last field at offset 0).
                let fidx = (fields.len as usize).checked_sub(1 + idx as usize)?;
                let field_val = fields.slice(&self.packed)[fidx];
                Some(Control::Atom(field_val))
            }
            Need::Rec(rec_idx) => {
                let rec = &self.p.recs[rec_idx as usize];
                let v = self.deref(val);
                let (ctor_name, field_vals): (Name, Vec<T>) = if (v & KIND) == NUM_TAG {
                    let k = u64::from(v & ID_MASK);
                    if k == 0 {
                        (self.prim.zero, Vec::new())
                    } else {
                        (self.prim.succ, vec![self.num(k - 1)?])
                    }
                } else {
                    match self.cells[v as usize] {
                        Cell::Wide(k) => (self.prim.succ, vec![self.num(k - 1)?]),
                        Cell::Big(i) => {
                            let b = self.bigs[i as usize].as_ref()?;
                            let pred = self.nat_val_to_t(nat_fast::sub_big_small_ref(b, 1))?;
                            (self.prim.succ, vec![pred])
                        }
                        Cell::Saved(i) => {
                            let pred =
                                self.nat_val_to_t(nat_fast::sub_big_small_ref(&self.saved[i as usize], 1))?;
                            (self.prim.succ, vec![pred])
                        }
                        Cell::Data(name, fields) => (name, fields.slice(&self.packed).to_vec()),
                        Cell::Thunk(..)
                        | Cell::Lam(..)
                        | Cell::Const(_)
                        | Cell::App(..)
                        | Cell::Proj(..)
                        | Cell::Slot(..)
                        | Cell::Alias(_)
                        | Cell::Moved(_)
                        | Cell::Busy
                        | Cell::Empty => return None,
                    }
                };
                let rule = rec.rules.iter().find(|r| r.ctor == ctor_name)?;
                if field_vals.len() != rule.fields as usize {
                    return None;
                }
                // Prefix args (params + motives + minors) are on `self.args`; drop `indices`.
                let keep = (rec.params + rec.motives + rec.minors) as usize;
                let total_before_major = keep + rec.indices as usize;
                if self.args.len() < self.base + total_before_major {
                    return None;
                }
                let start = self.args.len() - total_before_major;
                // Args were pushed last-first so top of stack has arg 0 (param 0).
                // Wait: our `args` stack stores args in reverse order (top = next arg to consume).
                // Let's keep `prefix` at the top `keep` slots and drop the `indices` below them.
                let prefix: Vec<T> = self.args.drain(self.args.len() - keep..).collect();
                let drop_start = self.args.len() - rec.indices as usize;
                self.truncate_args(drop_start);
                let _ = start;
                self.args.extend_from_slice(&field_vals);
                self.args.extend_from_slice(&prefix);
                Some(Control::Code(rule.rhs, 0))
            }
            Need::Quot => {
                let v = self.deref(val);
                if (v & KIND) != 0 {
                    return None;
                }
                let Cell::Data(name, fields) = self.cells[v as usize] else {
                    return None;
                };
                let ix = *self.p.by_name.get(name as usize)?;
                if ix >= self.limit
                    || !matches!(self.p.decls[ix as usize].kind, DeclKind::Quot(QuotKind::Ctor))
                {
                    return None;
                }
                let &inner = fields.slice(&self.packed).first()?;
                let f = self.pop_arg()?;
                self.push_arg(inner);
                Some(Control::Atom(f))
            }
            Need::KLeft => {
                let rhs = self.pop_arg()?;
                self.push_frame(Need::KRight(val));
                Some(Control::Atom(rhs))
            }
            Need::KRight(lhs) => {
                if !self.same_endpoint(lhs, val) {
                    return None;
                }
                let minor = self.pop_arg()?;
                Some(Control::Atom(minor))
            }
        }
    }

    fn same_endpoint(&self, a: T, b: T) -> bool {
        let a = self.deref(a);
        let b = self.deref(b);
        if a == b {
            return true;
        }
        if let (Some(x), Some(y)) = (self.as_u64(a), self.as_u64(b)) {
            return x == y;
        }
        if let (Some(x), Some(y)) = (self.as_nat_val(a), self.as_nat_val(b)) {
            return x.beq(&y);
        }
        if (a & KIND) == 0 && (b & KIND) == 0 {
            if let (Cell::Data(na, fa), Cell::Data(nb, fb)) =
                (self.cells[a as usize], self.cells[b as usize])
            {
                if na == nb && fa.len == fb.len {
                    if let Some(c) = self.p.ctor(na) {
                        if c.params == 0 {
                            let sa = fa.slice(&self.packed);
                            let sb = fb.slice(&self.packed);
                            return sa.iter().zip(sb).all(|(&x, &y)| self.same_endpoint(x, y));
                        }
                    }
                }
            }
        }
        false
    }

    fn eval_nat_op(&mut self, op: NatOp, a: T, b: T) -> Option<T> {
        if let (Some(x), Some(y)) = (self.as_u64(a), self.as_u64(b)) {
            let small = match op {
                NatOp::Add => x.checked_add(y),
                NatOp::Sub => Some(x.saturating_sub(y)),
                NatOp::Mul => x.checked_mul(y),
                NatOp::Div => Some(x.checked_div(y).unwrap_or(0)),
                NatOp::Mod => Some(x.checked_rem(y).unwrap_or(x)),
                NatOp::Pow if y <= u64::from(u32::MAX) => x.checked_pow(y as u32),
                NatOp::Pow => None,
                NatOp::Gcd => Some(nat_fast::gcd_u64(x, y)),
                NatOp::And => Some(x & y),
                NatOp::Or => Some(x | y),
                NatOp::Xor => Some(x ^ y),
                NatOp::Shl => {
                    if y < 64 && y <= u64::from(x.leading_zeros()) {
                        Some(x << y)
                    } else {
                        None
                    }
                }
                NatOp::Shr => Some(if y >= 64 { 0 } else { x >> y }),
                NatOp::Beq => return self.boolean(x == y),
                NatOp::Ble => return self.boolean(x <= y),
            };
            if let Some(z) = small {
                return self.num(z);
            }
        }
        let x = self.as_nat_val(a)?;
        let y = self.as_nat_val(b)?;
        match op {
            NatOp::Beq => self.boolean(x.beq(&y)),
            NatOp::Ble => self.boolean(x.ble(&y)),
            NatOp::Add => self.nat_val_to_t(x.add(&y)),
            NatOp::Sub => self.nat_val_to_t(x.sub(&y)),
            NatOp::Mul => self.nat_val_to_t(x.mul(&y)),
            NatOp::Div => self.nat_val_to_t(x.div(&y)),
            NatOp::Mod => self.nat_val_to_t(x.mod_(&y)),
            NatOp::Gcd => self.nat_val_to_t(x.gcd(&y)),
            NatOp::And => self.nat_val_to_t(x.land(&y)),
            NatOp::Or => self.nat_val_to_t(x.lor(&y)),
            NatOp::Xor => self.nat_val_to_t(x.xor(&y)),
            NatOp::Shr => self.nat_val_to_t(x.shift_right(&y)),
            NatOp::Shl => {
                let xb = x.bit_len();
                if xb == 0 {
                    return self.num(0);
                }
                let NatVal::Small(count) = y else {
                    return None;
                };
                let bits = shift_count(xb, count)?;
                let res = match x {
                    NatVal::Small(k) => {
                        if bits < 64 && u64::from(bits) <= u64::from(k.leading_zeros()) {
                            NatVal::Small(k << bits)
                        } else {
                            NatVal::from_biguint(BigUint::from(k) << (bits as usize))
                        }
                    }
                    NatVal::Big(big) => {
                        NatVal::from_biguint(nat_fast::shift_left_big_u32_checked(&big, bits)?)
                    }
                };
                self.nat_val_to_t(res)
            }
            NatOp::Pow => {
                let xb = x.bit_len();
                let NatVal::Small(k) = y else {
                    return None;
                };
                let exp = u32::try_from(k).ok().and_then(|e| power_count(xb, e))?;
                if xb == 0 {
                    return self.num(u64::from(exp == 0));
                }
                if xb == 1 {
                    return self.num(1);
                }
                let res = x.checked_pow(&NatVal::Small(u64::from(exp)))?;
                self.nat_val_to_t(res)
            }
        }
    }

    fn drive(&mut self, mut ctrl: Control) -> Option<T> {
        loop {
            if self.fuel == 0 {
                return None;
            }
            self.fuel -= 1;

            if self.cells.len() >= self.threshold
                || self.packed.len() >= self.threshold
                || self.big_bytes >= self.byte_target
            {
                ctrl = self.gc(ctrl)?;
            }

            match ctrl {
                Control::Atom(t) => {
                    let t = self.deref(t);
                    if (t & KIND) == NUM_TAG {
                        if self.args.len() != self.base {
                            return None;
                        }
                        if self.frames.is_empty() && self.update == 0 {
                            return Some(t);
                        }
                        ctrl = self.finish_value(t)?;
                        continue;
                    }
                    if (t & KIND) != 0 {
                        return None;
                    }
                    match self.cells[t as usize] {
                        Cell::Wide(_) | Cell::Big(_) | Cell::Saved(_) | Cell::Data(..) => {
                            if self.args.len() != self.base {
                                return None;
                            }
                            if self.frames.is_empty() && self.update == 0 {
                                return Some(t);
                            }
                            ctrl = self.finish_value(t)?;
                        }
                        Cell::Thunk(e, env) => {
                            self.begin_value_update(t);
                            ctrl = Control::Code(e, env);
                        }
                        Cell::Const(name) => {
                            self.begin_value_update(t);
                            ctrl = self.dispatch_const(name)?;
                        }
                        Cell::App(f, x) => {
                            self.begin_value_update(t);
                            self.push_arg(x);
                            ctrl = Control::Atom(f);
                        }
                        Cell::Proj(idx, x) => {
                            self.begin_value_update(t);
                            self.push_frame(Need::Project(idx));
                            ctrl = Control::Atom(x);
                        }
                        Cell::Lam(body, env) => {
                            if self.args.len() > self.base {
                                let arg = self.bind_lam_arg(body, env)?;
                                if let Some(&cached) = self.applications.get(&(t, arg)) {
                                    ctrl = Control::Atom(cached);
                                } else {
                                    let mask = self.p.uses[body as usize] & BVAR_MASK;
                                    let next_env = if mask == 0 {
                                        0
                                    } else if (mask & 1) == 0 {
                                        self.alloc(Cell::Slot(0, env))?
                                    } else {
                                        self.alloc(Cell::Slot(arg, env))?
                                    };
                                    if self.args.len() == self.base
                                        && !self.short_probe
                                        && self.applications.len() < 131_072
                                    {
                                        self.push_frame(Need::Memo(t, arg));
                                    }
                                    ctrl = Control::Code(body, next_env);
                                }
                            } else {
                                if self.frames.is_empty() && self.update == 0 {
                                    return Some(t);
                                }
                                ctrl = self.finish_value(t)?;
                            }
                        }
                        Cell::Alias(next) => ctrl = Control::Atom(next),
                        Cell::Busy | Cell::Empty | Cell::Slot(..) | Cell::Moved(_) => return None,
                    }
                }
                Control::Code(e, env) => {
                    let node = self.p.expr(e);
                    match node.tag() {
                        TAG_BVAR => {
                            let mut idx = node.b();
                            let mut cur = env;
                            while idx > 0 {
                                if cur == 0 || (cur & KIND) != 0 {
                                    return None;
                                }
                                let Cell::Slot(_, prev) = self.cells[cur as usize] else {
                                    return None;
                                };
                                cur = prev;
                                idx -= 1;
                            }
                            if cur == 0 || (cur & KIND) != 0 {
                                return None;
                            }
                            let Cell::Slot(val, _) = self.cells[cur as usize] else {
                                return None;
                            };
                            ctrl = Control::Atom(val);
                        }
                        TAG_APP => {
                            let arg = self.make_thunk(node.b(), env)?;
                            self.push_arg(arg);
                            ctrl = Control::Code(node.a(), env);
                        }
                        TAG_LAM => {
                            if self.args.len() > self.base {
                                let arg = self.bind_lam_arg(node.b(), env)?;
                                let mask = self.p.uses[node.b() as usize] & BVAR_MASK;
                                let next_env = if mask == 0 {
                                    0
                                } else if (mask & 1) == 0 {
                                    self.alloc(Cell::Slot(0, env))?
                                } else {
                                    self.alloc(Cell::Slot(arg, env))?
                                };
                                ctrl = Control::Code(node.b(), next_env);
                            } else {
                                let lam_env =
                                    if (self.p.uses[node.b() as usize] & BVAR_MASK) < 2 {
                                        0
                                    } else {
                                        env
                                    };
                                let lam = self.alloc(Cell::Lam(node.b(), lam_env))?;
                                ctrl = Control::Atom(lam);
                            }
                        }
                        TAG_LET => {
                            let mask = self.p.uses[node.b() as usize] & BVAR_MASK;
                            let next_env = if mask == 0 {
                                0
                            } else if (mask & 1) == 0 {
                                self.alloc(Cell::Slot(0, env))?
                            } else {
                                let (_, val_e) = self.p.lets[node.a() as usize];
                                let val_t = self.make_thunk(val_e, env)?;
                                self.alloc(Cell::Slot(val_t, env))?
                            };
                            ctrl = Control::Code(node.b(), next_env);
                        }
                        TAG_PROJ => {
                            let (_, idx) = self.p.projs[node.a() as usize];
                            self.push_frame(Need::Project(idx));
                            ctrl = Control::Code(node.b(), env);
                        }
                        TAG_NAT => {
                            let v = match node.a() {
                                NAT_INLINE_U32 => self.num(u64::from(node.b()))?,
                                NAT_TABLE_U64 => self.num(self.p.nat64s[node.b() as usize])?,
                                NAT_COLD_BIG => self.bigint(self.p.big[node.b() as usize].clone())?,
                                _ => return None,
                            };
                            ctrl = Control::Atom(v);
                        }
                        TAG_SORT | TAG_PI => {
                            let z = self.num(0)?;
                            ctrl = Control::Atom(z);
                        }
                        TAG_CONST => {
                            ctrl = self.dispatch_const(node.a())?;
                        }
                        _ => return None,
                    }
                }
            }
        }
    }

    fn dispatch_const(&mut self, name: Name) -> Option<Control> {
        let ix = *self.p.by_name.get(name as usize)?;
        if ix >= self.limit {
            return None;
        }
        let d = self.p.decls[ix as usize];
        if name == self.prim.succ && name != 0 && self.args.len() > self.base {
            let a = self.pop_arg()?;
            self.push_frame(Need::Succ);
            return Some(Control::Atom(a));
        }
        if let Some(&op) = self.prim.ops.get(&name) {
            if self.args.len() >= self.base + 2 {
                let a = self.pop_arg()?;
                let b = self.pop_arg()?;
                self.push_arg(b);
                self.push_frame(Need::Left(op));
                return Some(Control::Atom(a));
            }
        }
        match d.kind {
            DeclKind::Def { rhs, .. } => {
                if self.args.len() == self.base {
                    if let Some(arc) = self.naturals.get(name) {
                        let idx = u32::try_from(self.saved.len()).ok()?;
                        self.saved.push(arc);
                        let c = self.alloc(Cell::Saved(idx))?;
                        return Some(Control::Atom(c));
                    }
                    if !self.short_probe && self.p.lists.get(d.params).is_empty() {
                        self.push_frame(Need::Observe(name));
                    }
                }
                Some(Control::Code(rhs, 0))
            }
            DeclKind::Ctor(ci) => {
                let ctor = self.p.ctors[ci as usize];
                let arity = (ctor.params + ctor.fields) as usize;
                if self.args.len() < self.base + arity {
                    return None;
                }
                let drop_top = self.args.len() - ctor.params as usize;
                self.truncate_args(drop_top);
                let field_start = self.args.len() - ctor.fields as usize;
                let fields = Fields::append(&mut self.packed, &self.args[field_start..]);
                self.truncate_args(field_start);
                let data = self.alloc(Cell::Data(name, fields))?;
                Some(Control::Atom(data))
            }
            DeclKind::Rec(ri) => {
                let rec = &self.p.recs[ri as usize];
                let pos = rec.major();
                if self.args.len() <= self.base + pos {
                    return None;
                }
                let major_idx = self.args.len() - 1 - pos;
                if rec.k
                    && rec.rules.len() == 1
                    && rec.rules[0].ctor == self.prim.eq_refl
                    && self.prim.eq_refl != 0
                    && rec.params == 2
                    && rec.motives == 1
                    && rec.minors == 1
                    && rec.indices == 1
                {
                    let top = self.args.len();
                    let a = self.args[top - 2];
                    let minor = self.args[top - 4];
                    let b = self.args[top - 5];
                    self.truncate_args(top - 6);
                    self.push_arg(minor);
                    self.push_arg(b);
                    self.push_frame(Need::KLeft);
                    return Some(Control::Atom(a));
                }
                let major = self.args.remove(major_idx);
                if self.arg_fns.len() > major_idx {
                    self.arg_fns.remove(major_idx);
                }
                self.push_frame(Need::Rec(ri));
                Some(Control::Atom(major))
            }
            DeclKind::Quot(QuotKind::Ctor) => {
                if self.args.len() < self.base + 3 {
                    return None;
                }
                let top = self.args.len();
                let val = self.args[top - 3];
                self.truncate_args(top - 3);
                let fields = Fields::append(&mut self.packed, &[val]);
                let data = self.alloc(Cell::Data(name, fields))?;
                Some(Control::Atom(data))
            }
            DeclKind::Quot(qk @ (QuotKind::Lift | QuotKind::Ind)) => {
                let pos = if qk == QuotKind::Lift { 5 } else { 4 };
                if self.args.len() <= self.base + pos {
                    return None;
                }
                let top = self.args.len();
                let f = self.args[top - 4];
                let q = self.args[top - 1 - pos];
                self.truncate_args(top - 1 - pos);
                self.push_arg(f);
                self.push_frame(Need::Quot);
                Some(Control::Atom(q))
            }
            DeclKind::Ind(_) => {
                if self.args.len() != self.base {
                    return None;
                }
                let z = self.num(0)?;
                Some(Control::Atom(z))
            }
            DeclKind::Axiom
            | DeclKind::Thm(_)
            | DeclKind::Opaque(_)
            | DeclKind::Quot(QuotKind::Type) => None,
        }
    }

    #[inline]
    fn make_thunk(&mut self, e: E, env: T) -> Option<T> {
        let node = self.p.expr(e);
        match node.tag() {
            TAG_NAT => match node.a() {
                NAT_INLINE_U32 => self.num(u64::from(node.b())),
                NAT_TABLE_U64 => self.num(self.p.nat64s[node.b() as usize]),
                NAT_COLD_BIG => self.bigint(self.p.big[node.b() as usize].clone()),
                _ => None,
            },
            TAG_BVAR => {
                let mut idx = node.b();
                let mut cur = env;
                while idx > 0 {
                    if cur == 0 || (cur & KIND) != 0 {
                        return None;
                    }
                    let Cell::Slot(_, prev) = self.cells[cur as usize] else {
                        return None;
                    };
                    cur = prev;
                    idx -= 1;
                }
                if cur == 0 || (cur & KIND) != 0 {
                    return None;
                }
                let Cell::Slot(val, _) = self.cells[cur as usize] else {
                    return None;
                };
                Some(val)
            }
            TAG_SORT | TAG_PI => self.num(0),
            TAG_CONST => self.alloc(Cell::Const(node.a())),
            _ => {
                let uses = self.p.uses[e as usize] & BVAR_MASK;
                if uses == 0 {
                    if let Some(&cached) = self.closed.get(&e) {
                        return Some(cached);
                    }
                    let t = self.alloc(Cell::Thunk(e, 0))?;
                    if self.closed.len() < 65_536 {
                        self.closed.insert(e, t);
                    }
                    return Some(t);
                }
                self.alloc(Cell::Thunk(e, env))
            }
        }
    }

    /// Copying garbage collector: evacuates only live cells reachable from `ctrl`,
    /// `self.args`, `self.frames`, and `self.update`, dropping dead closures & huge bigints.
    #[cold]
    fn gc(&mut self, ctrl: Control) -> Option<Control> {
        self.gc_count += 1;
        if self.gc_count > 64 {
            return None;
        }
        let mut new_cells: Vec<Cell> = Vec::with_capacity(self.cells.len() / 2 + 1024);
        new_cells.push(Cell::Empty);
        let mut new_packed: Vec<T> = Vec::with_capacity(self.packed.len() / 2 + 256);
        let mut new_bigs: Vec<Option<BigUint>> = Vec::new();
        let mut new_big_bytes = 0usize;

        let mut old_cells = std::mem::take(&mut self.cells);
        let old_packed = std::mem::take(&mut self.packed);
        let mut old_bigs = std::mem::take(&mut self.bigs);

        let evacuate = |t: T,
                        old_cells: &mut [Cell],
                        old_packed: &[T],
                        old_bigs: &mut [Option<BigUint>],
                        new_cells: &mut Vec<Cell>,
                        new_packed: &mut Vec<T>,
                        new_bigs: &mut Vec<Option<BigUint>>,
                        new_big_bytes: &mut usize|
         -> T {
            let mut cur = t;
            while (cur & KIND) == 0 && cur != 0 {
                if let Cell::Alias(next) = old_cells[cur as usize] {
                    cur = next;
                } else {
                    break;
                }
            }
            if cur == 0 || (cur & KIND) != 0 {
                return cur;
            }
            if let Cell::Moved(dst) = old_cells[cur as usize] {
                return dst;
            }
            let dst = new_cells.len() as T;
            let cell = old_cells[cur as usize];
            let copied = match cell {
                Cell::Data(name, fields) => {
                    let f = Fields::append(new_packed, fields.slice(old_packed));
                    Cell::Data(name, f)
                }
                Cell::Big(i) => {
                    let b = old_bigs[i as usize].take();
                    if let Some(ref big) = b {
                        *new_big_bytes += (big.bits() as usize).div_ceil(8);
                    }
                    let ni = new_bigs.len() as u32;
                    new_bigs.push(b);
                    Cell::Big(ni)
                }
                Cell::Thunk(..)
                | Cell::Lam(..)
                | Cell::Const(_)
                | Cell::App(..)
                | Cell::Proj(..)
                | Cell::Slot(..)
                | Cell::Wide(_)
                | Cell::Saved(_)
                | Cell::Alias(_)
                | Cell::Moved(_)
                | Cell::Busy
                | Cell::Empty => cell,
            };
            old_cells[cur as usize] = Cell::Moved(dst);
            new_cells.push(copied);
            dst
        };

        macro_rules! ev {
            ($x:expr) => {
                evacuate(
                    $x,
                    &mut old_cells,
                    &old_packed,
                    &mut old_bigs,
                    &mut new_cells,
                    &mut new_packed,
                    &mut new_bigs,
                    &mut new_big_bytes,
                )
            };
        }

        let new_ctrl = match ctrl {
            Control::Atom(t) => Control::Atom(ev!(t)),
            Control::Code(e, env) => Control::Code(e, ev!(env)),
        };
        for a in &mut self.args {
            *a = ev!(*a);
        }
        self.update = ev!(self.update);
        for f in &mut self.frames {
            f.update = ev!(f.update);
            match &mut f.need {
                Need::Right(_, lhs) => *lhs = ev!(*lhs),
                Need::KRight(lhs) => *lhs = ev!(*lhs),
                Need::Memo(fun, arg) => {
                    *fun = 0;
                    *arg = 0;
                }
                Need::Observe(_)
                | Need::Succ
                | Need::Left(_)
                | Need::Project(_)
                | Need::Rec(_)
                | Need::Quot
                | Need::KLeft => {}
            }
        }

        // Cheney scan over newly copied cells.
        let mut scan = 1usize;
        while scan < new_cells.len() {
            match new_cells[scan] {
                Cell::Thunk(e, env) => {
                    let nenv = ev!(env);
                    new_cells[scan] = Cell::Thunk(e, nenv);
                }
                Cell::Lam(e, env) => {
                    let nenv = ev!(env);
                    new_cells[scan] = Cell::Lam(e, nenv);
                }
                Cell::App(f, x) => {
                    let nf = ev!(f);
                    let nx = ev!(x);
                    new_cells[scan] = Cell::App(nf, nx);
                }
                Cell::Proj(idx, x) => {
                    let nx = ev!(x);
                    new_cells[scan] = Cell::Proj(idx, nx);
                }
                Cell::Slot(v, prev) => {
                    let nv = ev!(v);
                    let nprev = ev!(prev);
                    new_cells[scan] = Cell::Slot(nv, nprev);
                }
                Cell::Data(_, fields) => {
                    let start = fields.start as usize;
                    let end = start + fields.len as usize;
                    for slot_idx in start..end {
                        let old_v = new_packed[slot_idx];
                        new_packed[slot_idx] = ev!(old_v);
                    }
                }
                Cell::Const(_)
                | Cell::Wide(_)
                | Cell::Big(_)
                | Cell::Saved(_)
                | Cell::Alias(_)
                | Cell::Moved(_)
                | Cell::Busy
                | Cell::Empty => {}
            }
            scan += 1;
        }

        self.cells = new_cells;
        self.packed = new_packed;
        self.bigs = new_bigs;
        self.big_bytes = new_big_bytes;
        self.arg_fns.clear();
        self.closed.clear();
        self.applications.clear();
        self.threshold = (self.cells.len().max(self.packed.len()) * 2).max(1 << 20);
        self.byte_target = (self.big_bytes * 2).max(64 << 20);
        Some(new_ctrl)
    }

    fn extract_scalar(&self, t: T) -> Option<Scalar> {
        let t = self.deref(t);
        if (t & KIND) == NUM_TAG {
            return Some(Scalar::Small(u64::from(t & ID_MASK)));
        }
        if (t & KIND) != 0 {
            return None;
        }
        match self.cells[t as usize] {
            Cell::Wide(k) => Some(Scalar::Small(k)),
            Cell::Big(i) => self.bigs[i as usize].clone().map(Scalar::Big),
            Cell::Saved(i) => Some(Scalar::Big((*self.saved[i as usize]).clone())),
            Cell::Data(n, f) if f.len == 0 && n != 0 => {
                if n == self.prim.zero {
                    Some(Scalar::Small(0))
                } else if n == self.prim.yes {
                    Some(Scalar::Bool(true))
                } else if n == self.prim.no {
                    Some(Scalar::Bool(false))
                } else {
                    None
                }
            }
            Cell::Thunk(..)
            | Cell::Lam(..)
            | Cell::Const(_)
            | Cell::App(..)
            | Cell::Proj(..)
            | Cell::Data(..)
            | Cell::Slot(..)
            | Cell::Alias(_)
            | Cell::Moved(_)
            | Cell::Busy
            | Cell::Empty => None,
        }
    }
}

impl Check<'_> {
    /// Attempt to evaluate a closed (or short-probed numeric) `Val` to a concrete
    /// scalar (`Nat` literal or `Bool` constructor). Returns `Ok(None)` if stuck or unsupported.
    pub(crate) fn compute(&mut self, root: V) -> R<Option<V>> {
        let short_probe = self.top(root) != 0;
        let mut machine = Machine::new(self, short_probe);
        let mut memo = Map::default();
        let Some(entry) = machine.translate_val(self, root, &mut memo) else {
            return Ok(None);
        };
        let Some(final_t) = machine.drive(Control::Atom(entry)) else {
            return Ok(None);
        };
        let Some(scalar) = machine.extract_scalar(final_t) else {
            return Ok(None);
        };
        let v = match scalar {
            Scalar::Small(k) => self.v(Val::Small(k)),
            Scalar::Big(b) => self.intern_big(b)?,
            Scalar::Bool(b) => self.boolean(b)?,
        };
        if !short_probe && self.h.memo[root as usize].wh == 0 {
            self.h.memo[root as usize].wh = v;
        }
        Ok(Some(v))
    }

    /// Fast structure separator: checks if two closed non-recursive structure terms
    /// provably differ on a scalar field without expanding both full structures in `Heap`.
    pub(crate) fn separated(&mut self, a: V, b: V) -> bool {
        let Ok(t) = self.known_type(a) else {
            return false;
        };
        let Val::Const(ind, _) = self.node(self.head(t)) else {
            return false;
        };
        let Some((_, nfields)) = self.structure(ind) else {
            return false;
        };
        if nfields == 0 || nfields > 16 {
            return false;
        }
        for i in 0..nfields {
            let pa = self.v(Val::Proj(ind, i, a));
            let pb = self.v(Val::Proj(ind, i, b));
            let mut m = Machine::new(self, true);
            let mut memo = Map::default();
            let (Some(ta), Some(tb)) = (
                m.translate_val(self, pa, &mut memo),
                m.translate_val(self, pb, &mut memo),
            ) else {
                continue;
            };
            let Some(ra) = m.drive(Control::Atom(ta)) else {
                continue;
            };
            let Some(sa) = m.extract_scalar(ra) else {
                continue;
            };
            m.fuel = 4096;
            let Some(rb) = m.drive(Control::Atom(tb)) else {
                continue;
            };
            let Some(sb) = m.extract_scalar(rb) else {
                continue;
            };
            let same = match (sa, sb) {
                (Scalar::Small(x), Scalar::Small(y)) => x == y,
                (Scalar::Big(x), Scalar::Big(y)) => x == y,
                (Scalar::Bool(x), Scalar::Bool(y)) => x == y,
                _ => continue,
            };
            if !same {
                return true;
            }
        }
        false
    }
}
