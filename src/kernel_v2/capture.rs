//! Exact `uses`-guided closure environment trimming for `kernel_v2`.
//!
//! Keeps only the free de Bruijn slots actually referenced by a binder body,
//! replacing unused intermediate slots with canonical placeholder `V = 1` and
//! preserving the exact universe substitution root. For bodies referencing
//! `BVar(k)` with `k >= 14` (`HIGH_USE`), resolves the exact sparse-word bitset
//! iteratively on the source DAG.

use rustc_hash::FxHashMap as Map;

use super::source::{
    ProgramView, BVAR_MASK, E, HIGH_USE, OPEN_LEVELS, TAG_APP, TAG_BVAR, TAG_LAM, TAG_LET, TAG_PI,
    TAG_PROJ,
};
use super::{Check, Env, Scope, V2Error, R, V};

#[derive(Clone, Copy)]
struct Word {
    base: u32,
    bits: u32,
}

impl Word {
    #[inline]
    fn singleton(slot: u32) -> Self {
        let bit = slot % u32::BITS;
        Self {
            base: slot - bit,
            bits: 1u32 << bit,
        }
    }

    #[inline]
    fn low(uses: u16) -> Self {
        Self {
            base: 0,
            bits: u32::from(uses & BVAR_MASK),
        }
    }

    fn slots(mut self) -> impl Iterator<Item = usize> {
        std::iter::from_fn(move || {
            if self.bits == 0 {
                return None;
            }
            let i = self.base + self.bits.trailing_zeros();
            self.bits &= self.bits - 1;
            Some(i as usize)
        })
    }
}

#[derive(Clone)]
enum WordMask {
    Inline { words: [Word; 2], len: u8 },
    Heap(Vec<Word>),
}

impl WordMask {
    #[inline]
    fn new() -> Self {
        Self::Inline {
            words: [Word { base: 0, bits: 0 }; 2],
            len: 0,
        }
    }

    #[inline]
    fn as_slice(&self) -> &[Word] {
        match self {
            Self::Inline { words, len } => &words[..(*len as usize)],
            Self::Heap(v) => v.as_slice(),
        }
    }

    #[inline]
    fn push(&mut self, w: Word) {
        match self {
            Self::Inline { words, len } => {
                let l = *len as usize;
                for existing in &mut words[..l] {
                    if existing.base == w.base {
                        existing.bits |= w.bits;
                        return;
                    }
                }
                if l < 2 {
                    words[l] = w;
                    *len = (l + 1) as u8;
                    if *len == 2 && words[0].base > words[1].base {
                        words.swap(0, 1);
                    }
                } else {
                    let mut v = Vec::with_capacity(4);
                    v.extend_from_slice(words);
                    v.push(w);
                    *self = Self::Heap(v);
                }
            }
            Self::Heap(v) => v.push(w),
        }
    }

    fn normalize(&mut self) {
        if let Self::Heap(v) = self {
            v.sort_unstable_by_key(|w| w.base);
            v.dedup_by(|later, earlier| {
                if earlier.base != later.base {
                    return false;
                }
                earlier.bits |= later.bits;
                true
            });
        }
    }
}

#[derive(Default)]
pub(crate) struct Captures {
    masks: Map<E, WordMask>,
    slots: Vec<V>,
}

impl Captures {
    pub(crate) fn clear(&mut self) {
        if self.masks.capacity() > 4_096 {
            self.masks = Map::default();
        } else {
            self.masks.clear();
        }
        self.slots.clear();
        if self.slots.capacity() > 4_096 {
            self.slots.shrink_to(256);
        }
    }

    fn resolve(&mut self, p: &ProgramView<'_>, root: E) {
        let mut pending: Vec<E> = Vec::with_capacity(32);
        pending.push(root);
        while let Some(&e) = pending.last() {
            let node = p.expr(e);
            let (a, b) = (node.a(), node.b());
            let mut children = [(0u32, false); 3];
            let child_len = match node.tag() {
                TAG_APP => {
                    children[0] = (a, false);
                    children[1] = (b, false);
                    2
                }
                TAG_PI | TAG_LAM => {
                    children[0] = (a, false);
                    children[1] = (b, true);
                    2
                }
                TAG_PROJ => {
                    children[0] = (b, false);
                    1
                }
                TAG_LET => {
                    let (ty, val) = p.lets[a as usize];
                    children[0] = (ty, false);
                    children[1] = (val, false);
                    children[2] = (b, true);
                    3
                }
                TAG_BVAR => 0,
                _ => 0,
            };
            let slice = &children[..child_len];
            if let Some(&(child, _)) = slice.iter().find(|&&(child, _)| {
                (p.uses[child as usize] & HIGH_USE) != 0 && !self.masks.contains_key(&child)
            }) {
                pending.push(child);
                continue;
            }

            let mut mask = WordMask::new();
            if node.tag() == TAG_BVAR {
                mask.push(Word::singleton(b));
            }
            for &(child, bind) in slice {
                let uses = p.uses[child as usize];
                let short = [Word::low(uses)];
                let words: &[Word] = if (uses & HIGH_USE) == 0 {
                    &short
                } else {
                    self.masks[&child].as_slice()
                };
                for &Word { base, bits } in words {
                    if bind && base != 0 && (bits & 1) != 0 {
                        mask.push(Word::singleton(base - 1));
                    }
                    let shifted = bits >> u32::from(bind);
                    if shifted != 0 {
                        mask.push(Word {
                            base,
                            bits: shifted,
                        });
                    }
                }
            }
            mask.normalize();
            self.masks.insert(e, mask);
            pending.pop();
        }
    }
}

impl Check<'_> {
    pub(crate) fn capture(&mut self, e: E, env: Env) -> R<Scope> {
        if env == 0 {
            return Ok(Scope(e, 0));
        }
        let needs = self.p.uses[e as usize];
        let top = self.h.env[env as usize];
        let sub = if (needs & OPEN_LEVELS) != 0 {
            top.sub
        } else {
            0
        };
        let root = self.h.roots[sub as usize];
        if top.slot == 0 || (needs & BVAR_MASK) < 2 {
            return Ok(Scope(e, root));
        }
        if needs & HIGH_USE == 0 {
            // Bit zero is bound here. The other low bits are an exact
            // mask of at most thirteen outer slots. Consume one bit per
            // link, retaining the oldest unchanged suffix when possible.
            let mut bits = (needs & BVAR_MASK) >> 1;
            let mut xs = [1; HIGH_USE.trailing_zeros() as usize - 1];
            let mut old = env;
            let mut scope = root;
            let mut last = 0;
            let mut len = 0;
            while bits != 0 {
                let row = &self.h.env[old as usize];
                if row.slot == 0 {
                    return Err(V2Error::invalid("LOOSE_BVAR", "escaping bound variable"));
                }
                old = row.jump[1];
                if bits & 1 != 0 {
                    xs[len] = row.slot;
                } else if row.slot != 1 {
                    last = len + 1;
                    scope = old;
                }
                bits >>= 1;
                len += 1;
            }
            if old != root {
                scope = root;
                last = len;
            } else if last == 0 {
                return Ok(Scope(e, env));
            }
            for &slot in xs[..last].iter().rev() {
                scope = self.push(scope, slot);
            }
            return Ok(Scope(e, scope));
        }
        let captures = &mut self.h.captures;
        if !captures.masks.contains_key(&e) {
            captures.resolve(self.p, e);
        }
        let words = captures.masks[&e].as_slice();
        let xs = &mut captures.slots;
        xs.clear();
        let mut scope = root;
        let mut old = env;
        let mut last = 0usize;
        // Slot 0 belongs to the binder being built; slot i > 0 maps to
        // position i - 1 in the surrounding environment.
        for i in words.iter().copied().flat_map(Word::slots) {
            while xs.len() < i {
                let row = self.h.env[old as usize];
                if row.slot == 0 {
                    return Err(V2Error::invalid("LOOSE_BVAR", "escaping bound variable"));
                }
                let slot = if xs.len() + 1 == i { row.slot } else { 1 };
                xs.push(slot);
                old = row.jump[1];
                if slot != row.slot {
                    last = xs.len();
                    scope = old;
                }
            }
        }
        if old != root {
            last = xs.len();
            scope = root;
        } else if last == 0 {
            return Ok(Scope(e, env));
        }
        for i in (0..last).rev() {
            let slot = self.h.captures.slots[i];
            scope = self.push(scope, slot);
        }
        Ok(Scope(e, scope))
    }
}
