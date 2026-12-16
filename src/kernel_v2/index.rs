//! Compact hash tables for one bounded-lifetime worker `Heap`.
//!
//! All hash fingerprints are lookup hints only; every hit checks full key equality.

use super::{Val, V};

pub(crate) trait Fingerprint: Eq {
    fn fingerprint(self) -> u32;
}

#[inline(always)]
pub(crate) fn fold(x: u32, y: u32) -> u32 {
    x.wrapping_mul(0x9e37_79b1).rotate_left(11) ^ y
}

#[inline(always)]
pub(crate) fn mix(x: u32, y: u32) -> u32 {
    fold(x, y).wrapping_mul(0x85eb_ca6b)
}

impl Fingerprint for Val {
    #[inline(always)]
    fn fingerprint(self) -> u32 {
        let (x, y) = match self {
            Val::App(..) => unreachable!("App nodes are interned via Check::reg"),
            Val::Pi(d, s) => (fold(d, s.0) ^ 0x172d_7111, s.1),
            Val::Lam(d, s) => (fold(d, s.0) ^ 0x537a_dc47, s.1),
            Val::Let(d, v, b) => (fold(d, v) ^ 0xed4e_7789, b),
            Val::Proj(n, i, v) => (fold(n, i) ^ 0xfb77_836d, v),
            Val::Const(n, l) => (n ^ 0x615b_e7ab, l),
            Val::Local(i, t) => (i ^ 0x3972_5e09, t),
            Val::Small(n) => (((n >> 32) as u32) ^ 0x1423_3e5d, n as u32),
            Val::Big(i) => (2, i),
            Val::Str(i) => (3, i),
            Val::Sort(u) => (4, u),
        };
        mix(x, y)
    }
}

/// Open-addressing index storing `(id << 32) | hash32` per slot so resizing
/// never revisits the backing value vector. Slot value `0` denotes empty
/// (value ID `0` is reserved and never inserted).
#[derive(Default)]
pub(crate) struct Index {
    entries: Vec<u64>,
    shift: u32,
}

impl Index {
    #[cold]
    fn grow(&mut self) {
        let n = (self.entries.len() * 2).max(16_384);
        let mut dest = vec![0u64; n];
        let shift = n.leading_zeros() + 1 - (usize::BITS - 32);
        let mask = n - 1;
        for &slot in &self.entries {
            if slot == 0 {
                continue;
            }
            let mut j = ((slot as u32) >> shift) as usize;
            while dest[j] != 0 {
                j = (j + 1) & mask;
            }
            dest[j] = slot;
        }
        self.entries = dest;
        self.shift = shift;
    }

    pub(crate) fn clear_and_shrink(&mut self, max_len: usize) {
        if self.entries.len() > max_len {
            self.entries = Vec::new();
            self.shift = 0;
        } else {
            self.entries.fill(0);
        }
    }

    pub(crate) fn drop_storage(&mut self) {
        self.entries = Vec::new();
        self.shift = 0;
    }

    #[inline(always)]
    pub(crate) fn insert<T: Fingerprint + Copy>(&mut self, keys: &[T], k: T) -> Option<u32> {
        self.register(keys.len(), k.fingerprint(), |id| keys[id] == k)
    }

    #[inline(always)]
    pub(crate) fn register(
        &mut self,
        next_id: usize,
        hash: u32,
        same: impl Fn(usize) -> bool,
    ) -> Option<u32> {
        self.register_at(next_id, next_id, hash, same)
    }

    // The dense value and list tables can use their next ID as a bound.
    // Environments also allocate IDs for roots and padding outside the index.
    #[inline(always)]
    pub(crate) fn register_at(
        &mut self,
        next_id: usize,
        used: usize,
        hash: u32,
        same: impl Fn(usize) -> bool,
    ) -> Option<u32> {
        if used * 4 >= self.entries.len() * 3 {
            self.grow();
        }
        let mask = self.entries.len() - 1;
        let mut pos = (hash >> self.shift) as usize;
        loop {
            let slot = self.entries[pos];
            if slot == 0 {
                self.entries[pos] = u64::from(hash) | ((next_id as u64) << 32);
                return None;
            }
            if (slot as u32) == hash && same((slot >> 32) as usize) {
                return Some((slot >> 32) as u32);
            }
            pos = (pos + 1) & mask;
        }
    }

    /// O(probe) backward-shift deletion for `(id, hash)` without rebuilding the table.
    pub(crate) fn remove(&mut self, id: usize, hash: u32) {
        if self.entries.is_empty() {
            return;
        }
        let target = u64::from(hash) | ((id as u64) << 32);
        let mask = self.entries.len() - 1;
        let mut pos = (hash >> self.shift) as usize;
        loop {
            let slot = self.entries[pos];
            if slot == 0 {
                return;
            }
            if slot == target {
                break;
            }
            pos = (pos + 1) & mask;
        }
        let mut hole = pos;
        let mut cur = (hole + 1) & mask;
        loop {
            let slot = self.entries[cur];
            if slot == 0 {
                self.entries[hole] = 0;
                return;
            }
            let home = ((slot as u32) >> self.shift) as usize;
            let dist_cur = cur.wrapping_sub(home) & mask;
            let dist_hole = hole.wrapping_sub(home) & mask;
            if dist_hole < dist_cur {
                self.entries[hole] = slot;
                hole = cur;
            }
            cur = (cur + 1) & mask;
        }
    }
}

/// Store the exact lookup key next to the result without tail padding.
/// Read the key by value, since its alignment can be less than eight.
#[derive(Clone, Copy, Debug, Default)]
#[repr(C, packed(4))]
struct EvalEntry {
    key: u64,
    value: V,
}

const _: () = assert!(std::mem::size_of::<EvalEntry>() == 12);

/// Fixed-size direct-mapped evaluation cache (3 MiB per worker).
pub(crate) struct ValueCache {
    slots: Box<[EvalEntry; 1 << Self::BITS]>,
    writes: usize,
}

impl Default for ValueCache {
    fn default() -> Self {
        Self {
            slots: vec![EvalEntry::default(); 1 << Self::BITS]
                .into_boxed_slice()
                .try_into()
                .expect("fixed ValueCache slot count"),
            writes: 0,
        }
    }
}

impl ValueCache {
    const BITS: u32 = 18;

    #[inline(always)]
    fn pos(key: u64) -> usize {
        (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - Self::BITS)) as usize
    }

    #[inline(always)]
    fn key(a: u32, b: u32) -> u64 {
        (u64::from(a) << 32) | u64::from(b)
    }

    #[inline(always)]
    pub(crate) fn get(&self, a: u32, b: u32) -> V {
        let key = Self::key(a, b);
        let entry = self.slots[Self::pos(key)];
        if entry.key == key {
            entry.value
        } else {
            0
        }
    }

    #[inline(always)]
    pub(crate) fn put(&mut self, a: u32, b: u32, v: V) {
        self.writes += 1;
        let key = Self::key(a, b);
        self.slots[Self::pos(key)] = EvalEntry { key, value: v };
    }

    pub(crate) fn clear(&mut self) {
        self.slots.fill(EvalEntry::default());
        self.writes = 0;
    }

    #[inline(always)]
    pub(crate) fn len(&self) -> usize {
        self.writes
    }
}

#[cfg(test)]
mod cache_tests {
    use super::*;

    #[test]
    fn packed_keys_match_both_halves_even_after_collision() {
        let mut cache = ValueCache::default();
        let e = 0x1234_5678;
        let k = 0xabcd_efab;
        let pos = ValueCache::pos(ValueCache::key(e, k));
        // Force a different key into the same slot to check both halves.
        for key in [ValueCache::key(e + 1, k), ValueCache::key(e, k + 1)] {
            cache.slots[pos] = EvalEntry { key, value: 17 };
            assert_eq!(cache.get(e, k), 0);
        }
        cache.put(e, k, 42);
        assert_eq!(cache.get(e, k), 42);
        assert_eq!(cache.len(), 1);
        cache.clear();
        assert_eq!(cache.get(e, k), 0);
        assert_eq!(cache.len(), 0);
    }
}
