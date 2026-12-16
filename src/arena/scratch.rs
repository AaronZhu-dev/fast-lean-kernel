//! Tier-2 Thread-Local Scratch Bump Arena & Generation-Counter Map (Role 1 Exclusive Territory).
//!
//! Designed for zero-lock, zero-reallocation reuse across declarations on each worker thread.

use crate::kernel::defeq::DefEqValScratch;
use crate::kernel::infer::InferScratch;
use crate::kernel::whnf::{
    NbeEnvFrame, NbeFastCache, NbeInternTables, NbeLevelStore, NbeSpine, NbeVal, ReadbackScratch,
    WhnfEvalScratch,
};
use crate::types::{EnvId, ExprId, LevelId, SpineId, ValId};
use num_bigint::BigUint;
use rustc_hash::FxHasher;
use std::hash::{Hash, Hasher};
use std::num::NonZeroU32;

/// SplitMix64 finalizer ensuring uniform entropy in low bits for power-of-2 open addressing.
#[inline]
pub(crate) fn hash_key<K: Hash>(key: &K) -> usize {
    let mut h = FxHasher::default();
    key.hash(&mut h);
    let mut x = h.finish();
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^= x >> 31;
    x as usize
}

/// Carry a large key through a suspended computation without hashing it
/// again on insertion. The hash is independent of capacity and generation.
/// A probe always checks the full key, even after a resize or collision.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Prehashed<K> {
    key: K,
    hash: usize,
}

impl<K: Hash> Prehashed<K> {
    #[inline]
    pub(crate) fn new(key: K) -> Self {
        Self { hash: hash_key(&key), key }
    }

    #[inline]
    pub(crate) fn key(&self) -> &K {
        &self.key
    }
}

/// O(1)-clearable power-of-2 open-addressing hash map using `u32` generation counters.
///
/// Clearing increments `gen` in O(1) without touching `slots` (except on `u32` wraparound once
/// every ~4 billion clears). Supports both fixed-capacity (`with_capacity_pow2`) and bounded
/// growable (`with_growable_pow2`) modes.
#[derive(Clone, Debug)]
pub struct GenMap<K, V> {
    gen: NonZeroU32,
    len: usize,
    mask: usize,
    max_cap: usize,
    // Zero is never a live generation. Let Option use it for empty slots,
    // avoiding a separate discriminant on maps of plain integer handles.
    slots: Vec<Option<(NonZeroU32, K, V)>>,
}

impl<K: Eq, V> GenMap<K, V> {
    /// Allocate a fixed-capacity map whose slot count `cap` is a power of two (`cap >= 1`).
    pub fn with_capacity_pow2(cap: usize) -> Self {
        Self::with_growable_pow2(cap, cap)
    }

    /// Allocate a growable map starting at `init_cap` slots and doubling up to `max_cap` slots.
    pub fn with_growable_pow2(init_cap: usize, max_cap: usize) -> Self {
        assert!(
            init_cap.is_power_of_two(),
            "GenMap initial capacity must be a power of two"
        );
        assert!(
            max_cap.is_power_of_two(),
            "GenMap max capacity must be a power of two"
        );
        assert!(
            init_cap <= max_cap,
            "GenMap initial capacity ({init_cap}) must be <= max capacity ({max_cap})"
        );
        let mut slots = Vec::with_capacity(init_cap);
        slots.resize_with(init_cap, || None);
        Self {
            gen: NonZeroU32::MIN,
            len: 0,
            mask: init_cap - 1,
            max_cap,
            slots,
        }
    }

    /// Clear all entries in strict O(1) time by bumping the generation counter.
    #[inline]
    pub fn clear_o1(&mut self) {
        self.len = 0;
        if let Some(next) = self.gen.checked_add(1) {
            self.gen = next;
        } else {
            self.reset_on_wrap();
        }
    }

    #[cold]
    fn reset_on_wrap(&mut self) {
        self.gen = NonZeroU32::MIN;
        for s in &mut self.slots {
            *s = None;
        }
    }

    #[inline]
    pub fn generation(&self) -> u32 {
        self.gen.get()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Enumerate only live values; stale generations may contain recycled handles.
    pub(crate) fn values_current(&self) -> impl Iterator<Item = &V> {
        let slots = if self.len == 0 { &[][..] } else { &self.slots[..] };
        slots.iter().filter_map(move |slot| match slot {
            Some((generation, _, value)) if *generation == self.gen => Some(value),
            _ => None,
        })
    }

    /// Enumerate only live `(key, value)` pairs; stale generations may contain recycled handles.
    pub(crate) fn entries_current(&self) -> impl Iterator<Item = (&K, &V)> {
        let slots = if self.len == 0 { &[][..] } else { &self.slots[..] };
        slots.iter().filter_map(move |slot| match slot {
            Some((generation, key, value)) if *generation == self.gen => Some((key, value)),
            _ => None,
        })
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.slots.len()
    }

    /// Shrink back to `target_slots` (must be power of two `>= 1`) when capacity exceeds `max_slots`.
    pub fn shrink_to_if_gt(&mut self, max_slots: usize, target_slots: usize) {
        if self.slots.len() > max_slots {
            let cap = target_slots.min(self.max_cap).max(1);
            debug_assert!(cap.is_power_of_two());
            let mut slots = Vec::with_capacity(cap);
            slots.resize_with(cap, || None);
            self.slots = slots;
            self.mask = cap - 1;
            self.gen = NonZeroU32::MIN;
            self.len = 0;
        }
    }
}

impl<K: Eq + Hash, V> GenMap<K, V> {
    /// Retain current entries in place. Only keys beyond a deletion in
    /// the same probe cluster can need relocation.
    pub(crate) fn retain_current(&mut self, pred: impl Fn(&K, &V) -> bool) {
        if self.len == 0 {
            return;
        }
        let gen = self.gen;
        let mask = self.mask;
        let slots = &mut self.slots;
        // Start after an existing gap, so even a cluster crossing slot zero
        // is visited in probe order. A stale generation is also a gap.
        let Some(gap) = slots.iter().rposition(|s| !matches!(s, Some((g, ..)) if *g == gen)) else {
            // A full fixed table has no cluster boundary. Rebuild without
            // invoking the normal insertion policy (which can evict entries).
            if slots.iter().flatten().all(|(_, k, v)| pred(k, v)) {
                return;
            }
            let survivors: Vec<_> = slots.iter_mut().filter_map(Option::take)
                .filter(|(_, k, v)| pred(k, v)).collect();
            self.len = 0;
            for (_, k, v) in survivors {
                let result = self.try_insert(k, v);
                debug_assert!(matches!(result, Ok(None)));
            }
            return;
        };

        let mut dirty = false;
        for offset in 1..slots.len() {
            let i = (gap + offset) & mask;
            let Some((g, key, value)) = &slots[i] else {
                dirty = false;
                continue;
            };
            if *g != gen {
                dirty = false;
            } else if !pred(key, value) {
                slots[i] = None;
                self.len -= 1;
                dirty = true;
            } else if dirty {
                // This key was reachable before filtering. The first gap
                // from its home through i is either a deletion or i itself.
                let mut dst = hash_key(key) & mask;
                while dst != i && matches!(&slots[dst], Some((g, ..)) if *g == gen) {
                    dst = (dst + 1) & mask;
                }
                if dst != i {
                    slots[dst] = slots[i].take();
                }
            }
        }
    }

    /// Look up `key` in the current generation.
    #[inline]
    pub fn get(&self, key: &K) -> Option<&V> {
        // The first descent can visit many nodes before any result is
        // ready to cache. No key can match in an empty generation.
        if self.is_empty() {
            return None;
        }
        self.probe(key, hash_key(key))
    }

    #[cfg(test)]
    pub(crate) fn get_prehashed(&self, key: &Prehashed<K>) -> Option<&V> {
        self.probe(key.key(), key.hash)
    }

    #[inline]
    fn probe(&self, key: &K, hash: usize) -> Option<&V> {
        let cap = self.slots.len();
        let mut idx = hash & self.mask;
        for _ in 0..cap {
            match &self.slots[idx] {
                Some((g, k, v)) if *g == self.gen => {
                    if k == key {
                        return Some(v);
                    }
                    idx = (idx + 1) & self.mask;
                }
                // Empty or stale generation slot terminates the linear probe chain.
                _ => return None,
            }
        }
        None
    }

    /// Look up a mutable reference to the value for `key` in the current generation.
    #[inline]
    pub fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        let cap = self.slots.len();
        let mut idx = hash_key(key) & self.mask;
        for _ in 0..cap {
            let matches_current = match &self.slots[idx] {
                Some((g, k, _)) if *g == self.gen => {
                    if k == key {
                        true
                    } else {
                        idx = (idx + 1) & self.mask;
                        continue;
                    }
                }
                _ => return None,
            };
            if matches_current {
                return self.slots[idx].as_mut().map(|(_, _, v)| v);
            }
        }
        None
    }

    #[inline]
    pub fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }

    #[cold]
    fn grow(&mut self) {
        let old_cap = self.slots.len();
        let new_cap = (old_cap * 2).min(self.max_cap);
        if new_cap <= old_cap {
            return;
        }
        let new_mask = new_cap - 1;
        let mut new_slots = Vec::with_capacity(new_cap);
        new_slots.resize_with(new_cap, || None);
        let cur_gen = self.gen;
        for (g, k, v) in self.slots.drain(..).flatten() {
            if g == cur_gen {
                let mut idx = hash_key(&k) & new_mask;
                while new_slots[idx].is_some() {
                    idx = (idx + 1) & new_mask;
                }
                new_slots[idx] = Some((cur_gen, k, v));
            }
        }
        self.slots = new_slots;
        self.mask = new_mask;
    }

    #[inline]
    fn insert_would_rebuild(&self) -> bool {
        let cap = self.slots.len();
        if cap < self.max_cap {
            self.len * 2 >= cap
        } else {
            cap > 64 && self.len * 4 >= cap * 3
        }
    }

    /// Equivalent to a lookup followed by an insert on a miss. Return the
    /// value and whether it was allocated. Hits must never trigger growth or
    /// clear a generation, even at the load threshold.
    #[inline]
    pub(crate) fn get_or_insert_with(&mut self, key: K, make: impl FnOnce() -> V) -> (V, bool)
    where
        V: Copy,
    {
        let cap = self.slots.len();
        let hash = hash_key(&key);
        let mut idx = hash & self.mask;
        for _ in 0..cap {
            match &self.slots[idx] {
                Some((g, k, v)) if *g == self.gen => {
                    if *k == key {
                        return (*v, false);
                    }
                    idx = (idx + 1) & self.mask;
                }
                _ => {
                    if self.insert_would_rebuild() {
                        break;
                    }
                    let value = make();
                    self.slots[idx] = Some((self.gen, key, value));
                    self.len += 1;
                    return (value, true);
                }
            }
        }
        // Let insert handle growth, generation changes and full fixed tables.
        let value = make();
        self.insert_prehashed(Prehashed { key, hash }, value);
        (value, true)
    }

    /// Insert `(key, val)` into the current generation, returning the previous value if `key`
    /// already existed in this generation.
    ///
    /// Growable tables (`capacity < max_cap`) double in size when load reaches 50%. Once at
    /// `max_cap` (with `capacity > 64`), reaching 75% load triggers an O(1) generation clear
    /// before probing so cache lookups never degrade to full-table scans; smaller fixed-capacity
    /// tables evict the home slot for `key` when 100% full.
    #[inline]
    pub fn insert(&mut self, key: K, val: V) -> Option<V> {
        self.insert_prehashed(Prehashed::new(key), val)
    }

    #[inline]
    pub(crate) fn insert_prehashed(&mut self, entry: Prehashed<K>, val: V) -> Option<V> {
        let Prehashed { key, hash } = entry;
        if self.insert_would_rebuild() {
            if self.slots.len() < self.max_cap {
                self.grow();
            } else {
                self.clear_o1();
            }
        }
        let cap = self.slots.len();
        let start = hash & self.mask;
        let mut idx = start;
        for _ in 0..cap {
            match &mut self.slots[idx] {
                Some((g, k, v)) if *g == self.gen => {
                    if *k == key {
                        return Some(std::mem::replace(v, val));
                    }
                    idx = (idx + 1) & self.mask;
                }
                slot => {
                    *slot = Some((self.gen, key, val));
                    self.len += 1;
                    return None;
                }
            }
        }
        // Table is 100% full in current generation: evict home slot (keeps `self.gen` occupied,
        // preserving probe chains for all other keys).
        self.slots[start] = Some((self.gen, key, val));
        None
    }

    /// Exact insertion that refuses eviction when the fixed-capacity table is 100% full.
    #[inline]
    pub fn try_insert(&mut self, key: K, val: V) -> Result<Option<V>, (K, V)> {
        let cap = self.slots.len();
        let mut idx = hash_key(&key) & self.mask;
        for _ in 0..cap {
            match &mut self.slots[idx] {
                Some((g, k, v)) if *g == self.gen => {
                    if *k == key {
                        return Ok(Some(std::mem::replace(v, val)));
                    }
                    idx = (idx + 1) & self.mask;
                }
                slot => {
                    *slot = Some((self.gen, key, val));
                    self.len += 1;
                    return Ok(None);
                }
            }
        }
        Err((key, val))
    }
}

/// A bounded memo for large, copyable keys. Only the eight-byte index
/// is sparse. The collector scans a dense prefix of initialized entries.
#[derive(Clone, Debug)]
pub(crate) struct DenseMemo<K, V> {
    slots: Vec<MemoSlot>,
    entries: Vec<(K, V, u32)>,
    max_cap: usize,
    gen: u32,
    active: bool,
}

#[derive(Clone, Copy, Debug, Default)]
struct MemoSlot {
    gen: u32,
    index: u16,
    tag: u16,
}

impl<K: Copy + Eq, V: Copy> DenseMemo<K, V> {
    pub(crate) fn new(cap: usize, max_cap: usize) -> Self {
        assert!(cap.is_power_of_two() && cap <= max_cap);
        assert!(max_cap.is_power_of_two() && (128..=65536).contains(&max_cap));
        Self {
            slots: vec![MemoSlot::default(); cap],
            entries: Vec::new(),
            max_cap,
            gen: 1,
            active: false,
        }
    }

    #[inline]
    pub(crate) fn generation(&self) -> u32 {
        self.gen
    }

    #[inline]
    pub(crate) fn clear_o1(&mut self) {
        self.active = false;
        self.entries.clear();
        self.gen = self.gen.wrapping_add(1);
        if self.gen == 0 {
            self.slots.fill(MemoSlot::default());
            self.gen = 1;
        }
    }

    pub(crate) fn shrink_to_if_gt(&mut self, limit: usize, target: usize) {
        if self.slots.len() > limit {
            *self = Self::new(target, self.max_cap);
        }
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub(crate) fn entries_current(&self) -> impl Iterator<Item = (&K, &V)> {
        self.entries.iter().map(|(k, v, _)| (k, v))
    }

    pub(crate) fn retain_current(&mut self, pred: impl Fn(&K, &V) -> bool) {
        let old_len = self.entries.len();
        self.entries.retain(|(k, v, _)| pred(k, v));
        if old_len != self.entries.len() {
            // Suspended evaluations still own the current generation.
            self.reindex(self.slots.len());
        }
    }

    #[cold]
    fn reindex(&mut self, capacity: usize) {
        self.slots.clear();
        self.slots.resize(capacity, MemoSlot::default());
        let mask = capacity - 1;
        for (index, &(_, _, hash)) in self.entries.iter().enumerate() {
            let mut pos = hash as usize & mask;
            while self.slots[pos].gen == self.gen {
                pos = (pos + 1) & mask;
            }
            self.slots[pos] = MemoSlot {
                gen: self.gen,
                index: index as u16,
                tag: (hash >> 16) as u16,
            };
        }
    }

    /// The table never exceeds 75% occupancy. At most 16 low hash bits
    /// select the home slot, leaving 16 bits to reject most collisions
    /// without loading a key. Equality always uses the complete key.
    #[inline]
    fn probe(&self, key: &Prehashed<K>) -> Result<usize, usize> {
        let mask = self.slots.len() - 1;
        let mut pos = key.hash & mask;
        let tag = (key.hash >> 16) as u16;
        loop {
            let slot = self.slots[pos];
            if slot.gen != self.gen {
                return Err(pos);
            }
            let index = slot.index as usize;
            if tag == slot.tag && self.entries[index].0 == key.key {
                return Ok(index);
            }
            pos = (pos + 1) & mask;
        }
    }

    #[inline]
    pub(crate) fn get_prehashed(&mut self, key: &Prehashed<K>) -> Option<&V> {
        let index = self.probe(key).ok()?;
        self.active = true;
        Some(&self.entries[index].1)
    }

    /// Report hits and writes since the last collection. Tracing or
    /// rebuilding the index does not count as evaluator activity.
    pub(crate) fn take_activity(&mut self) -> bool {
        std::mem::take(&mut self.active)
    }

    #[inline]
    pub(crate) fn insert_prehashed(&mut self, key: Prehashed<K>, value: V) -> Option<V> {
        // Preserve GenMap's exact growth and generation boundaries, even
        // for an update after a recursive lookup.
        let cap = self.slots.len();
        let len = self.entries.len();
        if cap < self.max_cap && len * 2 >= cap {
            self.reindex(cap * 2);
        } else if cap == self.max_cap && len * 4 >= cap * 3 {
            self.clear_o1();
        }
        self.active = true;
        match self.probe(&key) {
            Ok(i) => Some(std::mem::replace(&mut self.entries[i].1, value)),
            Err(pos) => {
                let index = self.entries.len();
                if index == self.entries.capacity() {
                    // The last growth only needs three quarters of the
                    // maximum slot count. Avoid doubling the large payload.
                    let next = (index * 2).max(4).min(self.max_cap * 3 / 4);
                    self.entries.reserve_exact(next - index);
                }
                self.entries.push((key.key, value, key.hash as u32));
                self.slots[pos] = MemoSlot {
                    gen: self.gen,
                    index: index as u16,
                    tag: (key.hash >> 16) as u16,
                };
                None
            }
        }
    }
}

/// Lock-free bump-style typed pool with O(1) checkpoint/rollback and capacity-preserving `clear()`.
#[derive(Clone, Debug)]
pub struct ScratchPool<T> {
    items: Vec<T>,
}

impl<T> Default for ScratchPool<T> {
    fn default() -> Self {
        Self { items: Vec::new() }
    }
}

impl<T> ScratchPool<T> {
    pub fn with_capacity(cap: usize) -> Self {
        Self {
            items: Vec::with_capacity(cap),
        }
    }

    #[inline]
    pub fn alloc(&mut self, item: T) -> u32 {
        let idx = u32::try_from(self.items.len()).expect("ScratchPool capacity exceeded u32::MAX");
        self.items.push(item);
        idx
    }

    #[inline]
    pub fn alloc_slice(&mut self, slice: &[T]) -> (u32, u32)
    where
        T: Copy,
    {
        let start = u32::try_from(self.items.len()).expect("ScratchPool capacity exceeded u32::MAX");
        let len = u32::try_from(slice.len()).expect("ScratchPool slice length exceeded u32::MAX");
        self.items.extend_from_slice(slice);
        (start, len)
    }

    #[inline]
    pub fn get(&self, idx: u32) -> &T {
        &self.items[idx as usize]
    }

    #[inline]
    pub fn get_mut(&mut self, idx: u32) -> &mut T {
        &mut self.items[idx as usize]
    }

    #[inline]
    pub fn get_slice(&self, start: u32, len: u32) -> &[T] {
        let s = start as usize;
        &self.items[s..s + len as usize]
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.items.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    #[inline]
    pub fn mark(&self) -> usize {
        self.items.len()
    }

    #[inline]
    pub fn rollback(&mut self, mark: usize) {
        debug_assert!(mark <= self.items.len());
        self.items.truncate(mark);
    }

    #[inline]
    pub fn clear(&mut self) {
        self.items.clear();
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.items.capacity()
    }

    #[inline]
    pub fn shrink_to_if_gt(&mut self, max_cap: usize, target_cap: usize) {
        if self.items.capacity() > max_cap {
            self.items.clear();
            self.items.shrink_to(target_cap);
        }
    }
}

/// Checkpoint handle for `TypedBumpArena`.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct TypedBumpMark {
    pub vals: usize,
    pub envs: usize,
    pub spines: usize,
}

/// Environment storage can return either a borrowed frame or a decoded one.
pub trait EnvStorage<E> {
    type View<'a>: std::ops::Deref<Target = E> where Self: 'a, E: 'a;
    fn reserve_empty(cap: usize) -> Self;
    fn put(&mut self, slot: Option<u32>, frame: E) -> u32;
    fn view(&self, id: u32) -> Self::View<'_>;
    fn count(&self) -> usize;
    fn reserved(&self) -> usize;
    fn truncate_envs(&mut self, len: usize);
    fn trim_empty(&mut self);
}

impl<E> EnvStorage<E> for ScratchPool<E> {
    type View<'a> = &'a E where E: 'a;
    fn reserve_empty(cap: usize) -> Self { Self::with_capacity(cap) }
    #[inline]
    fn put(&mut self, slot: Option<u32>, frame: E) -> u32 {
        if let Some(id) = slot {
            *self.get_mut(id) = frame;
            id
        } else {
            self.alloc(frame)
        }
    }
    #[inline]
    fn view(&self, id: u32) -> &E { self.get(id) }
    fn count(&self) -> usize { self.len() }
    fn reserved(&self) -> usize { self.capacity() }
    fn truncate_envs(&mut self, len: usize) { self.rollback(len); }
    fn trim_empty(&mut self) { self.shrink_to_if_gt(65_536, 16_384); }
}

#[derive(Clone, Copy, Debug)]
pub struct EnvView(NbeEnvFrame);

impl std::ops::Deref for EnvView {
    type Target = NbeEnvFrame;
    #[inline]
    fn deref(&self) -> &Self::Target { &self.0 }
}

/// Each frame normally uses two words. Keep the full value handle and
/// encode the predecessor below the depth (all low bits set means empty).
/// If either field would overflow, split off the depths without relocating
/// the links. Both layouts keep the original slot indices, including holes.
#[derive(Clone, Debug)]
pub struct EnvFrames {
    links: Vec<(ValId, u32)>,
    depths: Vec<u32>,
}

impl EnvFrames {
    const SHIFT: u32 = 24;
    const MASK: u32 = (1 << Self::SHIFT) - 1;

    #[inline]
    fn unpack_prev(link: u32) -> u32 {
        let prev = link & Self::MASK;
        if prev == Self::MASK { u32::MAX } else { prev }
    }

    /// The caller established index < depth, so no traversed link is
    /// empty. Select the layout once and never fetch the depth column.
    #[inline]
    pub(crate) fn lookup(&self, env: EnvId, index: u32) -> ValId {
        self.links[self.ancestor(env, index).0 as usize].0
    }

    #[inline]
    pub(crate) fn ancestor(&self, env: EnvId, index: u32) -> EnvId {
        let mask = if self.depths.is_empty() { Self::MASK } else { u32::MAX };
        let mut id = env.0;
        for _ in 0..index {
            id = self.links[id as usize].1 & mask;
        }
        EnvId(id)
    }

    #[cold]
    fn widen(&mut self) {
        self.depths.reserve_exact(self.links.len() + 1);
        for (_, link) in &mut self.links {
            self.depths.push(*link >> Self::SHIFT);
            *link = Self::unpack_prev(*link);
        }
    }

    #[inline]
    pub fn len(&self) -> usize { self.links.len() }
    pub fn is_empty(&self) -> bool { self.links.is_empty() }
    pub fn capacity(&self) -> usize { self.links.capacity() }

    #[inline(never)]
    fn put_wide(&mut self, slot: Option<u32>, frame: NbeEnvFrame) -> u32 {
        if self.depths.is_empty() {
            self.widen();
        }
        let item = (frame.val, frame.prev.0);
        if let Some(id) = slot {
            self.links[id as usize] = item;
            self.depths[id as usize] = frame.len;
            id
        } else {
            let id = u32::try_from(self.links.len()).expect("EnvId space exhausted");
            self.links.push(item);
            self.depths.push(frame.len);
            id
        }
    }
}

impl EnvStorage<NbeEnvFrame> for EnvFrames {
    type View<'a> = EnvView;

    fn reserve_empty(cap: usize) -> Self {
        Self { links: Vec::with_capacity(cap), depths: Vec::new() }
    }

    #[inline]
    fn put(&mut self, slot: Option<u32>, frame: NbeEnvFrame) -> u32 {
        let prev = frame.prev.0.wrapping_add(1);
        if !self.depths.is_empty() || prev > Self::MASK || frame.len > (u32::MAX >> Self::SHIFT) {
            return self.put_wide(slot, frame);
        }
        let item = (frame.val, (frame.prev.0 & Self::MASK) | (frame.len << Self::SHIFT));
        if let Some(id) = slot {
            self.links[id as usize] = item;
            id
        } else {
            let id = u32::try_from(self.links.len()).expect("EnvId space exhausted");
            self.links.push(item);
            id
        }
    }

    #[inline]
    fn view(&self, id: u32) -> EnvView {
        let (val, link) = self.links[id as usize];
        let (prev, len) = if self.depths.is_empty() {
            (Self::unpack_prev(link), link >> Self::SHIFT)
        } else {
            (link, self.depths[id as usize])
        };
        EnvView(NbeEnvFrame { val, prev: EnvId(prev), len })
    }

    fn count(&self) -> usize { self.len() }
    fn reserved(&self) -> usize { self.capacity().max(self.depths.capacity()) }
    fn truncate_envs(&mut self, len: usize) {
        self.links.truncate(len);
        self.depths.truncate(len);
    }
    fn trim_empty(&mut self) {
        if self.links.capacity() > 65_536 { self.links.shrink_to(16_384); }
        if self.depths.is_empty() && self.depths.capacity() > 65_536 { self.depths = Vec::new(); }
    }
}

pub type NbeArena = TypedBumpArena<NbeVal, NbeEnvFrame, NbeSpine, EnvFrames>;

/// Generic lock-free thread-local bump arena for NbE `Val`/`Env`/`Spine` nodes.
///
/// Parameterized over Role 2's concrete node types while vending frozen `ValId`/`EnvId`/`SpineId`
/// handles from `crate::types`.
#[derive(Clone, Debug)]
pub struct TypedBumpArena<V, E, S, P = ScratchPool<E>> {
    pub vals: ScratchPool<V>,
    pub envs: P,
    marker: std::marker::PhantomData<E>,
    pub spines: ScratchPool<S>,
    reuse: ReuseSlots,
    prefix_writes: Vec<ValId>,
    // None after a write or rollback. Otherwise, the exclusive upper bound
    // of all spine IDs present at the end of the last re-interning walk.
    reintern_spine_bound: Option<u32>,
    allocations: u64,
}

pub(crate) const SMALL_NAT_COUNT: usize = 32;

/// Normal, immutable arena nodes pinned before any evaluator/rollback mark.
/// TcState installs them once per worker and preserves them across resets. They carry
/// no environment, universe substitution, delta mode, or mutable memo state.
impl NbeArena {
    pub(crate) fn init_small_nat_prefix(&mut self) {
        assert!(self.vals.is_empty(), "numeric prefix requires an empty arena");
        for n in 0..SMALL_NAT_COUNT as u64 {
            let id = self.alloc_val(NbeVal::LitNatSmall(n));
            debug_assert_eq!(id.0, n as u32);
        }
    }

    /// Clear declaration-local nodes and metadata without rebuilding immutable
    /// leaves. No retained value can refer into the cleared Env/Spine pools.
    pub(crate) fn reset_small_nat_arena(&mut self) {
        if self.vals.len() < SMALL_NAT_COUNT {
            // A caller can also clear the public bump arena independently.
            self.clear();
            self.init_small_nat_prefix();
        }
        self.clear_preserving_values(SMALL_NAT_COUNT);
        self.shrink_preserving_values(SMALL_NAT_COUNT);
    }

    #[inline]
    pub(crate) fn alloc_small_nat(&mut self, n: u64) -> ValId {
        // Never trust an index alone if a caller has cleared the public arena.
        if n < SMALL_NAT_COUNT as u64
            && matches!(self.vals.items.get(n as usize), Some(NbeVal::LitNatSmall(m)) if *m == n)
            && (self.reuse.write_floor >= SMALL_NAT_COUNT || self.reuse.vals.is_empty())
        {
            return ValId(n as u32);
        }
        self.alloc_val(NbeVal::LitNatSmall(n))
    }
}

/// Only groups containing reusable slots are stored. The highest set bit
/// of the last group is the next handle, as in an ascending free-ID vector.
/// Bases are absolute and can be unaligned at a nested invocation's floor.
#[derive(Clone, Debug, Default)]
pub(crate) struct FreeSlots {
    blocks: Vec<(u32, u32)>,
}

impl FreeSlots {
    #[inline]
    pub(crate) fn push_word(&mut self, base: usize, dead: u64) {
        let lo = dead as u32;
        let hi = (dead >> 32) as u32;
        if lo != 0 {
            self.blocks.push((base as u32, lo));
        }
        if hi != 0 {
            self.blocks.push(((base + 32) as u32, hi));
        }
    }

    #[inline]
    pub(crate) fn top_word(&self) -> Option<(u32, u32)> {
        self.blocks.last().copied()
    }

    /// The chain was allocated from the highest free bit down to head.
    /// Its first `count` IDs must include all saved set bits in the next
    /// `count` bit positions starting at head. Holes may reduce the number
    /// we can return cheaply. Never recreate an exhausted group.
    #[inline]
    pub(crate) fn return_run(&mut self, (base, saved): (u32, u32), head: u32, count: u32) {
        let Some((current, mask)) = self.blocks.last_mut() else { return };
        let bit = head.wrapping_sub(base);
        if *current == base && bit < 32 && saved & (1 << bit) != 0 {
            let span = 1u32.checked_shl(count).unwrap_or(0).wrapping_sub(1);
            *mask |= saved & (span << bit);
        }
    }

    #[inline]
    pub(crate) fn pop(&mut self) -> Option<u32> {
        let (base, mask) = self.blocks.last_mut()?;
        let bit = 31 - mask.leading_zeros();
        let id = *base + bit;
        *mask ^= 1 << bit;
        if *mask == 0 {
            self.blocks.pop();
        }
        Some(id)
    }

    #[inline]
    pub(crate) fn clear(&mut self) {
        self.blocks.clear();
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.blocks.is_empty()
    }

    fn truncate_at(&mut self, limit: usize) {
        while let Some((base, mask)) = self.blocks.last_mut() {
            if (*base as usize) < limit {
                let keep = limit - *base as usize;
                if keep >= 32 {
                    return;
                }
                *mask &= (1 << keep) - 1;
                if *mask != 0 {
                    return;
                }
            }
            self.blocks.pop();
        }
    }

    #[cfg(test)]
    pub(crate) fn contains(&self, id: &u32) -> bool {
        self.blocks.iter().any(|&(base, mask)| {
            let bit = id.wrapping_sub(base);
            bit < 32 && mask & (1 << bit) != 0
        })
    }
}

/// Free handles belong to one evaluator invocation only. Nested evaluators
/// suspend the outer lists so they cannot reuse slots below their rollback mark.
#[derive(Clone, Debug, Default)]
pub(crate) struct ReuseSlots {
    pub vals: FreeSlots,
    pub envs: FreeSlots,
    pub spines: FreeSlots,
    write_floor: usize,
    write_start: usize,
}

impl<V, E, S, P: EnvStorage<E>> Default for TypedBumpArena<V, E, S, P> {
    fn default() -> Self {
        Self::new()
    }
}

impl<V, E, S, P: EnvStorage<E>> TypedBumpArena<V, E, S, P> {
    pub fn new() -> Self {
        Self::with_capacities(1024, 512, 512)
    }

    pub fn with_capacities(vals_cap: usize, envs_cap: usize, spines_cap: usize) -> Self {
        Self {
            vals: ScratchPool::with_capacity(vals_cap),
            envs: P::reserve_empty(envs_cap),
            marker: std::marker::PhantomData,
            spines: ScratchPool::with_capacity(spines_cap),
            reuse: ReuseSlots::default(),
            prefix_writes: Vec::new(),
            reintern_spine_bound: None,
            allocations: 0,
        }
    }

    #[inline]
    pub fn alloc_val(&mut self, v: V) -> ValId {
        self.allocations = self.allocations.wrapping_add(1);
        ValId(if let Some(id) = self.reuse.vals.pop() {
            *self.vals.get_mut(id) = v;
            id
        } else { self.vals.alloc(v) })
    }

    #[inline]
    pub fn get_val(&self, id: ValId) -> &V {
        self.vals.get(id.0)
    }

    #[inline]
    pub fn get_val_mut(&mut self, id: ValId) -> &mut V {
        self.reintern_spine_bound = None;
        // Forcing a thunk can create an old-to-new edge. Remember these writes
        // for all enclosing evaluators; environments and spines are immutable.
        if (id.0 as usize) < self.reuse.write_floor {
            self.prefix_writes.push(id);
        }
        self.vals.get_mut(id.0)
    }

    /// Overwrite an existing value slot after the caller has already checked
    /// `NbeInternTables::before_thunk_write(id)`. Avoids invalidating unrelated
    /// cached re-interning mappings on every thunk force.
    #[inline]
    pub(crate) fn overwrite_val_preserving_reintern(&mut self, id: ValId, val: V) {
        if (id.0 as usize) < self.reuse.write_floor {
            self.prefix_writes.push(id);
        }
        *self.vals.get_mut(id.0) = val;
    }

    #[inline]
    pub fn alloc_env(&mut self, e: E) -> EnvId {
        self.allocations = self.allocations.wrapping_add(1);
        EnvId(self.envs.put(self.reuse.envs.pop(), e))
    }

    #[inline]
    pub fn get_env(&self, id: EnvId) -> P::View<'_> {
        self.envs.view(id.0)
    }

    #[inline]
    pub fn alloc_spine(&mut self, s: S) -> SpineId {
        self.allocations = self.allocations.wrapping_add(1);
        SpineId(if let Some(id) = self.reuse.spines.pop() {
            *self.spines.get_mut(id) = s;
            id
        } else { self.spines.alloc(s) })
    }

    pub(crate) fn allocations(&self) -> u64 { self.allocations }

    #[inline]
    pub(crate) fn reintern_dirty(&self) -> bool {
        self.reintern_spine_bound.is_none()
    }

    #[inline]
    pub(crate) fn mark_reintern_clean(&mut self) {
        self.reintern_spine_bound = u32::try_from(self.spines.len()).ok();
    }

    #[inline]
    pub(crate) fn rollback_spines(&mut self, floor: usize) {
        // Popping only a newly allocated suffix cannot affect earlier DAGs.
        // Invalidate before any older ID can be allocated again.
        if self.reintern_spine_bound.is_some_and(|end| floor < end as usize) {
            self.reintern_spine_bound = None;
        }
        self.spines.rollback(floor);
    }

    pub(crate) fn begin_reuse_scope(&mut self) -> ReuseSlots {
        let previous = std::mem::take(&mut self.reuse);
        self.reuse.write_floor = self.vals.len();
        self.reuse.write_start = self.prefix_writes.len();
        previous
    }

    pub(crate) fn end_reuse_scope(&mut self, previous: ReuseSlots) {
        // Preserve inner writes to an outer prefix, compacting only the child
        // tail so enclosing collectors' journal marks remain valid.
        let start = self.reuse.write_start.min(self.prefix_writes.len());
        let mut out = start;
        for i in start..self.prefix_writes.len() {
            let id = self.prefix_writes[i];
            if (id.0 as usize) < previous.write_floor {
                self.prefix_writes[out] = id;
                out += 1;
            }
        }
        self.prefix_writes.truncate(out);
        self.reuse = previous;
    }

    pub(crate) fn mutation_mark(&self) -> usize { self.prefix_writes.len() }

    pub(crate) fn prefix_writes_since(&self, mark: usize) -> &[ValId] {
        let mark = mark.min(self.prefix_writes.len());
        &self.prefix_writes[mark..]
    }

    pub(crate) fn reuse_slots(&mut self) -> &mut ReuseSlots { &mut self.reuse }

    #[inline]
    pub fn get_spine(&self, id: SpineId) -> &S {
        self.spines.get(id.0)
    }

    #[inline]
    pub fn mark(&self) -> TypedBumpMark {
        TypedBumpMark {
            vals: self.vals.mark(),
            envs: self.envs.count(),
            spines: self.spines.mark(),
        }
    }

    #[inline]
    pub fn rollback(&mut self, mark: TypedBumpMark) {
        self.reintern_spine_bound = None;
        let old_start = self.reuse.write_start.min(self.prefix_writes.len());
        let mut new_start = 0usize;
        let mut out = 0usize;
        for i in 0..self.prefix_writes.len() {
            let id = self.prefix_writes[i];
            if (id.0 as usize) < mark.vals {
                self.prefix_writes[out] = id;
                out += 1;
                if i < old_start {
                    new_start += 1;
                }
            }
        }
        self.prefix_writes.truncate(out);
        self.reuse.write_floor = self.reuse.write_floor.min(mark.vals);
        self.reuse.write_start = new_start;
        self.reuse.vals.truncate_at(mark.vals);
        self.reuse.envs.truncate_at(mark.envs);
        self.reuse.spines.truncate_at(mark.spines);
        self.vals.rollback(mark.vals);
        self.envs.truncate_envs(mark.envs);
        self.spines.rollback(mark.spines);
    }

    #[inline]
    pub fn clear(&mut self) {
        self.clear_preserving_values(0);
    }

    // A nonempty prefix is permitted only for immutable scalar leaves with no
    // cross-pool references, installed before any invocation-local marks.
    #[inline]
    fn clear_preserving_values(&mut self, keep: usize) {
        self.reintern_spine_bound = None;
        debug_assert!(keep <= self.vals.len());
        self.reuse.vals.clear();
        self.prefix_writes.clear();
        self.reuse.envs.clear();
        self.reuse.spines.clear();
        self.reuse.write_floor = 0;
        self.reuse.write_start = 0;
        self.vals.rollback(keep);
        self.envs.truncate_envs(0);
        self.spines.clear();
    }

    pub fn shrink_if_bloated(&mut self) {
        self.shrink_preserving_values(0);
    }

    fn shrink_preserving_values(&mut self, keep: usize) {
        // If any backing pool exceeds the threshold and will be cleared/shrunk,
        // clear all three pools and reuse/journal metadata together so no surviving
        // Env/Spine/Val holds dangling cross-pool handles (`ValId`/`EnvId`/`SpineId`).
        if self.vals.capacity() > 65_536
            || self.envs.reserved() > 65_536
            || self.spines.capacity() > 65_536
        {
            self.clear_preserving_values(keep);
            if self.vals.capacity() > 65_536 {
                self.vals.items.shrink_to(16_384);
            }
            self.envs.trim_empty();
            self.spines.shrink_to_if_gt(65_536, 16_384);
        }
        if self.prefix_writes.capacity() > 65_536 {
            self.prefix_writes.clear();
            self.reuse.write_start = 0;
            self.prefix_writes.shrink_to(16_384);
        }
        for free in [&mut self.reuse.vals, &mut self.reuse.envs, &mut self.reuse.spines] {
            if free.blocks.capacity() > 2_048 {
                free.clear();
                free.blocks.shrink_to(512);
            }
        }
    }
}

/// Checkpoint handle for `ScratchArena` bump buffers.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct ScratchMark {
    pub expr_len: usize,
    pub level_len: usize,
    pub val_len: usize,
    pub byte_len: usize,
}

/// Thread-local lock-free scratch workspace reused across declarations on a worker thread.
///
/// Combines reusable bump buffers (with O(1) mark/rollback) and O(1)-clearable `GenMap` caches.
#[derive(Debug)]
pub struct ScratchArena {
    /// Reusable scratch storage for temporary `ExprId` sequences (args, spines, local ctx).
    pub expr_buf: Vec<ExprId>,
    /// Reusable scratch storage for temporary `LevelId` sequences (universe instantiation).
    pub level_buf: Vec<LevelId>,
    /// Reusable scratch storage for temporary `ValId` sequences (NbE envs/spines).
    pub val_buf: Vec<ValId>,
    /// Reusable raw byte bump buffer for scratch encoding/serialization.
    pub bytes: Vec<u8>,
    /// Externalized `BigUint` pool backing `NbeVal::LitNatBig(u32)` so `NbeVal: Copy`.
    pub big_nats: Vec<BigUint>,
    /// Invocation-local cold slots; suspended together with nested NbE reuse.
    pub(crate) big_nat_free: Vec<u32>,
    /// Cumulative allocation pressure, rounded to 64-bit limbs. This counts
    /// used digits, not BigUint's private allocator capacity; never reset by
    /// rollback so nested evaluators can independently measure their delta.
    pub(crate) big_nat_allocated_bytes: u64,
    /// O(1)-clearable local definitional-equality cache.
    pub defeq_cache: GenMap<(u32, u32), bool>,
    /// O(1)-clearable local WHNF reduction cache.
    pub whnf_cache: GenMap<u32, u32>,
    /// O(1)-clearable local type-inference cache (closed, zero-level-param expressions;
    /// persists across consecutive monotonic declarations until memory threshold).
    pub infer_cache: GenMap<u32, u32>,
    /// O(1)-clearable local type-inference cache for closed level-polymorphic expressions
    /// (`HAS_FVAR == 0 && HAS_LEVEL_PARAM != 0`); cleared O(1) whenever `allowed_level_params` changes.
    pub(crate) infer_poly_cache: GenMap<u32, u32>,
    /// O(1)-clearable per-declaration type-inference cache for open expressions (`HAS_FVAR != 0`);
    /// cleared O(1) at every declaration boundary so dead FVars never bloat persistent caches.
    pub(crate) infer_local_cache: GenMap<u32, u32>,
    /// O(1)-clearable per-declaration WHNF cache for open expressions (`HAS_FVAR != 0`).
    pub(crate) whnf_local_cache: GenMap<u32, u32>,
    /// O(1)-clearable per-declaration DefEq cache for open expression pairs (`HAS_FVAR != 0`).
    pub(crate) defeq_local_cache: GenMap<(u32, u32), bool>,
    /// O(1)-clearable persistent closed zero-level-param `is_prop` cache.
    pub(crate) prop_cache: GenMap<u32, bool>,
    /// O(1)-clearable persistent closed zero-level-param unchecked (`infer_type_only`) cache.
    /// Strictly isolated from `infer_cache` so unchecked types NEVER satisfy full `infer_type`.
    pub(crate) infer_only_cache: GenMap<u32, u32>,
    /// O(1)-clearable level-polymorphic unchecked (`infer_type_only`) cache; cleared on `clear_poly`.
    pub(crate) infer_only_poly_cache: GenMap<u32, u32>,
    /// O(1)-clearable per-declaration open-FVar unchecked (`infer_type_only`) cache.
    pub(crate) infer_only_local_cache: GenMap<u32, u32>,
    /// O(1)-clearable persistent closed zero-level-param checked-binder memo (`expr -> expected_ty`).
    pub(crate) checked_binders: GenMap<u32, u32>,
    /// O(1)-clearable level-polymorphic checked-binder memo; cleared on `clear_poly`.
    pub(crate) checked_binders_poly: GenMap<u32, u32>,
    /// O(1)-clearable per-declaration open-FVar checked-binder memo.
    pub(crate) checked_binders_local: GenMap<u32, u32>,
    /// Reusable pair buffer for value-level `defeq` iterative congruence frames.
    pub(crate) defeq_val_pair_buf: Vec<(ValId, ValId)>,
    // Nested evaluators need independent ownership. Move only a pointer
    // on each checkout and return, keeping the stacks and memo maps in place.
    #[allow(clippy::vec_box)]
    pub(crate) whnf_eval_pool: Vec<Box<WhnfEvalScratch>>,
    /// Pool of reusable NbE readback scratch workspaces (re-entrancy safe).
    pub(crate) rb_pool: Vec<ReadbackScratch>,
    /// Pool of reusable value-level DefEq scratch workspaces (re-entrancy safe).
    pub(crate) defeq_val_pool: Vec<DefEqValScratch>,
    /// Pool of reusable type-inference scratch workspaces (re-entrancy safe).
    pub(crate) infer_pool: Vec<InferScratch>,
    /// Compact inline/interned universe level slice & substitution store for NbE.
    pub(crate) nbe_levels: NbeLevelStore,
    /// Worker-local pre-analyzed fast-dispatch cache for safe definitions and recursor rules.
    pub(crate) nbe_fast_cache: NbeFastCache,
    /// O(1)-clearable local structural hash-consing tables for NbE `Val`/`Env`/`Spine` nodes.
    pub(crate) nbe_intern: NbeInternTables,
    reset_count: u64,
}

impl Default for ScratchArena {
    fn default() -> Self {
        Self::new()
    }
}

impl ScratchArena {
    pub const DEFAULT_DEFEQ_CAP: usize = 1 << 14; // 16384 slots
    pub const DEFAULT_WHNF_CAP: usize = 1 << 13; // 8192 slots
    pub const DEFAULT_INFER_CAP: usize = 1 << 13; // 8192 slots

    pub fn new() -> Self {
        Self {
            expr_buf: Vec::with_capacity(256),
            level_buf: Vec::with_capacity(64),
            val_buf: Vec::with_capacity(256),
            bytes: Vec::with_capacity(4096),
            big_nats: Vec::new(),
            big_nat_free: Vec::new(),
            big_nat_allocated_bytes: 0,
            defeq_cache: GenMap::with_growable_pow2(1 << 14, 1 << 21),
            whnf_cache: GenMap::with_growable_pow2(1 << 13, 1 << 20),
            infer_cache: GenMap::with_growable_pow2(1 << 14, 1 << 21),
            infer_poly_cache: GenMap::with_growable_pow2(1 << 10, 1 << 18),
            infer_local_cache: GenMap::with_growable_pow2(1 << 10, 1 << 18),
            whnf_local_cache: GenMap::with_growable_pow2(1 << 9, 1 << 17),
            defeq_local_cache: GenMap::with_growable_pow2(1 << 10, 1 << 18),
            prop_cache: GenMap::with_growable_pow2(1 << 8, 1 << 18),
            infer_only_cache: GenMap::with_growable_pow2(1 << 11, 1 << 20),
            infer_only_poly_cache: GenMap::with_growable_pow2(1 << 9, 1 << 18),
            infer_only_local_cache: GenMap::with_growable_pow2(1 << 9, 1 << 18),
            checked_binders: GenMap::with_growable_pow2(1 << 11, 1 << 20),
            checked_binders_poly: GenMap::with_growable_pow2(1 << 9, 1 << 18),
            checked_binders_local: GenMap::with_growable_pow2(1 << 9, 1 << 18),
            defeq_val_pair_buf: Vec::with_capacity(64),
            whnf_eval_pool: Vec::new(),
            rb_pool: Vec::new(),
            defeq_val_pool: Vec::new(),
            infer_pool: Vec::new(),
            nbe_levels: NbeLevelStore::new(),
            nbe_fast_cache: NbeFastCache::new(),
            nbe_intern: NbeInternTables::new(),
            reset_count: 0,
        }
    }

    pub fn with_cache_capacities(defeq_cap: usize, whnf_cap: usize, infer_cap: usize) -> Self {
        Self {
            expr_buf: Vec::with_capacity(256),
            level_buf: Vec::with_capacity(64),
            val_buf: Vec::with_capacity(256),
            bytes: Vec::with_capacity(4096),
            big_nats: Vec::new(),
            big_nat_free: Vec::new(),
            big_nat_allocated_bytes: 0,
            defeq_cache: GenMap::with_capacity_pow2(defeq_cap),
            whnf_cache: GenMap::with_capacity_pow2(whnf_cap),
            infer_cache: GenMap::with_capacity_pow2(infer_cap),
            infer_poly_cache: GenMap::with_capacity_pow2(infer_cap.max(16)),
            infer_local_cache: GenMap::with_capacity_pow2(infer_cap.max(16)),
            whnf_local_cache: GenMap::with_capacity_pow2(whnf_cap.max(16)),
            defeq_local_cache: GenMap::with_capacity_pow2(defeq_cap.max(16)),
            prop_cache: GenMap::with_capacity_pow2(infer_cap.max(16)),
            infer_only_cache: GenMap::with_capacity_pow2(infer_cap.max(16)),
            infer_only_poly_cache: GenMap::with_capacity_pow2(infer_cap.max(16)),
            infer_only_local_cache: GenMap::with_capacity_pow2(infer_cap.max(16)),
            checked_binders: GenMap::with_capacity_pow2(infer_cap.max(16)),
            checked_binders_poly: GenMap::with_capacity_pow2(infer_cap.max(16)),
            checked_binders_local: GenMap::with_capacity_pow2(infer_cap.max(16)),
            defeq_val_pair_buf: Vec::with_capacity(64),
            whnf_eval_pool: Vec::new(),
            rb_pool: Vec::new(),
            defeq_val_pool: Vec::new(),
            infer_pool: Vec::new(),
            nbe_levels: NbeLevelStore::new(),
            nbe_fast_cache: NbeFastCache::new(),
            nbe_intern: NbeInternTables::new(),
            reset_count: 0,
        }
    }

    #[inline]
    pub(crate) fn alloc_big_nat(&mut self, value: BigUint) -> u32 {
        let bytes = value.bits().div_ceil(64).saturating_mul(8);
        self.big_nat_allocated_bytes = self.big_nat_allocated_bytes.wrapping_add(bytes);
        if let Some(id) = self.big_nat_free.pop() {
            self.big_nats[id as usize] = value;
            id
        } else {
            let id = u32::try_from(self.big_nats.len()).expect("ScratchArena::big_nats overflow");
            self.big_nats.push(value);
            id
        }
    }

    /// Snapshot current bump-buffer lengths for O(1) scoped rollback.
    #[inline]
    pub fn mark(&self) -> ScratchMark {
        ScratchMark {
            expr_len: self.expr_buf.len(),
            level_len: self.level_buf.len(),
            val_len: self.val_buf.len(),
            byte_len: self.bytes.len(),
        }
    }

    /// Roll back all bump buffers to a previously captured `ScratchMark`.
    #[inline]
    pub fn rollback(&mut self, mark: ScratchMark) {
        debug_assert!(mark.expr_len <= self.expr_buf.len());
        debug_assert!(mark.level_len <= self.level_buf.len());
        debug_assert!(mark.val_len <= self.val_buf.len());
        debug_assert!(mark.byte_len <= self.bytes.len());
        self.expr_buf.truncate(mark.expr_len);
        self.level_buf.truncate(mark.level_len);
        self.val_buf.truncate(mark.val_len);
        self.bytes.truncate(mark.byte_len);
    }

    /// Clear all `GenMap` caches in strict O(1) time.
    #[inline]
    pub fn clear_caches_o1(&mut self) {
        self.defeq_cache.clear_o1();
        self.whnf_cache.clear_o1();
        self.infer_cache.clear_o1();
        self.infer_poly_cache.clear_o1();
        self.infer_local_cache.clear_o1();
        self.whnf_local_cache.clear_o1();
        self.defeq_local_cache.clear_o1();
        self.prop_cache.clear_o1();
        self.infer_only_cache.clear_o1();
        self.infer_only_poly_cache.clear_o1();
        self.infer_only_local_cache.clear_o1();
        self.checked_binders.clear_o1();
        self.checked_binders_poly.clear_o1();
        self.checked_binders_local.clear_o1();
    }

    /// Reset transient bump buffers and per-declaration open-FVar caches while retaining
    /// persistent closed-term `infer_cache`/`whnf_cache`/`defeq_cache`/`prop_cache` across
    /// consecutive monotonic declarations. Clears `infer_poly_cache` in O(1) iff `clear_poly`.
    #[inline]
    pub fn reset_for_monotonic_decl(&mut self, clear_poly: bool) {
        self.expr_buf.clear();
        self.level_buf.clear();
        self.val_buf.clear();
        self.bytes.clear();
        self.big_nats.clear();
        self.big_nat_free.clear();
        self.defeq_val_pair_buf.clear();
        self.nbe_levels.clear();
        self.nbe_intern.clear_o1();
        self.nbe_intern.enabled = true;
        self.infer_local_cache.clear_o1();
        self.infer_only_local_cache.clear_o1();
        self.checked_binders_local.clear_o1();
        self.whnf_local_cache.clear_o1();
        self.defeq_local_cache.clear_o1();
        if clear_poly {
            self.infer_poly_cache.clear_o1();
            self.infer_only_poly_cache.clear_o1();
            self.checked_binders_poly.clear_o1();
        }
        self.reset_count += 1;
    }

    /// Reset all scratch buffers (keeping capacity) and clear all `GenMap` caches in O(1).
    #[inline]
    pub fn reset_o1(&mut self) {
        self.expr_buf.clear();
        self.level_buf.clear();
        self.val_buf.clear();
        self.bytes.clear();
        self.big_nats.clear();
        self.big_nat_free.clear();
        self.defeq_val_pair_buf.clear();
        self.nbe_levels.clear();
        self.nbe_intern.clear_o1();
        self.nbe_intern.enabled = true;
        self.clear_caches_o1();
        self.reset_count += 1;
    }

    /// Shrink thread-local scratch buffers and `GenMap` tables if a single extreme declaration
    /// bloated them past steady-state bounds.
    pub fn shrink_if_bloated(&mut self) {
        if self.expr_buf.capacity() > 65_536 {
            self.expr_buf.clear();
            self.expr_buf.shrink_to(16_384);
        }
        if self.level_buf.capacity() > 65_536 {
            self.level_buf.clear();
            self.level_buf.shrink_to(16_384);
        }
        if self.val_buf.capacity() > 65_536 {
            self.val_buf.clear();
            self.val_buf.shrink_to(16_384);
        }
        if self.bytes.capacity() > 65_536 {
            self.bytes.clear();
            self.bytes.shrink_to(16_384);
        }
        if self.big_nats.capacity() > 4_096 {
            self.big_nats.clear();
            self.big_nat_free.clear();
            self.big_nats.shrink_to(1_024);
        }
        if self.big_nat_free.capacity() > 4_096 {
            self.big_nat_free.shrink_to(1_024);
        }
        if self.defeq_val_pair_buf.capacity() > 65_536 {
            self.defeq_val_pair_buf.clear();
            self.defeq_val_pair_buf.shrink_to(16_384);
        }
        self.nbe_levels.shrink_if_bloated();
        self.nbe_intern.shrink_if_bloated();
        self.nbe_fast_cache.shrink_if_bloated();
        self.defeq_cache.shrink_to_if_gt(1 << 17, 1 << 14);
        self.whnf_cache.shrink_to_if_gt(1 << 17, 1 << 13);
        self.infer_cache.shrink_to_if_gt(1 << 17, 1 << 14);
        self.infer_poly_cache.shrink_to_if_gt(1 << 16, 1 << 10);
        self.infer_local_cache.shrink_to_if_gt(1 << 16, 1 << 10);
        self.whnf_local_cache.shrink_to_if_gt(1 << 16, 1 << 9);
        self.defeq_local_cache.shrink_to_if_gt(1 << 16, 1 << 10);
        self.prop_cache.shrink_to_if_gt(1 << 16, 1 << 8);
        self.infer_only_cache.shrink_to_if_gt(1 << 17, 1 << 11);
        self.infer_only_poly_cache.shrink_to_if_gt(1 << 16, 1 << 9);
        self.infer_only_local_cache.shrink_to_if_gt(1 << 16, 1 << 9);
        self.checked_binders.shrink_to_if_gt(1 << 17, 1 << 11);
        self.checked_binders_poly.shrink_to_if_gt(1 << 16, 1 << 9);
        self.checked_binders_local.shrink_to_if_gt(1 << 16, 1 << 9);
        if self.whnf_eval_pool.len() > 2 {
            self.whnf_eval_pool.truncate(2);
        }
        for s in &mut self.whnf_eval_pool {
            s.shrink_if_bloated();
        }
        if self.rb_pool.len() > 2 {
            self.rb_pool.truncate(2);
        }
        for s in &mut self.rb_pool {
            s.shrink_if_bloated();
        }
        if self.defeq_val_pool.len() > 2 {
            self.defeq_val_pool.truncate(2);
        }
        for s in &mut self.defeq_val_pool {
            s.shrink_if_bloated();
        }
        if self.infer_pool.len() > 2 {
            self.infer_pool.truncate(2);
        }
        for s in &mut self.infer_pool {
            s.shrink_if_bloated();
        }
    }

    #[inline]
    pub(crate) fn take_whnf_eval_scratch(&mut self) -> Box<WhnfEvalScratch> {
        self.whnf_eval_pool.pop().unwrap_or_else(|| Box::new(WhnfEvalScratch::new()))
    }

    #[inline]
    pub(crate) fn return_whnf_eval_scratch(&mut self, mut ws: Box<WhnfEvalScratch>) {
        ws.clear_o1();
        if self.whnf_eval_pool.len() < 8 {
            self.whnf_eval_pool.push(ws);
        }
    }

    #[inline]
    pub(crate) fn take_rb_scratch(&mut self) -> ReadbackScratch {
        self.rb_pool.pop().unwrap_or_else(ReadbackScratch::new)
    }

    #[inline]
    pub(crate) fn return_rb_scratch(&mut self, mut rs: ReadbackScratch) {
        rs.clear();
        if self.rb_pool.len() < 8 {
            self.rb_pool.push(rs);
        }
    }

    #[inline]
    pub(crate) fn take_defeq_val_scratch(&mut self) -> DefEqValScratch {
        self.defeq_val_pool.pop().unwrap_or_else(DefEqValScratch::new)
    }

    #[inline]
    pub(crate) fn return_defeq_val_scratch(&mut self, mut ds: DefEqValScratch) {
        ds.clear_o1();
        if self.defeq_val_pool.len() < 8 {
            self.defeq_val_pool.push(ds);
        }
    }

    #[inline]
    pub(crate) fn take_infer_scratch(&mut self) -> InferScratch {
        self.infer_pool.pop().unwrap_or_else(InferScratch::new)
    }

    #[inline]
    pub(crate) fn return_infer_scratch(&mut self, mut is: InferScratch) {
        is.clear();
        if self.infer_pool.len() < 8 {
            self.infer_pool.push(is);
        }
    }

    #[inline]
    pub fn reset_count(&self) -> u64 {
        self.reset_count
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dense_memo_matches_gen_map_on_collisions_and_reuse() {
        #[derive(Copy, Clone, Eq, PartialEq)]
        struct Collision(u32);
        impl Hash for Collision {
            fn hash<H: Hasher>(&self, h: &mut H) {
                h.write_u32(self.0 % 3);
            }
        }

        let mut dense = DenseMemo::new(4, 128);
        let mut reference = GenMap::with_growable_pow2(4, 128);
        for i in 0..480 {
            let key = Prehashed::new(Collision((i * 17) % 113));
            let old = reference.insert_prehashed(key, i);
            assert_eq!(dense.insert_prehashed(key, i), old);
            if i % 13 == 0 {
                assert_eq!(dense.insert_prehashed(key, i + 1), reference.insert_prehashed(key, i + 1));
            }
            if i % 57 == 0 {
                let keep = |k: &Collision, _: &u32| k.0 % 4 != 1;
                dense.retain_current(keep);
                reference.retain_current(keep);
            }
            assert_eq!(dense.generation(), reference.generation());
            assert_eq!(dense.entries_current().count(), reference.len());
            for n in 0..113 {
                let query = Prehashed::new(Collision(n));
                assert_eq!(dense.get_prehashed(&query), reference.get_prehashed(&query));
            }
        }
        assert!(dense.generation() > 1);
        dense.shrink_to_if_gt(64, 4);
        assert_eq!(dense.slots.len(), 4);
        assert!(dense.is_empty());
        assert_eq!(dense.entries.capacity(), 0);
    }

    #[test]
    fn dense_memo_wrap_and_reindex_cannot_revive_stale_slots() {
        let mut map = DenseMemo::new(2, 128);
        let first = Prehashed::new(1u32);
        map.insert_prehashed(first, 11);
        map.gen = u32::MAX;
        map.clear_o1();
        assert_eq!(map.generation(), 1);
        assert_eq!(map.get_prehashed(&first), None);
        for n in 2..70 {
            map.insert_prehashed(Prehashed::new(n), n);
        }
        let generation = map.generation();
        map.retain_current(|_, _| false);
        assert_eq!(map.generation(), generation);
        assert!(map.is_empty());
        for n in 1..70 {
            assert_eq!(map.get_prehashed(&Prehashed::new(n)), None);
        }
        assert_eq!(map.insert_prehashed(first, 22), None);
        assert_eq!(map.get_prehashed(&first), Some(&22));
    }

    #[test]
    fn retain_current_preserves_wrapping_clusters_and_stale_gaps() {
        let keys: Vec<u32> = (0..).filter(|k| hash_key(k) & 7 == 6).take(8).collect();
        let mut map = GenMap::with_capacity_pow2(8);
        for n in 1..=8 {
            for keep in 0..(1u32 << n) {
                map.clear_o1();
                for (i, &k) in keys.iter().take(n).enumerate() {
                    map.insert(k, i);
                }
                let gen = map.generation();
                map.retain_current(|_, &i| keep & (1 << i) != 0);
                assert_eq!(map.generation(), gen);
                assert_eq!(map.len(), keep.count_ones() as usize);
                for (i, k) in keys.iter().enumerate() {
                    assert_eq!(map.get(k).copied(), (keep & (1 << i) != 0).then_some(i));
                }
                for (i, &k) in keys.iter().enumerate() {
                    assert_eq!(map.try_insert(k, i), Ok((keep & (1 << i) != 0).then_some(i)));
                }
            }
        }
    }

    #[test]
    fn prehashed_entries_survive_collisions_growth_and_clear() {
        #[derive(Clone, Copy, PartialEq, Eq)]
        struct Collision(u32);
        impl std::hash::Hash for Collision {
            fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
                h.write_u32(1);
            }
        }
        let mut map = GenMap::with_growable_pow2(2, 128);
        let delayed = Prehashed::new(Collision(100));
        assert_eq!(map.get_prehashed(&delayed), None);
        for i in 0..48 {
            assert_eq!(map.insert(Collision(i), i), None);
        }
        assert_eq!(map.insert_prehashed(delayed, 1), None);
        assert_eq!(map.insert_prehashed(delayed, 2), Some(1));
        assert_eq!(map.get(&Collision(100)), Some(&2));
        for i in 0..48 {
            assert_eq!(map.get_prehashed(&Prehashed::new(Collision(i))), Some(&i));
        }
        map.clear_o1();
        assert_eq!(map.get_prehashed(&delayed), None);
        assert_eq!(map.insert_prehashed(delayed, 3), None);
        assert_eq!(map.get(&Collision(100)), Some(&3));
    }

    #[test]
    fn empty_generation_skips_hashing_even_after_last_removal() {
        #[derive(PartialEq, Eq)]
        struct Key(u32);
        impl std::hash::Hash for Key {
            fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
                assert_ne!(self.0, 0, "unexpected probe of an empty map");
                state.write_u32(self.0);
            }
        }
        let mut map = GenMap::with_capacity_pow2(8);
        assert_eq!(map.get(&Key(0)), None);
        map.insert(Key(1), 42);
        assert_eq!(map.get(&Key(1)), Some(&42));
        map.retain_current(|_, _| false);
        assert_eq!(map.get(&Key(0)), None);
        map.insert(Key(2), 17);
        map.clear_o1();
        assert_eq!(map.get(&Key(0)), None);
    }

    #[test]
    fn gen_map_basic_insert_get_update_clear() {
        let mut map: GenMap<(u32, u32), bool> = GenMap::with_capacity_pow2(16);
        assert!(map.is_empty());
        assert_eq!(map.capacity(), 16);
        assert_eq!(map.generation(), 1);

        assert_eq!(map.insert((1, 2), true), None);
        assert_eq!(map.insert((3, 4), false), None);
        assert_eq!(map.len(), 2);
        assert_eq!(map.get(&(1, 2)), Some(&true));
        assert_eq!(map.get(&(3, 4)), Some(&false));
        assert_eq!(map.get(&(5, 6)), None);

        // Update existing key.
        assert_eq!(map.insert((1, 2), false), Some(true));
        assert_eq!(map.len(), 2);
        assert_eq!(map.get(&(1, 2)), Some(&false));

        if let Some(v) = map.get_mut(&(3, 4)) {
            *v = true;
        }
        assert_eq!(map.get(&(3, 4)), Some(&true));

        // O(1) clear invalidates all previous entries.
        map.clear_o1();
        assert!(map.is_empty());
        assert_eq!(map.generation(), 2);
        assert_eq!(map.get(&(1, 2)), None);
        assert_eq!(map.get(&(3, 4)), None);

        // Re-inserting after clear works cleanly.
        assert_eq!(map.insert((1, 2), true), None);
        assert_eq!(map.len(), 1);
        assert_eq!(map.get(&(1, 2)), Some(&true));
    }

    #[test]
    fn gen_map_full_table_and_eviction_no_infinite_loop() {
        let mut map: GenMap<u32, u32> = GenMap::with_capacity_pow2(4);
        for k in 0..4 {
            assert_eq!(map.try_insert(k, k * 10), Ok(None));
        }
        assert_eq!(map.len(), 4);
        for k in 0..4 {
            assert_eq!(map.get(&k), Some(&(k * 10)));
        }
        // `try_insert` rejects a 5th distinct key cleanly.
        assert_eq!(map.try_insert(99, 990), Err((99, 990)));
        // Updating an existing key still succeeds even when full.
        assert_eq!(map.try_insert(2, 200), Ok(Some(20)));
        assert_eq!(map.get(&2), Some(&200));

        // `insert` evicts home slot instead of looping or panicking.
        assert_eq!(map.insert(99, 990), None);
        assert_eq!(map.get(&99), Some(&990));
        // Lookup of missing key terminates cleanly even when 100% full.
        assert_eq!(map.get(&12345), None);
    }

    #[test]
    fn fused_lookup_matches_get_then_insert_across_capacity_boundaries() {
        for (start, max) in [(1, 1), (4, 4), (2, 128)] {
            let mut map = GenMap::with_growable_pow2(start, max);
            let mut reference = GenMap::with_growable_pow2(start, max);
            for i in 0..320u32 {
                if i == 158 {
                    map.clear_o1();
                    reference.clear_o1();
                }
                let key = i % 113;
                let expected = match reference.get(&key) {
                    Some(&v) => (v, false),
                    None => {
                        reference.insert(key, i);
                        (i, true)
                    }
                };
                assert_eq!(map.get_or_insert_with(key, || i), expected);
                assert_eq!(map.get_or_insert_with(key, || panic!("hit allocated")), (expected.0, false));
                assert_eq!(map.generation(), reference.generation());
                assert_eq!(map.capacity(), reference.capacity());
                assert_eq!(map.len(), reference.len());
                for k in 0..113 {
                    assert_eq!(map.get(&k), reference.get(&k));
                }
            }
        }
    }

    #[test]
    fn gen_map_handle_slots_have_no_separate_option_tag() {
        let infer = GenMap::<u32, u32>::with_capacity_pow2(1);
        let closed = GenMap::<u64, ValId>::with_capacity_pow2(1);
        let env = GenMap::<(ValId, EnvId), EnvId>::with_capacity_pow2(1);
        assert_eq!(std::mem::size_of_val(&infer.slots[0]), 12);
        assert_eq!(std::mem::size_of_val(&closed.slots[0]), 16);
        assert_eq!(std::mem::size_of_val(&env.slots[0]), 16);
    }

    #[test]
    fn gen_map_generation_wraparound() {
        let mut map: GenMap<u32, u32> = GenMap::with_capacity_pow2(8);
        map.insert(3, 33);
        map.gen = NonZeroU32::MAX;
        assert_eq!(map.get(&3), None);
        map.insert(7, 77);
        assert_eq!(map.get(&7), Some(&77));
        // Wrapping u32::MAX -> 0 resets slots and sets gen = 1.
        map.clear_o1();
        assert_eq!(map.generation(), 1);
        assert_eq!(map.get(&3), None);
        assert_eq!(map.get(&7), None);
        assert!(map.is_empty());
        assert!(map.slots.iter().all(Option::is_none));
        assert_eq!(map.insert(3, 44), None);
        assert_eq!(map.get(&3), Some(&44));
    }

    #[test]
    fn nested_evaluators_reuse_distinct_workspaces_in_place() {
        let mut arena = ScratchArena::with_cache_capacities(16, 16, 16);
        let outer = arena.take_whnf_eval_scratch();
        let inner = arena.take_whnf_eval_scratch();
        let addr = std::ptr::from_ref(&*inner);
        assert_ne!(addr, std::ptr::from_ref(&*outer));
        arena.return_whnf_eval_scratch(inner);
        let next = arena.take_whnf_eval_scratch();
        assert_eq!(addr, std::ptr::from_ref(&*next));
        arena.return_whnf_eval_scratch(next);
        arena.return_whnf_eval_scratch(outer);
    }

    #[test]
    fn scratch_arena_mark_rollback_and_reset() {
        let mut scratch = ScratchArena::with_cache_capacities(16, 16, 16);
        scratch.expr_buf.push(ExprId(1));
        scratch.level_buf.push(LevelId(2));
        scratch.val_buf.push(ValId(3));
        scratch.bytes.extend_from_slice(b"abc");

        let m = scratch.mark();
        scratch.expr_buf.push(ExprId(10));
        scratch.level_buf.push(LevelId(20));
        scratch.val_buf.push(ValId(30));
        scratch.bytes.extend_from_slice(b"xyz");

        scratch.rollback(m);
        assert_eq!(scratch.expr_buf, vec![ExprId(1)]);
        assert_eq!(scratch.level_buf, vec![LevelId(2)]);
        assert_eq!(scratch.val_buf, vec![ValId(3)]);
        assert_eq!(scratch.bytes, b"abc");

        scratch.defeq_cache.insert((1, 2), true);
        scratch.whnf_cache.insert(1, 9);
        scratch.infer_cache.insert(1, 5);
        scratch.prop_cache.insert(7, true);
        scratch.big_nats.push(BigUint::from(99u64));
        scratch.defeq_val_pair_buf.push((ValId(1), ValId(2)));

        scratch.reset_o1();
        assert_eq!(scratch.reset_count(), 1);
        assert!(scratch.expr_buf.is_empty());
        assert!(scratch.big_nats.is_empty());
        assert!(scratch.defeq_val_pair_buf.is_empty());
        assert!(scratch.defeq_cache.is_empty());
        assert_eq!(scratch.defeq_cache.get(&(1, 2)), None);
        assert_eq!(scratch.whnf_cache.get(&1), None);
        assert_eq!(scratch.infer_cache.get(&1), None);
        assert_eq!(scratch.prop_cache.get(&7), None);
    }

    #[test]
    fn typed_bump_rollback_drops_truncated_prefix_writes() {
        let mut bump: TypedBumpArena<u64, u32, u16> = TypedBumpArena::new();
        let mark = bump.mark();
        let val = bump.alloc_val(7);
        let outer = bump.begin_reuse_scope();
        *bump.get_val_mut(val) = 9;
        assert_eq!(bump.prefix_writes, vec![val]);
        bump.rollback(mark);
        assert!(bump.prefix_writes.is_empty());
        bump.end_reuse_scope(outer);
        assert_eq!(bump.alloc_val(11).0, 0);
    }

    #[test]
    fn free_masks_match_ordered_handles_across_pop_and_rollback() {
        for base in [0, 37, u32::MAX as usize - 255] {
            for pattern in [0, 1, 1 << 63, 0x8000_0001_8000_0001, u64::MAX, 0x1234_5678_9abc_def0] {
                let mut slots = FreeSlots::default();
                let mut reference = Vec::new();
                for (i, bits) in [pattern, 0, !pattern, pattern].into_iter().enumerate() {
                    let start = base + i * 64;
                    slots.push_word(start, bits);
                    for bit in 0..64 {
                        if bits & (1 << bit) != 0 {
                            reference.push((start + bit) as u32);
                        }
                    }
                }
                for offset in [0, 1, 31, 32, 33, 63, 64, 65, 127, 128, 192, 224, 255] {
                    let mut actual = slots.clone();
                    let mut expected = reference.clone();
                    for _ in 0..3 {
                        assert_eq!(actual.pop(), expected.pop());
                    }
                    actual.truncate_at(base + offset);
                    expected.retain(|&id| (id as usize) < base + offset);
                    while let Some(id) = expected.pop() {
                        assert_eq!(actual.pop(), Some(id));
                    }
                    assert_eq!(actual.pop(), None);
                }
            }
        }
    }

    #[test]
    fn returned_spine_bits_never_include_live_holes_or_other_allocations() {
        for base in [0usize, 13, u32::MAX as usize - 64] {
            for word in [u32::MAX, 0x9000_00af, 0x5555_5555, 0x8000_0003, 7] {
                for taken in 1..=word.count_ones() {
                    for count in [0, 1, 2, 3, 5, 31, 32, u32::MAX] {
                        let mut free = FreeSlots::default();
                        free.push_word(base, word as u64);
                        let mark = free.top_word().unwrap();
                        let mut consumed = Vec::new();
                        for _ in 0..taken {
                            consumed.push(free.pop().unwrap());
                        }
                        let head = *consumed.last().unwrap();
                        // A later allocation is never part of the prefix.
                        let other = free.pop();
                        let before = free.clone();
                        free.return_run(mark, head, count);
                        let mut last = None;
                        while let Some(id) = free.pop() {
                            assert_ne!(Some(id), other);
                            assert!(last.is_none_or(|prev| prev > id));
                            assert!(before.contains(&id) ||
                                consumed.iter().rev().take(count as usize).any(|&v| v == id));
                            last = Some(id);
                        }
                    }
                }
            }
        }

        // Crossing a group boundary must not restore the exhausted group.
        let mut free = FreeSlots::default();
        free.push_word(17, (3u64 << 32) | 7);
        let mark = free.top_word().unwrap();
        assert_eq!((free.pop(), free.pop()), (Some(50), Some(49)));
        free.return_run(mark, 49, 2);
        assert_eq!((free.pop(), free.pop(), free.pop(), free.pop()), (Some(19), Some(18), Some(17), None));
    }

    #[test]
    fn typed_bump_shrink_discards_free_handles_and_excess_capacity() {
        let mut bump: TypedBumpArena<u64, u32, u16> = TypedBumpArena::new();
        for i in 0..70_000 {
            let v = bump.alloc_val(i);
            let e = bump.alloc_env(i as u32);
            let s = bump.alloc_spine(i as u16);
            // Publish free handles only after all allocations are complete.
            assert_eq!(v.0, e.0);
            assert_eq!(v.0, s.0);
        }
        for base in (0..70_000).step_by(64) {
            let dead = u64::MAX >> 64usize.saturating_sub(70_000 - base);
            bump.reuse.vals.push_word(base, dead);
            bump.reuse.envs.push_word(base, dead);
            bump.reuse.spines.push_word(base, dead);
        }
        bump.shrink_if_bloated(); // Deliberately no preceding clear().
        assert!(bump.reuse.vals.is_empty() && bump.reuse.envs.is_empty() && bump.reuse.spines.is_empty());
        assert!(bump.reuse.vals.blocks.capacity() <= 2_048);
        assert!(bump.reuse.envs.blocks.capacity() <= 2_048);
        assert!(bump.reuse.spines.blocks.capacity() <= 2_048);
        assert_eq!(bump.alloc_val(7).0, 0);
        assert_eq!(bump.alloc_env(8).0, 0);
        assert_eq!(bump.alloc_spine(9).0, 0);
    }

    #[test]
    fn env_frames_keep_ids_across_widening_reuse_and_reset() {
        fn check(a: &NbeArena, id: EnvId, expected: NbeEnvFrame) {
            let f = *a.get_env(id);
            assert_eq!((f.val, f.prev, f.len), (expected.val, expected.prev, expected.len));
        }
        let mut a = NbeArena::new();
        let empty = a.mark();
        let first = NbeEnvFrame { val: ValId(u32::MAX), prev: EnvId(u32::MAX), len: 1 };
        let last = NbeEnvFrame { val: ValId(87), prev: EnvId(EnvFrames::MASK - 1), len: 255 };
        let high = NbeEnvFrame { val: ValId(83), prev: EnvId(EnvFrames::MASK), len: 2 };
        let deep = NbeEnvFrame { val: ValId(9), prev: EnvId(0), len: u32::MAX };
        for wide in [high, deep] {
            let a0 = a.alloc_env(first);
            let a1 = a.alloc_env(last);
            let saved = a.mark();
            let a2 = a.alloc_env(first);
            assert!(a.envs.depths.is_empty());
            check(&a, a0, first);
            check(&a, a1, last);
            a.reuse.envs.push_word(a2.0 as usize, 1);
            assert_eq!(a.alloc_env(wide), a2);
            check(&a, a0, first);
            check(&a, a1, last);
            check(&a, a2, wide);
            a.rollback(saved);
            check(&a, a1, last);
            assert_eq!(a.alloc_env(deep), a2);
            check(&a, a2, deep);
            a.rollback(empty);
            assert!(a.envs.is_empty());
            assert_eq!(a.alloc_env(wide), a0);
            check(&a, a0, wide);
            a.clear();
        }
    }

    #[test]
    fn env_chain_remains_traversable_after_depth_overflow() {
        let mut a = NbeArena::new();
        let mut id = EnvId(u32::MAX);
        for len in 1..=4096 {
            id = a.alloc_env(NbeEnvFrame { val: ValId(len * 31), prev: id, len });
            if matches!(len, 1 | 255 | 256 | 257 | 4096) {
                for index in 0..len {
                    assert_eq!(a.envs.lookup(id, index), ValId((len - index) * 31));
                }
            }
        }
        for len in (1..=4096).rev() {
            let frame = *a.get_env(id);
            assert_eq!((frame.val, frame.len), (ValId(len * 31), len));
            id = frame.prev;
        }
        assert_eq!(id, EnvId(u32::MAX));
    }

    #[test]
    fn typed_bump_arena_alloc_and_rollback() {
        let mut bump: TypedBumpArena<u64, u32, u16> = TypedBumpArena::with_capacities(8, 8, 8);
        let v0 = bump.alloc_val(100);
        let e0 = bump.alloc_env(200);
        let s0 = bump.alloc_spine(300);
        assert_eq!(*bump.get_val(v0), 100);
        assert_eq!(*bump.get_env(e0), 200);
        assert_eq!(*bump.get_spine(s0), 300);

        let mark = bump.mark();
        let v1 = bump.alloc_val(999);
        assert_eq!(*bump.get_val(v1), 999);
        bump.rollback(mark);
        assert_eq!(bump.vals.len(), 1);
        assert_eq!(*bump.get_val(v0), 100);
    }

    #[test]
    fn gen_map_growable_preserves_entries_and_caps_load() {
        let mut map: GenMap<u32, u32> = GenMap::with_growable_pow2(4, 64);
        assert_eq!(map.capacity(), 4);

        for k in 0..40 {
            assert_eq!(map.insert(k, k * 7), None);
        }
        assert_eq!(map.capacity(), 64);
        assert_eq!(map.len(), 40);
        for k in 0..40 {
            assert_eq!(map.get(&k), Some(&(k * 7)));
        }

        map.clear_o1();
        assert!(map.is_empty());
        assert_eq!(map.capacity(), 64);
        assert_eq!(map.get(&0), None);
        assert_eq!(map.insert(123, 456), None);
        assert_eq!(map.get(&123), Some(&456));

        // At max_cap > 64, reaching 75% load triggers O(1) clear before probing.
        let mut capped: GenMap<u32, u32> = GenMap::with_growable_pow2(64, 128);
        for k in 0..96 {
            assert_eq!(capped.insert(k, k), None);
        }
        assert_eq!(capped.capacity(), 128);
        assert_eq!(capped.len(), 96);
        assert_eq!(capped.insert(96, 96), None);
        assert_eq!(capped.len(), 1);
        assert_eq!(capped.get(&96), Some(&96));
        assert_eq!(capped.get(&0), None);
    }

    #[test]
    fn issue269_typed_bump_clear_rollback_and_partial_bloat_shrink_invariants() {
        // 1. clear() inside an active reuse scope must reset write_floor and write_start to 0.
        let mut bump: TypedBumpArena<u64, u32, u16> = TypedBumpArena::new();
        let v0 = bump.alloc_val(1);
        let v1 = bump.alloc_val(2);
        let _outer = bump.begin_reuse_scope();
        *bump.get_val_mut(v0) = 10;
        let _inner = bump.begin_reuse_scope();
        *bump.get_val_mut(v1) = 20;
        assert!(bump.reuse.write_floor > 0);
        assert!(bump.reuse.write_start > 0);
        bump.clear();
        assert_eq!(bump.reuse.write_floor, 0);
        assert_eq!(bump.reuse.write_start, 0);
        assert!(bump.prefix_writes.is_empty());

        // 2. rollback(mark) must adjust write_floor and write_start when prefix_writes shrinks.
        let mut bump2: TypedBumpArena<u64, u32, u16> = TypedBumpArena::new();
        let a0 = bump2.alloc_val(1);
        let mark = bump2.mark();
        let a1 = bump2.alloc_val(2);
        let scope1 = bump2.begin_reuse_scope();
        *bump2.get_val_mut(a0) = 11; // kept (< mark.vals == 1)
        *bump2.get_val_mut(a1) = 22; // dropped (>= mark.vals == 1)
        let scope2 = bump2.begin_reuse_scope();
        *bump2.get_val_mut(a1) = 33; // dropped
        assert_eq!(bump2.reuse.write_start, 2);
        assert_eq!(bump2.reuse.write_floor, 2);
        bump2.rollback(mark);
        assert_eq!(bump2.prefix_writes, vec![a0]);
        assert_eq!(bump2.reuse.write_floor, 1);
        assert_eq!(bump2.reuse.write_start, 1);
        bump2.end_reuse_scope(scope2);
        bump2.end_reuse_scope(scope1);

        // 3. shrink_if_bloated() when ONLY vals is bloated must clear ALL THREE pools
        //    (preventing dangling ValIds inside surviving envs/spines) and reset write_floor/start.
        let mut bump3: TypedBumpArena<u64, u32, u16> = TypedBumpArena::new();
        for i in 0..70_000u64 {
            bump3.alloc_val(i);
        }
        bump3.alloc_env(42);
        bump3.alloc_spine(7);
        let _scope = bump3.begin_reuse_scope();
        *bump3.get_val_mut(ValId(0)) = 999;
        bump3.shrink_if_bloated();
        assert!(bump3.vals.is_empty());
        assert!(
            bump3.envs.is_empty(),
            "envs must be cleared when vals shrinks to avoid dangling ValIds"
        );
        assert!(
            bump3.spines.is_empty(),
            "spines must be cleared when vals shrinks to avoid dangling ValIds"
        );
        assert_eq!(bump3.reuse.write_floor, 0);
        assert_eq!(bump3.reuse.write_start, 0);
    }
}
