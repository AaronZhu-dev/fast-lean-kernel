//! Tier-2 Thread-Local Scratch Bump Arena & Generation-Counter Map (Role 1 Exclusive Territory).

/// O(1)-clearable fixed-capacity open-addressing hash map using generation counters.
pub struct GenMap<K, V> {
    gen: u32,
    slots: Vec<Option<(u32, K, V)>>,
}

impl<K: Eq, V> GenMap<K, V> {
    pub fn with_capacity_pow2(cap: usize) -> Self {
        assert!(cap.is_power_of_two());
        let mut slots = Vec::with_capacity(cap);
        slots.resize_with(cap, || None);
        Self { gen: 1, slots }
    }

    #[inline]
    pub fn clear_o1(&mut self) {
        self.gen = self.gen.wrapping_add(1);
        if self.gen == 0 {
            self.gen = 1;
            for s in &mut self.slots {
                *s = None;
            }
        }
    }

    pub fn generation(&self) -> u32 {
        self.gen
    }
}
