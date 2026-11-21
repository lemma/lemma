//! A seeded deterministic generator: splitmix64.

pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Self {
        Rng(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// A uniform integer in `0..n`, for `n > 0`.
    pub fn below(&mut self, n: u64) -> u64 {
        assert!(n > 0, "BUG: below(0) has no value");
        self.next_u64() % n
    }

    /// A uniform integer in `low..=high`.
    pub fn range(&mut self, low: i64, high: i64) -> i64 {
        assert!(low <= high, "BUG: empty range {low}..={high}");
        let width = u64::try_from(high - low).expect("BUG: small ranges only") + 1;
        low + i64::try_from(self.below(width)).expect("BUG: small ranges only")
    }

    /// True with probability `percent` / 100.
    pub fn chance(&mut self, percent: u64) -> bool {
        self.below(100) < percent
    }

    pub fn flip(&mut self) -> bool {
        self.chance(50)
    }

    /// One of the options, with probability proportional to its weight.
    pub fn pick<T>(&mut self, options: Vec<(u64, T)>) -> T {
        let total: u64 = options.iter().map(|(weight, _)| weight).sum();
        let mut point = self.below(total);
        for (weight, option) in options {
            if point < weight {
                return option;
            }
            point -= weight;
        }
        unreachable!("BUG: the point lies below the total weight")
    }
}
