module
public import Proofs.Math.ApproximateObserved
public import Proofs.Math.ApproximateReals

/-! Roots of natural numbers (`engine/src/core/math/roots.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs.Approximate

theorem power_of_two_spec_monitored (watch : Monitor) (exponent : Usize) (h : exponent.val < 65536) :
    Watch.naturals.power_of_two watch exponent ⦃ r => Natural.Wf r ∧
      Natural.value r = 2 ^ exponent.val ⦄ := by
  have := usize_large
  unfold Watch.naturals.power_of_two
  step as ⟨i, hi⟩
  step as ⟨u, hu, huv⟩
  step as ⟨j, hj⟩
  step as ⟨t, ht⟩
  step as ⟨s, hs, hsv⟩
  have h1 : LimbsWithin (i.val + 1) u := LimbsWithin.of_lt hu (by
    rw [huv]; exact Nat.pow_lt_pow_right (by decide) (by omega))
  have h2 : LimbsWithin 1 s := LimbsWithin.of_lt hs (by
    rw [hsv, pow_one]; exact limb_lt t)
  step with Watch.multiply_spec watch h1 h2 (by omega) as ⟨r, hr, hrv⟩
  refine ⟨hr.wf, ?_⟩
  rw [hrv, huv, hsv, ht, base_pow, ← Nat.pow_add, hi, hj, Nat.div_add_mod]

@[step]
theorem power_of_two_spec (exponent : Usize) (h : exponent.val < 65536) :
    math.naturals.power_of_two exponent ⦃ r => Natural.Wf r ∧
      Natural.value r = 2 ^ exponent.val ⦄ :=
  power_of_two_spec_monitored plain exponent h

theorem two_pow_lt {e k : ℕ} (h : e < 32 * k) : 2 ^ e < base ^ k := by
  rw [base_pow]
  exact Nat.pow_lt_pow_right (by decide) h

/-! ### Square roots -/

/-- The mean of a number and a quotient by it is not below the square root. -/
theorem sqrt_le_mean {a x : ℕ} (hx : 0 < x) : Nat.sqrt a ≤ (x + a / x) / 2 := by
  rw [Nat.le_div_iff_mul_le two_pos]
  by_cases h : Nat.sqrt a * 2 ≤ x
  · exact h.trans (Nat.le_add_right _ _)
  · have hs := Nat.sqrt_le a
    have h1 : Nat.sqrt a * 2 - x ≤ a / x := by
      rw [Nat.le_div_iff_mul_le hx]
      have : (Nat.sqrt a * 2 - x) * x ≤ Nat.sqrt a * Nat.sqrt a := by
        zify [Nat.le_of_not_le h]
        nlinarith [sq_nonneg ((Nat.sqrt a : ℤ) - x)]
      omega
    omega

/-- A mean that is not less is at the square root. -/
theorem eq_sqrt_of_mean {a x : ℕ} (hx : 0 < x) (hs : Nat.sqrt a ≤ x)
    (h : x ≤ (x + a / x) / 2) : x = Nat.sqrt a := by
  have h1 : x ≤ a / x := by omega
  rw [Nat.le_div_iff_mul_le hx] at h1
  exact le_antisymm (Nat.le_sqrt.mpr h1) hs

theorem half_spec_monitored (watch : Monitor) {a : math.naturals.Natural} {k : ℕ} (ha : LimbsWithin k a) (h : k ≤ 60000) :
    Watch.roots.half watch a ⦃ r => LimbsWithin k r ∧ Natural.value r = Natural.value a / 2 ⦄ := by
  unfold Watch.roots.half
  step as ⟨s, hs, hsv⟩
  step with Watch.divide_spec watch ha hs (by rw [hsv]; decide) (by omega) as ⟨d, hd, _, hdv, _⟩
  exact ⟨hd, by rw [hdv, hsv]⟩

theorem half_spec {a : math.naturals.Natural} {k : ℕ} (ha : LimbsWithin k a) (h : k ≤ 60000) :
    math.roots.half a ⦃ r => LimbsWithin k r ∧ Natural.value r = Natural.value a / 2 ⦄ :=
  @half_spec_monitored plain a k ha h

/-- A guess for a square root: not below it, with the guess after it. -/
structure GuessOk (a : ℕ) (g : math.roots.Guess) : Prop where
  current : LimbsWithin 8000 g.current
  next : LimbsWithin 8000 g.next
  pos : 0 < Natural.value g.current
  enough : Nat.sqrt a ≤ Natural.value g.current
  mean : Natural.value g.next = (Natural.value g.current + a / Natural.value g.current) / 2

theorem guess_spec_monitored (watch : Monitor) {a x : math.naturals.Natural} (ha : LimbsWithin 4000 a) (hx : LimbsWithin 8000 x)
    (h0 : 0 < Natural.value x) (hs : Nat.sqrt (Natural.value a) ≤ Natural.value x) :
    Watch.roots.guess watch a x ⦃ g => GuessOk (Natural.value a) g ∧ g.current = x ⦄ := by
  unfold Watch.roots.guess Watch.roots.nearer
  have hu := usize_large
  step with Watch.divide_spec watch ha hx.wf h0 (by omega) as ⟨d, hd, _, hdv, _⟩
  step with Watch.add_spec watch hx (hd.mono (by omega : 4000 ≤ 8000)) (by omega) as ⟨n, hn, hnv⟩
  step with half_spec_monitored watch hn (by omega) as ⟨r, hr, hrv⟩
  refine ⟨hx, LimbsWithin.of_lt hr.wf ?_, h0, hs, by simp only [hrv, hnv, hdv]⟩
  have h1 := hx.lt
  have h2 := (hd.mono (by omega : 4000 ≤ 8000)).lt
  rw [hrv, hnv]
  refine Nat.div_lt_of_lt_mul ?_
  rw [hdv]
  linarith

theorem guess_spec {a x : math.naturals.Natural} (ha : LimbsWithin 4000 a) (hx : LimbsWithin 8000 x)
    (h0 : 0 < Natural.value x) (hs : Nat.sqrt (Natural.value a) ≤ Natural.value x) :
    math.roots.guess a x ⦃ g => GuessOk (Natural.value a) g ∧ g.current = x ⦄ :=
  @guess_spec_monitored plain a x ha hx h0 hs

theorem positive_square_root_spec_monitored (watch : Monitor) {a : math.naturals.Natural} (ha : LimbsWithin 4000 a)
    (h0 : 0 < Natural.value a) : Watch.roots.positive_square_root watch a ⦃ r => Natural.Wf r ∧
      Natural.value r = Nat.sqrt (Natural.value a) ⦄ := by
  unfold Watch.roots.positive_square_root
  have hu : 4294967295 ≤ Usize.max := by scalar_tac
  have hal := ha.length
  step with bit_length_spec ha.wf (by omega) as ⟨n, hn⟩
  have hsz : n.val ≤ 128000 := by
    rw [hn, Nat.size_le]
    refine lt_of_lt_of_le ha.lt ?_
    rw [base_pow]
  step as ⟨m, hm⟩
  step as ⟨e, he⟩
  step with power_of_two_spec_monitored watch e (by omega) as ⟨u, hu', huv⟩
  have hulen : LimbsWithin 8000 u := LimbsWithin.of_lt hu' (by
    rw [huv]; exact two_pow_lt (by omega))
  have hs : Nat.sqrt (Natural.value a) ≤ Natural.value u := by
    rw [huv, ← Nat.lt_succ_iff, Nat.sqrt_lt, Nat.succ_eq_add_one]
    have h1 : Natural.value a < 2 ^ n.val := by rw [hn]; exact Nat.lt_size_self _
    have h2 : 2 ^ n.val ≤ 2 ^ e.val * 2 ^ e.val := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    nlinarith
  step with guess_spec_monitored watch ha hulen (by rw [huv]; positivity) hs as ⟨g, hg, _⟩
  have hloop : Watch.roots.positive_square_root_loop watch a g ⦃ r => GuessOk (Natural.value a) r ∧
      Natural.value r.current ≤ Natural.value r.next ⦄ := by
    unfold Watch.roots.positive_square_root_loop
    apply loop.spec_decr_nat
      (measure := fun (g : math.roots.Guess) => Natural.value g.current)
      (inv := fun g => GuessOk (Natural.value a) g)
    · intro x hx
      unfold Watch.roots.positive_square_root_loop.body math.roots.improves
      step with at_most_spec hx.current.wf hx.next.wf as ⟨b, hb⟩
      cases b with
      | true =>
        simp only [not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, spec_ok]
        exact ⟨hx, hb.mp rfl⟩
      | false =>
        have hlt : ¬ Natural.value x.current ≤ Natural.value x.next := fun h => by
          simpa using hb.mpr h
        have hsq : Nat.sqrt (Natural.value a) ≤ Natural.value x.next := by
          rw [hx.mean]; exact sqrt_le_mean hx.pos
        have hsp : 0 < Nat.sqrt (Natural.value a) := Nat.sqrt_pos.mpr h0
        simp only [Bool.false_eq_true, not_false_eq_true, decide_true, ite_true]
        step with guess_spec_monitored watch ha hx.next (by omega) hsq as ⟨y, hy, hyc⟩
        exact ⟨hy, by rw [hyc]; omega⟩
    · exact hg
  step with hloop as ⟨r, hr, hle⟩
  refine ⟨hr.current.wf, ?_⟩
  rw [hr.mean] at hle
  exact eq_sqrt_of_mean hr.pos hr.enough hle

theorem positive_square_root_spec {a : math.naturals.Natural} (ha : LimbsWithin 4000 a)
    (h0 : 0 < Natural.value a) : math.roots.positive_square_root a ⦃ r => Natural.Wf r ∧
      Natural.value r = Nat.sqrt (Natural.value a) ⦄ :=
  @positive_square_root_spec_monitored plain a ha h0

theorem square_root_spec_monitored (watch : Monitor) {a : math.naturals.Natural} (ha : LimbsWithin 4000 a) :
    Watch.roots.square_root watch a ⦃ r => Natural.Wf r ∧
      Natural.value r = Nat.sqrt (Natural.value a) ⦄ := by
  unfold Watch.roots.square_root
  step with is_zero_spec ha.wf as ⟨b, hb⟩
  split_ifs with h
  · step as ⟨z, hz, hzv⟩
    exact ⟨hz, by rw [hzv, hb.mp h]; rfl⟩
  · exact positive_square_root_spec_monitored watch ha (Nat.pos_of_ne_zero fun hz => h (hb.mpr hz))

@[step]
theorem square_root_spec {a : math.naturals.Natural} (ha : LimbsWithin 4000 a) :
    math.roots.square_root a ⦃ r => Natural.Wf r ∧
      Natural.value r = Nat.sqrt (Natural.value a) ⦄ :=
  @square_root_spec_monitored plain a ha

/-- A root when there is one. -/
def IsRoot (n q : ℕ) : Option math.naturals.Natural → Prop
  | some r => Natural.Wf r ∧ Natural.value r ^ q = n
  | none => ¬ ∃ m, m ^ q = n

theorem exact_square_root_spec_monitored (watch : Monitor) {a : math.naturals.Natural} (ha : LimbsWithin 4000 a) :
    Watch.roots.exact_square_root watch a ⦃ r => IsRoot (Natural.value a) 2 r ⦄ := by
  unfold Watch.roots.exact_square_root
  step with square_root_spec_monitored watch ha as ⟨r, hr, hrv⟩
  have hrl : LimbsWithin 4000 r := ha.le hr (by rw [hrv]; exact Nat.sqrt_le_self _)
  step with Watch.multiply_spec watch hrl hrl (by omega) as ⟨s, hs, hsv⟩
  step with same_spec hs.wf ha.wf as ⟨b, hb⟩
  split_ifs with h
  · simp only [spec_ok]
    exact ⟨hr, by rw [pow_two, ← hsv, hb.mp h]⟩
  · simp only [spec_ok]
    rintro ⟨m, hm⟩
    refine h (hb.mpr ?_)
    rw [hsv, hrv, ← hm, pow_two, Nat.sqrt_eq]

theorem exact_square_root_spec {a : math.naturals.Natural} (ha : LimbsWithin 4000 a) :
    math.roots.exact_square_root a ⦃ r => IsRoot (Natural.value a) 2 r ⦄ :=
  @exact_square_root_spec_monitored plain a ha

/-! ### Other roots -/

theorem power_at_most_spec_monitored (watch : Monitor) {x q a : math.naturals.Natural} (hx : Natural.Wf x) (hq : Natural.Wf q)
    (ha : Natural.Wf a) (hxl : Natural.value x < limit) (hql : Natural.value q < limit)
    (hal : Natural.value a < limit) :
    Watch.roots.power_at_most watch x q a ⦃ r => r = true ↔
      Natural.value x ^ Natural.value q ≤ Natural.value a ⦄ := by
  unfold Watch.roots.power_at_most
  step with Watch.power_spec watch hx hq hxl hql as ⟨o, ho⟩
  cases o with
  | none =>
    have ho : limit ≤ _ := ho
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    omega
  | some p =>
    obtain ⟨hp, hpv, _⟩ := ho
    rw [← hpv]
    exact at_most_spec hp ha

theorem power_at_most_spec {x q a : math.naturals.Natural} (hx : Natural.Wf x) (hq : Natural.Wf q)
    (ha : Natural.Wf a) (hxl : Natural.value x < limit) (hql : Natural.value q < limit)
    (hal : Natural.value a < limit) :
    math.roots.power_at_most x q a ⦃ r => r = true ↔
      Natural.value x ^ Natural.value q ≤ Natural.value a ⦄ :=
  @power_at_most_spec_monitored plain x q a hx hq ha hxl hql hal

/-- Two numbers with a root between them. -/
structure BracketOk (a q : ℕ) (x : math.roots.Bracket) : Prop where
  lower : Natural.Wf x.lower
  upper : Natural.Wf x.upper
  upper_lt : Natural.value x.upper < limit
  order : Natural.value x.lower < Natural.value x.upper
  below : Natural.value x.lower ^ q ≤ a
  above : a < Natural.value x.upper ^ q

theorem halved_spec_monitored (watch : Monitor) {x : math.roots.Bracket} {a q : math.naturals.Natural} (ha : Natural.Wf a)
    (hq : Natural.Wf q) (hal : Natural.value a < limit) (hql : Natural.value q < limit)
    (hx : BracketOk (Natural.value a) (Natural.value q) x)
    (hw : Natural.value x.lower + 1 < Natural.value x.upper) :
    Watch.roots.halved watch x a q ⦃ r => BracketOk (Natural.value a) (Natural.value q) r ∧
      Natural.value r.upper - Natural.value r.lower <
        Natural.value x.upper - Natural.value x.lower ⦄ := by
  unfold Watch.roots.halved
  have hol := hx.order
  have hul := hx.upper_lt
  have hl1 : LimbsWithin 1024 x.lower := LimbsWithin.of_lt hx.lower (by rw [← limit_eq]; omega)
  have hl2 : LimbsWithin 1024 x.upper := LimbsWithin.of_lt hx.upper (by rw [← limit_eq]; omega)
  step with Watch.add_spec watch hl1 hl2 (by omega) as ⟨n, hn, hnv⟩
  step with half_spec_monitored watch hn (by omega) as ⟨m, hm, hmv⟩
  step with power_at_most_spec_monitored watch hm.wf hq ha (by omega) hql hal as ⟨b, hb⟩
  split_ifs with h
  · simp only [spec_ok]
    exact ⟨⟨hm.wf, hx.upper, hul, by simp only; omega, hb.mp h, hx.above⟩, by omega⟩
  · simp only [spec_ok]
    refine ⟨⟨hx.lower, hm.wf, by simp only; omega, by simp only; omega, hx.below, ?_⟩, by omega⟩
    exact Nat.lt_of_not_le fun hle => h (hb.mpr hle)

theorem halved_spec {x : math.roots.Bracket} {a q : math.naturals.Natural} (ha : Natural.Wf a)
    (hq : Natural.Wf q) (hal : Natural.value a < limit) (hql : Natural.value q < limit)
    (hx : BracketOk (Natural.value a) (Natural.value q) x)
    (hw : Natural.value x.lower + 1 < Natural.value x.upper) :
    math.roots.halved x a q ⦃ r => BracketOk (Natural.value a) (Natural.value q) r ∧
      Natural.value r.upper - Natural.value r.lower <
        Natural.value x.upper - Natural.value x.lower ⦄ :=
  @halved_spec_monitored plain x a q ha hq hal hql hx hw

theorem is_wide_spec_monitored (watch : Monitor) {x : math.roots.Bracket} {a q : ℕ} (hx : BracketOk a q x) :
    Watch.roots.is_wide watch x ⦃ r => r = true ↔
      Natural.value x.lower + 1 < Natural.value x.upper ⦄ := by
  unfold Watch.roots.is_wide
  have hu := usize_large
  have hol := hx.order
  have hul := hx.upper_lt
  have hl1 : LimbsWithin 1024 x.lower := LimbsWithin.of_lt hx.lower (by rw [← limit_eq]; omega)
  step as ⟨o, ho, hov⟩
  step with Watch.add_spec watch hl1 (LimbsWithin.mono (LimbsWithin.small ho (by rw [hov]; decide))
    (by omega : 1 ≤ 1024)) (by omega) as ⟨n, hn, hnv⟩
  step with at_most_spec hx.upper hn.wf as ⟨b, hb⟩
  rw [hnv, hov] at hb
  cases b with
  | true =>
    have := hb.mp rfl
    simp only [not_true_eq_false, decide_false, Bool.false_eq_true, false_iff]
    omega
  | false =>
    have : ¬ _ := fun h => by simpa using hb.mpr h
    simp only [Bool.false_eq_true, not_false_eq_true, decide_true, true_iff]
    omega

theorem is_wide_spec {x : math.roots.Bracket} {a q : ℕ} (hx : BracketOk a q x) :
    math.roots.is_wide x ⦃ r => r = true ↔
      Natural.value x.lower + 1 < Natural.value x.upper ⦄ :=
  @is_wide_spec_monitored plain x a q hx

theorem bisected_spec_monitored (watch : Monitor) {a q : math.naturals.Natural} (ha : Natural.Wf a) (hq : Natural.Wf q)
    (h0 : 0 < Natural.value a) (hal : Natural.value a < limit) (h2 : 2 ≤ Natural.value q)
    (hqs : Natural.value q < Nat.size (Natural.value a)) :
    Watch.roots.bisected watch a q ⦃ r => Natural.Wf r ∧ Natural.value r < limit ∧
      Natural.value r ^ Natural.value q ≤ Natural.value a ∧
      Natural.value a < (Natural.value r + 1) ^ Natural.value q ⦄ := by
  unfold Watch.roots.bisected
  have hu : 4294967295 ≤ Usize.max := by scalar_tac
  have hlen := (Natural.lt_limit ha).mpr hal
  have hsize : Nat.size (Natural.value a) ≤ 32768 := lt_limit_iff.mp hal
  have hqb : Natural.value q < base := by rw [base_eq]; omega
  have hql : Natural.value q < limit := by
    refine lt_of_le_of_lt (?_ : _ ≤ limitBits) Nat.lt_two_pow_self
    unfold limitBits
    omega
  step with bit_length_spec ha (by omega) as ⟨n, hn⟩
  step with lowest_limb_value hqb as ⟨l, hl⟩
  step as ⟨l', hl'⟩
  have hlq : l'.val = Natural.value q := by
    rw [hl']
    scalar_tac
  step as ⟨i, hi⟩
  have hie : i.val ≤ 16384 := by
    rw [hi, hlq, hn]
    exact (Nat.div_le_div_left h2 two_pos).trans (by omega)
  step as ⟨e, he⟩
  step as ⟨o, ho, hov⟩
  step with power_of_two_spec_monitored watch e (by omega) as ⟨u, hu', huv⟩
  have hinit : BracketOk (Natural.value a) (Natural.value q) ⟨o, u⟩ := by
    refine ⟨ho, hu', ?_, ?_, ?_, ?_⟩
    · simp only [huv, limit]
      refine Nat.pow_lt_pow_right (by decide) ?_
      unfold limitBits
      omega
    · simp only [hov, huv]
      exact Nat.one_lt_two_pow (by omega)
    · simp only [hov, one_pow]; omega
    · simp only [huv]
      rw [← Nat.pow_mul]
      refine lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by decide) ?_)
      rw [he, hi, hlq, hn, Nat.mul_comm]
      exact (Nat.lt_mul_div_succ _ (by omega)).le
  have hloop : Watch.roots.bisected_loop watch a q ⟨o, u⟩ ⦃ r =>
      BracketOk (Natural.value a) (Natural.value q) r ∧
        ¬ Natural.value r.lower + 1 < Natural.value r.upper ⦄ := by
    unfold Watch.roots.bisected_loop
    apply loop.spec_decr_nat
      (measure := fun (x : math.roots.Bracket) => Natural.value x.upper - Natural.value x.lower)
      (inv := fun x => BracketOk (Natural.value a) (Natural.value q) x)
    · intro x hx
      unfold Watch.roots.bisected_loop.body
      step with is_wide_spec_monitored watch hx as ⟨b, hb⟩
      split_ifs with h
      · step with halved_spec_monitored watch ha hq hal hql hx (hb.mp h) as ⟨r, hr, hlt⟩
        exact ⟨hr, hlt⟩
      · simp only [spec_ok]
        exact ⟨hx, fun hw => h (hb.mpr hw)⟩
    · exact hinit
  step with hloop as ⟨r, hr, hw⟩
  have h1 := hr.order
  have h3 := hr.upper_lt
  refine ⟨hr.lower, by omega, hr.below, ?_⟩
  have : Natural.value r.upper = Natural.value r.lower + 1 := by omega
  rw [← this]
  exact hr.above

theorem bisected_spec {a q : math.naturals.Natural} (ha : Natural.Wf a) (hq : Natural.Wf q)
    (h0 : 0 < Natural.value a) (hal : Natural.value a < limit) (h2 : 2 ≤ Natural.value q)
    (hqs : Natural.value q < Nat.size (Natural.value a)) :
    math.roots.bisected a q ⦃ r => Natural.Wf r ∧ Natural.value r < limit ∧
      Natural.value r ^ Natural.value q ≤ Natural.value a ∧
      Natural.value a < (Natural.value r + 1) ^ Natural.value q ⦄ :=
  @bisected_spec_monitored plain a q ha hq h0 hal h2 hqs

theorem when_power_spec_monitored (watch : Monitor) {r q a : math.naturals.Natural} (hr : Natural.Wf r) (hq : Natural.Wf q)
    (ha : Natural.Wf a) (hrl : Natural.value r < limit) (hql : Natural.value q < limit)
    (hal : Natural.value a < limit)
    (hroot : ∀ m, m ^ Natural.value q = Natural.value a → m = Natural.value r) :
    Watch.roots.when_power watch r q a ⦃ o => IsRoot (Natural.value a) (Natural.value q) o ⦄ := by
  unfold Watch.roots.when_power
  step with Watch.power_spec watch hr hq hrl hql as ⟨o, ho⟩
  cases o with
  | none =>
    have ho : limit ≤ _ := ho
    simp only [spec_ok]
    rintro ⟨m, hm⟩
    rw [← hroot m hm, hm] at ho
    omega
  | some p =>
    obtain ⟨hp, hpv, _⟩ := ho
    simp only
    step with same_spec hp ha as ⟨b, hb⟩
    split_ifs with h
    · simp only [spec_ok]
      exact ⟨hr, by rw [← hpv, hb.mp h]⟩
    · simp only [spec_ok]
      rintro ⟨m, hm⟩
      refine h (hb.mpr ?_)
      rw [hpv, ← hroot m hm, hm]

theorem when_power_spec {r q a : math.naturals.Natural} (hr : Natural.Wf r) (hq : Natural.Wf q)
    (ha : Natural.Wf a) (hrl : Natural.value r < limit) (hql : Natural.value q < limit)
    (hal : Natural.value a < limit)
    (hroot : ∀ m, m ^ Natural.value q = Natural.value a → m = Natural.value r) :
    math.roots.when_power r q a ⦃ o => IsRoot (Natural.value a) (Natural.value q) o ⦄ :=
  @when_power_spec_monitored plain r q a hr hq ha hrl hql hal hroot

theorem is_below_bits_spec {q a : math.naturals.Natural} (hq : Natural.Wf q) (ha : Natural.Wf a)
    (h0 : 0 < Natural.value q) (hal : Natural.value a < limit) :
    math.roots.is_below_bits q a ⦃ r => r = true ↔
      Natural.value q < Nat.size (Natural.value a) ⦄ := by
  unfold math.roots.is_below_bits
  have hu : 4294967295 ≤ Usize.max := by scalar_tac
  have hlen := (Natural.lt_limit ha).mpr hal
  have hsize : Nat.size (Natural.value a) ≤ 32768 := lt_limit_iff.mp hal
  step as ⟨c, hc⟩
  split_ifs with h
  · have hqb : Natural.value q < base := by
      rw [← pow_one base, ← Natural.length_iff hq]
      scalar_tac
    step with lowest_limb_value hqb as ⟨l, hl⟩
    step as ⟨l', hl'⟩
    have hlq : l'.val = Natural.value q := by
      rw [hl']
      scalar_tac
    step with bit_length_spec ha (by omega) as ⟨n, hn⟩
    rw [← hlq, ← hn]
    simp only [decide_eq_true_eq]
    scalar_tac
  · simp only [spec_ok, Bool.false_eq_true, false_iff, Nat.not_lt]
    by_contra hn
    have hqb : Natural.value q < base ^ 1 := by rw [pow_one, base_eq]; omega
    have h1 := (Natural.length_iff hq).mpr hqb
    have h2 := Natural.length_pos h0
    apply h
    scalar_tac

theorem exact_root_spec_monitored (watch : Monitor) {a q : math.naturals.Natural} (ha : Natural.Wf a) (hq : Natural.Wf q)
    (h0 : 0 < Natural.value a) (hal : Natural.value a < limit) (h2 : 2 ≤ Natural.value q)
    (hql : Natural.value q < limit) :
    Watch.roots.exact_root watch a q ⦃ o => IsRoot (Natural.value a) (Natural.value q) o ⦄ := by
  unfold Watch.roots.exact_root
  step with is_one_spec ha as ⟨b, hb⟩
  split_ifs with h
  · step as ⟨o, ho, hov⟩
    exact ⟨ho, by rw [hov, hb.mp h, one_pow]⟩
  · step with is_below_bits_spec hq ha (by omega) hal as ⟨c, hc⟩
    split_ifs with h'
    · step with bisected_spec_monitored watch ha hq h0 hal h2 (hc.mp h') as ⟨r, hr, hrl, hle, hlt⟩
      refine when_power_spec_monitored watch hr hq ha hrl hql hal fun m hm => ?_
      have hq0 : Natural.value q ≠ 0 := by omega
      rw [← hm] at hle hlt
      have h3 := (Nat.pow_le_pow_iff_left hq0).mp hle
      have h4 := (Nat.pow_lt_pow_iff_left hq0).mp hlt
      omega
    · simp only [spec_ok]
      rintro ⟨m, hm⟩
      have hge : Nat.size (Natural.value a) ≤ Natural.value q :=
        Nat.le_of_not_lt fun hlt => h' (hc.mpr hlt)
      have hm2 : 2 ≤ m := by
        by_contra hn
        interval_cases m
        · rw [zero_pow (by omega)] at hm; omega
        · rw [one_pow] at hm
          exact h (hb.mpr hm.symm)
      have h3 : Natural.value a < 2 ^ Natural.value q :=
        lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by decide) hge)
      have h4 : 2 ^ Natural.value q ≤ m ^ Natural.value q := Nat.pow_le_pow_left hm2 _
      omega

theorem exact_root_spec {a q : math.naturals.Natural} (ha : Natural.Wf a) (hq : Natural.Wf q)
    (h0 : 0 < Natural.value a) (hal : Natural.value a < limit) (h2 : 2 ≤ Natural.value q)
    (hql : Natural.value q < limit) :
    math.roots.exact_root a q ⦃ o => IsRoot (Natural.value a) (Natural.value q) o ⦄ :=
  @exact_root_spec_monitored plain a q ha hq h0 hal h2 hql

end Lemma.Proofs.Approximate
