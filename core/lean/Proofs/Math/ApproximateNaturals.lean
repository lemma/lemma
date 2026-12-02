module
public import Proofs.Math.Rationals

/-! Natural numbers as units, for the approximate functions (`approximate`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs.Approximate

theorem nat_drop_eq_div (l : List U32) (k : ℕ) : nat (l.drop k) = nat l / base ^ k := by
  rw [nat_take_drop l k]
  have h : nat (l.take k) < base ^ k :=
    lt_of_lt_of_le (nat_lt _) (Nat.pow_le_pow_right base_pos (by simp))
  rw [Nat.add_mul_div_left _ _ (pow_base_pos k), Nat.div_eq_of_lt h, Nat.zero_add]

@[step]
theorem limb_count_spec (a : math.naturals.Natural) :
    math.naturals.limb_count a ⦃ r => r.val = a.limbs.val.length ⦄ := by
  unfold math.naturals.limb_count
  simp only [spec_ok]
  scalar_tac

@[step]
theorem lowest_limb_spec (a : math.naturals.Natural) :
    math.naturals.lowest_limb a ⦃ r => r.val = limbAt a.limbs.val 0 ⦄ := by
  unfold math.naturals.lowest_limb
  step as ⟨r, hr⟩
  rw [hr, deref_val]

theorem limbAt_zero_mod (l : List U32) : limbAt l 0 = nat l % base := by
  cases l with
  | nil => simp [limbAt]
  | cons x l =>
    simp only [limbAt, List.length_cons, Nat.zero_lt_succ, _root_.dite_true, List.getElem_cons_zero,
      nat_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (limb_lt x)]

theorem lowest_limb_value {a : math.naturals.Natural} (h : Natural.value a < base) :
    math.naturals.lowest_limb a ⦃ r => r.val = Natural.value a ⦄ := by
  step with lowest_limb_spec as ⟨r, hr⟩
  rw [hr, limbAt_zero_mod]
  exact Nat.mod_eq_of_lt h

@[step]
theorem unit_spec (count : Usize) (h : count.val < 65536) :
    math.naturals.unit count ⦃ r => Natural.Wf r ∧ Natural.value r = base ^ count.val ⦄ := by
  have := usize_large
  unfold math.naturals.unit
  step as ⟨z, hz⟩
  step as ⟨w, hw⟩
  step as ⟨r, hr, hv⟩
  refine ⟨hr, ?_⟩
  rw [hv, hw, nat_concat, hz, nat_replicate, List.length_replicate]
  simp

@[step]
theorem without_spec (a : math.naturals.Natural) (count : Usize) :
    math.naturals.without a count ⦃ r => Natural.Wf r ∧
      Natural.value r = Natural.value a / base ^ count.val ⦄ := by
  unfold math.naturals.without
  have hloop : math.naturals.without_loop a (alloc.vec.Vec.new U32) count ⦃ l =>
      l.val = a.limbs.val.drop count.val ⦄ := by
    unfold math.naturals.without_loop
    apply loop.spec_decr_nat
      (measure := fun (p : alloc.vec.Vec U32 × Usize) => a.limbs.val.length - p.2.val)
      (inv := fun p => count.val ≤ p.2.val ∧ p.1.val.length = p.2.val - count.val ∧
        p.1.val ++ a.limbs.val.drop p.2.val = a.limbs.val.drop count.val)
    · rintro ⟨c, i⟩ ⟨hi, hl, he⟩
      unfold math.naturals.without_loop.body
      simp only at hi hl he ⊢
      split_ifs with hc
      · have hlt : i.val < a.limbs.val.length := by scalar_tac
        step as ⟨x, hx⟩
        step as ⟨c', hc'⟩
        step as ⟨i', hi'⟩
        refine ⟨by omega, ?_, ?_, by omega⟩
        · rw [hc', List.length_append, hl, hi']
          simp
          omega
        · rw [hc', hi', ← he, hx, List.append_assoc, List.drop_eq_getElem_cons hlt]
          rfl
      · have hge : a.limbs.val.length ≤ i.val := by scalar_tac
        rw [List.drop_eq_nil_of_le hge, List.append_nil] at he
        simpa using he
    · simp
  step with hloop as ⟨l, hl⟩
  step as ⟨r, hr, hv⟩
  exact ⟨hr, by rw [hv, hl, nat_drop_eq_div]; rfl⟩

@[step]
theorem two_to_spec (exponent : Usize) (h : exponent.val < 32) :
    math.naturals.two_to exponent ⦃ r => r.val = 2 ^ exponent.val ⦄ := by
  unfold math.naturals.two_to math.naturals.two_to_loop
  apply loop.spec_decr_nat
    (measure := fun (p : U32 × Usize) => exponent.val - p.2.val)
    (inv := fun p => p.2.val ≤ exponent.val ∧ p.1.val = 2 ^ p.2.val)
  · rintro ⟨x, i⟩ ⟨hi, hx⟩
    unfold math.naturals.two_to_loop.body
    simp only at hi hx ⊢
    split_ifs with hc
    · have hlt : i.val < exponent.val := by scalar_tac
      have hp : 2 ^ i.val ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
      step as ⟨y, hy⟩
      step as ⟨j, hj⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hy, hj, hx, Nat.pow_succ]
    · simp only [spec_ok, hx]
      congr 1
      scalar_tac
  · simp

@[step]
theorem power_of_two_spec (exponent : Usize) (h : exponent.val < 65536) :
    math.naturals.power_of_two exponent ⦃ r => Natural.Wf r ∧
      Natural.value r = 2 ^ exponent.val ⦄ := by
  have := usize_large
  unfold math.naturals.power_of_two
  step as ⟨i, hi⟩
  step as ⟨u, hu, huv⟩
  step as ⟨j, hj⟩
  step as ⟨t, ht⟩
  step as ⟨s, hs, hsv⟩
  have h1 : LimbsWithin (i.val + 1) u := LimbsWithin.of_lt hu (by
    rw [huv]; exact Nat.pow_lt_pow_right (by decide) (by omega))
  have h2 : LimbsWithin 1 s := LimbsWithin.of_lt hs (by
    rw [hsv, pow_one]; exact limb_lt t)
  step with multiply_sized h1 h2 (by omega) as ⟨r, hr, hrv⟩
  refine ⟨hr.wf, ?_⟩
  rw [hrv, huv, hsv, ht, base_pow, ← Nat.pow_add, hi, hj, Nat.div_add_mod]

@[step]
theorem difference_spec {a b : math.naturals.Natural} (ha : Natural.Wf a) (hb : Natural.Wf b) :
    math.naturals.difference a b ⦃ r => Natural.Wf r ∧
      Natural.value r = Natural.value a - Natural.value b ⦄ := by
  unfold math.naturals.difference
  step with compare_natural_spec ha hb as ⟨o, ho⟩
  cases o with
  | Less =>
    have ho : Natural.value a < Natural.value b := ho
    step as ⟨z, hz, hzv⟩
    exact ⟨hz, by omega⟩
  | Equal =>
    have ho : Natural.value a = Natural.value b := ho
    step as ⟨z, hz, hzv⟩
    exact ⟨hz, by omega⟩
  | Greater =>
    have ho : Natural.value b < Natural.value a := ho
    exact subtract_natural_spec hb (by omega)

@[step]
theorem at_most_spec {a b : math.naturals.Natural} (ha : Natural.Wf a) (hb : Natural.Wf b) :
    math.naturals.at_most a b ⦃ r => r = true ↔ Natural.value a ≤ Natural.value b ⦄ := by
  unfold math.naturals.at_most
  step with compare_natural_spec ha hb as ⟨o, ho⟩
  cases o with
  | Less =>
    have ho : Natural.value a < Natural.value b := ho
    simp only [spec_ok, true_iff]; omega
  | Equal =>
    have ho : Natural.value a = Natural.value b := ho
    simp only [spec_ok, true_iff]; omega
  | Greater =>
    have ho : Natural.value b < Natural.value a := ho
    simp only [spec_ok, Bool.false_eq_true, false_iff]; omega

@[step]
theorem same_spec {a b : math.naturals.Natural} (ha : Natural.Wf a) (hb : Natural.Wf b) :
    math.naturals.same a b ⦃ r => r = true ↔ Natural.value a = Natural.value b ⦄ := by
  unfold math.naturals.same
  step with compare_natural_spec ha hb as ⟨o, ho⟩
  cases o with
  | Less =>
    have ho : Natural.value a < Natural.value b := ho
    simp only [spec_ok, Bool.false_eq_true, false_iff]; omega
  | Equal =>
    have ho : Natural.value a = Natural.value b := ho
    simp only [spec_ok, true_iff]; omega
  | Greater =>
    have ho : Natural.value b < Natural.value a := ho
    simp only [spec_ok, Bool.false_eq_true, false_iff]; omega

theorem double_sized {a : math.naturals.Natural} {k : ℕ} (ha : LimbsWithin k a) (h : k + 1 ≤ 65536) :
    math.naturals.double a ⦃ r => LimbsWithin (k + 1) r ∧
      Natural.value r = 2 * Natural.value a ⦄ := by
  have := usize_large
  have h1 := ha.length
  step as ⟨r, hr, hv⟩
  refine ⟨LimbsWithin.of_lt hr ?_, hv⟩
  have h3 := ha.lt
  rw [hv, Nat.pow_succ, base_eq] at *
  omega

theorem _root_.Lemma.Proofs.LimbsWithin.mono {k l : ℕ} {a : math.naturals.Natural} (h : LimbsWithin k a) (hk : k ≤ l) :
    LimbsWithin l a := ⟨h.wf, h.length.trans hk⟩

theorem _root_.Lemma.Proofs.LimbsWithin.le {k : ℕ} {a b : math.naturals.Natural} (hb : LimbsWithin k b)
    (ha : Natural.Wf a) (h : Natural.value a ≤ Natural.value b) : LimbsWithin k a :=
  LimbsWithin.of_lt ha (lt_of_le_of_lt h hb.lt)

theorem _root_.Lemma.Proofs.LimbsWithin.unit {k : ℕ} {a : math.naturals.Natural} (ha : Natural.Wf a)
    (h : Natural.value a = base ^ k) : LimbsWithin (k + 1) a :=
  LimbsWithin.of_lt ha (by rw [h]; exact Nat.pow_lt_pow_right (by decide) (by omega))

theorem _root_.Lemma.Proofs.LimbsWithin.small {a : math.naturals.Natural} (ha : Natural.Wf a)
    (h : Natural.value a < base) : LimbsWithin 1 a :=
  LimbsWithin.of_lt ha (by rw [pow_one]; exact h)

/-- The size of a natural number in limbs. -/
theorem limb_count_bounds {a : math.naturals.Natural} (ha : Natural.Wf a) :
    math.naturals.limb_count a ⦃ r => Natural.value a < base ^ r.val ∧
      (0 < Natural.value a → 0 < r.val ∧ base ^ (r.val - 1) ≤ Natural.value a) ∧
      r.val = a.limbs.val.length ⦄ := by
  step as ⟨r, hr⟩
  rw [hr]
  refine ⟨nat_lt _, fun h0 => ?_, rfl⟩
  have hl := Natural.length_pos h0
  exact ⟨hl, NoZero.le ha (List.ne_nil_of_length_pos hl)⟩

end Lemma.Proofs.Approximate
