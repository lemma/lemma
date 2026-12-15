module
public import Proofs.Math.Naturals

/-! Natural numbers of at most four limbs as machine numbers of 128 bits
(`engine/src/core/math/naturals.rs`: `from_u128`, `below_top`, `to_u128`), and powers of the base
(`unit`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

/-- The number of a list of at most four limbs, limb by limb. -/
theorem nat_of_four {l : List U32} (h : l.length ≤ 4) :
    nat l = limbAt l 0 + base * limbAt l 1 + base ^ 2 * limbAt l 2 + base ^ 3 * limbAt l 3 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩
  all_goals first
    | (simp only [List.length_cons] at h; omega)
    | (simp [limbAt]; done)
    | (simp [limbAt]; ring)

@[step]
theorem low_of_spec (x : U128) : math.naturals.low_of x ⦃ r => r.val = x.val % base ⦄ := by
  unfold math.naturals.low_of
  rw [base_eq]
  step*

@[step]
theorem from_u128_spec (x : U128) :
    math.naturals.from_u128 x ⦃ r => Natural.Wf r ∧ Natural.value r = x.val ⦄ := by
  unfold math.naturals.from_u128
  step as ⟨l0, hl0⟩
  step as ⟨v0, hv0⟩
  step as ⟨q1, hq1⟩
  step as ⟨l1, hl1⟩
  step as ⟨v1, hv1⟩
  step as ⟨q2, hq2⟩
  step as ⟨l2, hl2⟩
  step as ⟨v2, hv2⟩
  step as ⟨q3, hq3⟩
  step as ⟨l3, hl3⟩
  step as ⟨v3, hv3⟩
  · simp [hv2, hv1, hv0]; scalar_tac
  step as ⟨r, hr, hrv⟩
  refine ⟨hr, ?_⟩
  have hx : x.val < 2 ^ 128 := by scalar_tac
  simp [hrv, hv3, hv2, hv1, hv0, alloc.vec.Vec.new, hl0, hl1, hl2, hl3, hq1, hq2,
    hq3, base_eq]
  omega

@[step]
theorem below_top_spec {a : math.naturals.Natural} (ha : Natural.Wf a) :
    math.naturals.below_top a ⦃ r => r = true ↔ Natural.value a < 2 ^ 127 ⦄ := by
  unfold math.naturals.below_top
  dsimp only
  split_ifs with h1 h2
  · simp only [spec_ok, true_iff]
    have h3 : a.limbs.val.length ≤ 3 := by scalar_tac
    have := (Natural.length_iff ha (k := 3)).mp h3
    rw [base_eq] at this
    omega
  · have h4 : a.limbs.val.length = 4 := by scalar_tac
    step as ⟨x, hx⟩
    have hsplit := nat_take_drop a.limbs.val 3
    have hdrop : a.limbs.val.drop 3 = [a.limbs.val[3]] := by
      apply List.ext_getElem
      · simp [h4]
      · intro i h h'
        simp at h'
        simp [h4] at h
        have : i = 0 := by omega
        subst this
        simp
    have htake : nat (a.limbs.val.take 3) < base ^ 3 := by
      have := nat_lt (a.limbs.val.take 3)
      simpa [h4] using this
    rw [hdrop] at hsplit
    simp only [nat_cons, nat_nil, mul_zero, add_zero] at hsplit
    have hx' : x = a.limbs.val[3] := by simpa using hx
    have hv : Natural.value a = nat (a.limbs.val.take 3) + base ^ 3 * x.val := by
      rw [Natural.value, hsplit, hx']
    rw [hv]
    rw [base_eq] at htake ⊢
    simp only [decide_eq_true_eq]
    constructor
    · intro hl; scalar_tac
    · intro hl
      by_contra hc
      have : 2147483648 ≤ x.val := by scalar_tac
      omega
  · simp only [spec_ok, Bool.false_eq_true, false_iff, not_lt]
    have h5 : ¬ a.limbs.val.length ≤ 4 := by scalar_tac
    have := (Natural.length_iff ha (k := 4)).not.mp h5
    rw [base_eq] at this
    omega

@[step]
theorem to_u128_spec (a : math.naturals.Natural) (h : a.limbs.val.length ≤ 4) :
    math.naturals.to_u128 a ⦃ r => r.val = Natural.value a ⦄ := by
  unfold math.naturals.to_u128
  have h0 := limbAt_lt a.limbs.val 0
  have h1 := limbAt_lt a.limbs.val 1
  have h2 := limbAt_lt a.limbs.val 2
  have h3 := limbAt_lt a.limbs.val 3
  rw [base_eq] at h0 h1 h2 h3
  step as ⟨x0, hx0⟩
  step as ⟨y0, hy0⟩
  step as ⟨x1, hx1⟩
  step as ⟨y1, hy1⟩
  step as ⟨z1, hz1⟩
  step as ⟨s1, hs1⟩
  step as ⟨x2, hx2⟩
  step as ⟨y2, hy2⟩
  step as ⟨z2, hz2⟩
  step as ⟨s2, hs2⟩
  step as ⟨x3, hx3⟩
  step as ⟨y3, hy3⟩
  step as ⟨z3, hz3⟩
  step as ⟨s3, hs3⟩
  rw [hs3, Natural.value, nat_of_four h, base_eq]
  simp only [deref_val] at hx0 hx1 hx2 hx3
  scalar_tac

@[step]
theorem unit_spec (count : Usize) (h : count.val < 65536) :
    math.naturals.unit count ⦃ r => Natural.Wf r ∧ Natural.value r = base ^ count.val ⦄ := by
  have : 65536 < Usize.max := by scalar_tac
  unfold math.naturals.unit
  step as ⟨z, hz⟩
  step as ⟨w, hw⟩
  step as ⟨r, hr, hv⟩
  refine ⟨hr, ?_⟩
  rw [hv, hw, nat_concat, hz, nat_replicate, List.length_replicate]
  simp

end Lemma.Proofs
