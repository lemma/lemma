module
public import Proofs.Encode.IntakeTotal

/-! The loops of `intake`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

theorem weight_spec (v : eval.request.ReqVal) :
    eval.intake.weight v ⦃ r => r.val = rustWeight v ⦄ := by
  cases v <;> simp [eval.intake.weight, rustWeight, alloc.vec.Vec.len]

/-- The loop that tells whether an earlier entry has the key. -/
theorem shadow_loop_spec (entries : alloc.vec.Vec (Usize × Usize)) (i key : Usize)
    (hi : i.val ≤ entries.val.length) :
    eval.intake.intake_loop0_loop0 entries i key false 0#usize ⦃ r =>
      r = true ↔ ∃ j < i.val, ∃ e, entries.val[j]? = some e ∧ e.1 = key ⦄ := by
  unfold eval.intake.intake_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => if q.1 = true then 0 else i.val - q.2.val + 1)
    (inv := fun q => q.2.val ≤ i.val ∧
      (q.1 = true ↔ ∃ j < q.2.val, ∃ e, entries.val[j]? = some e ∧ e.1 = key))
  · rintro ⟨sh, j⟩ ⟨hj, hsh⟩
    simp only at hj hsh ⊢
    unfold eval.intake.intake_loop0_loop0.body
    cases sh with
    | true =>
      simp only [↓reduceIte, spec_ok]
      obtain ⟨j', hj', e, he1, he2⟩ := hsh.mp rfl
      exact ⟨fun _ => ⟨j', by omega, e, he1, he2⟩, fun _ => trivial⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hc : j < i
      · have hc' : j.val < i.val := by simpa using hc
        simp only [hc, ↓reduceIte]
        have hjl : j.val < entries.val.length := by omega
        step as ⟨pr, hpr⟩
        step as ⟨j1, hj1⟩
        have hej : entries.val[j.val]? = some (pr, hpr) := by
          rw [List.getElem?_eq_getElem hjl]; simp [← ‹(pr, hpr) = _›]
        refine ⟨by omega, ⟨fun h => ⟨j.val, by omega, _, hej, by simpa using h⟩, fun ⟨j', hj', e, he, he1⟩ => ?_⟩,
          by split <;> omega⟩
        by_cases hjj : j' < j.val
        · exact absurd (hsh.mpr ⟨j', hjj, e, he, he1⟩) (by simp)
        · have : j' = j.val := by omega
          subst this
          rw [hej] at he
          cases he
          simpa using he1
      · simp only [hc, ↓reduceIte, spec_ok]
        have : j.val = i.val := by
          have : ¬ j.val < i.val := by simpa using hc
          omega
        rw [← this]
        simp only [Bool.false_eq_true, false_iff] at hsh ⊢
        exact fun ⟨j', hj', e, he⟩ => hsh ⟨j', hj', e, he⟩
  · exact ⟨by simp, by simp⟩

theorem cast_usize_u128' (x : Usize) : (UScalar.cast .U128 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  have h1 := x.hBounds
  have h2 : UScalarTy.Usize.numBits ≤ 64 := by
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
  have h3 : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) h2
  have h4 : 2 ^ 64 < 2 ^ UScalarTy.U128.numBits := by simp [UScalarTy.numBits]
  omega

open Classical in
theorem sum_range_first_succ (ent : List (Usize × Usize)) (f : Nat → Nat) (i : Nat) :
    (∑ t ∈ (Finset.range (i + 1)).filter (FirstEntry ent), f t) =
      (∑ t ∈ (Finset.range i).filter (FirstEntry ent), f t) +
        (if FirstEntry ent i then f i else 0) := by
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : FirstEntry ent i
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_insert (by simp)]
    ring
  · simp [h]

end Lemma.Link.Encode
