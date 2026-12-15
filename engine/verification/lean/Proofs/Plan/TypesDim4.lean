module
public import Proofs.Plan.TypesDim3

/-! Package PT-T: the loop of `dim_combine`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem Tt_fits_i64 (x : I128) :
    plan.types.fits_i64 x ⦃ b => b = true ↔ (-(2 : Int) ^ 63 ≤ x.val ∧ x.val < 2 ^ 63) ⦄ := by
  unfold plan.types.fits_i64
  by_cases h : x < (-9223372036854775808)#i128
  · simp only [h, ↓reduceIte, spec_ok]
    have : x.val < -(2 : Int) ^ 63 := by scalar_tac
    constructor
    · intro h'; exact absurd h' (by simp)
    · intro h'; omega
  · simp only [h, ↓reduceIte, spec_ok, decide_eq_true_eq]
    have : ¬ x.val < -(2 : Int) ^ 63 := by intro hh; apply h; scalar_tac
    constructor
    · intro h'; refine ⟨by omega, ?_⟩; scalar_tac
    · rintro ⟨h1, h2⟩; scalar_tac

/-- What the loop keeps true: what has been read is below what is left, and either the result so far
is the merge of what has been read, or an exponent is beyond an `i64`. -/
def Tt_DInv (A B : List (Usize × I64)) (s : Bool) (out : List (Usize × I64)) (fits : Bool)
    (i j : Nat) : Prop :=
  i ≤ A.length ∧ j ≤ B.length ∧ Tt_Sep A B i j ∧
    ((fits = true ∧ MergeInv s A B out i j) ∨
      (fits = false ∧ ¬ (dimOf A + sgn s • dimOf B).Fits64))

/-- The tail of the step: the exponent of the measure that has been merged is checked and pushed. -/
theorem Tt_emit (out : alloc.vec.Vec (Usize × I64)) (fits : Bool) (u : Usize) (sum1 : I128)
    (i4 j1 : Usize) (hcap : out.val.length < Usize.max) :
    (do
      let b1 ← plan.types.fits_i64 sum1
      if b1 = true then do
        let i5 ← lift (IScalar.cast .I64 sum1)
        let out1 ← alloc.vec.Vec.push out (u, i5)
        ok (cont (out1, fits, i4, j1))
      else
        ok (ControlFlow.cont (out, false, i4, j1)) :
        Result (ControlFlow (alloc.vec.Vec (Usize × I64) × Bool × Usize × Usize)
          (alloc.vec.Vec (Usize × I64) × Bool))) ⦃ r =>
      (-(2 : Int) ^ 63 ≤ sum1.val ∧ sum1.val < 2 ^ 63 ∧
        ∃ (out1 : alloc.vec.Vec (Usize × I64)) (e : I64), e.val = sum1.val ∧
          out1.val = out.val ++ [(u, e)] ∧ r = cont (out1, fits, i4, j1)) ∨
      (¬ (-(2 : Int) ^ 63 ≤ sum1.val ∧ sum1.val < 2 ^ 63) ∧ r = cont (out, false, i4, j1)) ⦄ := by
  step with Tt_fits_i64 sum1 as ⟨b1, hb1⟩
  by_cases hb : b1 = true
  · have hr := hb1.mp hb
    simp only [hb, ↓reduceIte]
    step as ⟨e, he⟩
    step as ⟨out1, ho1⟩
    left
    refine ⟨hr.1, hr.2, out1, e, ?_, ?_, rfl⟩
    · rw [he, IScalar.cast_val_eq]
      simp only [IScalarTy.numBits]
      have : min 64 128 = 64 := by norm_num
      rw [this]
      apply Int.bmod_eq_of_le <;> omega
    · rw [ho1]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, spec_ok]
    right
    exact ⟨fun h => hb (hb1.mpr h), trivial⟩

theorem Tt_notFits {D : Dimension} {m : Nat} (h : ¬ (-(2 : Int) ^ 63 ≤ D m ∧ D m < 2 ^ 63)) :
    ¬ D.Fits64 := fun hf => h (hf m)

theorem Tt_Dval (A B : List (Usize × I64)) (s : Bool) (m : Nat) :
    (dimOf A + sgn s • dimOf B) m = dimOf A m + sgn s * dimOf B m := by
  simp

end Lemma.Link
