module
public import Proofs.Plan.TypesDim7

/-! `dim_combine` merges two dimensions, or gives none when an exponent is beyond an
`i64`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem Tt_dim_combine_loop (a b : Slice (Usize × I64)) (sign : I128) (s : Bool)
    (hsign : sign.val = sgn s) (ha : DimShape a.val) (hb : DimShape b.val)
    (hlen : a.val.length + b.val.length < Usize.max) :
    plan.types.dim_combine_loop a b sign (alloc.vec.Vec.new (Usize × I64)) true 0#usize 0#usize
      ⦃ r => (r.2 = true ∧ DimShape r.1.val ∧ dimOf r.1.val = dimOf a.val + sgn s • dimOf b.val) ∨
        (r.2 = false ∧ ¬ (dimOf a.val + sgn s • dimOf b.val).Fits64) ⦄ := by
  unfold plan.types.dim_combine_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × I64) × Bool × Usize × Usize) =>
      (a.val.length - q.2.2.1.val) + (b.val.length - q.2.2.2.val))
    (inv := fun q => Tt_DInv a.val b.val s q.1.val q.2.1 q.2.2.1.val q.2.2.2.val)
  · rintro ⟨out, fits, i, j⟩ hinv
    simp only at hinv ⊢
    rw [Tt_dbody_eq]
    unfold Tt_dbody
    by_cases hf : fits = true
    · subst hf
      by_cases hc : i < a.len ∨ j < b.len
      · simp only [↓reduceIte, hc]
        rw [Tt_dstep_eq]
        have hla := Slice.len_val a
        have hlb := Slice.len_val b
        refine spec_mono (Tt_dstep2_spec a b sign s hsign ha hb hlen out i j hinv
          (by rcases hc with h | h <;> [left; right] <;> scalar_tac)) ?_
        intro r hr
        rcases r with ⟨o, f, i', j'⟩ | y
        · exact hr
        · exact hr.elim
      · simp only [↓reduceIte, hc]
        simp only [spec_ok]
        have hla := Slice.len_val a
        have hlb := Slice.len_val b
        have hi1 : i.val = a.val.length := by
          have := hinv.1; simp at hc; scalar_tac
        have hj1 : j.val = b.val.length := by
          have := hinv.2.1; simp at hc; scalar_tac
        rcases hinv.2.2.2 with ⟨_, hm⟩ | ⟨h, _⟩
        · refine Or.inl ⟨trivial, hm.2.2.1, ?_⟩
          rw [hm.2.2.2.1, hi1, hj1, List.take_length, List.take_length]
        · exact absurd h (by simp)
    · have hf' : fits = false := by simpa using hf
      subst hf'
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      rcases hinv.2.2.2 with ⟨h, _⟩ | ⟨h, hn⟩
      · exact absurd h hf
      · exact Or.inr ⟨trivial, hn⟩
  · exact ⟨by simp, by simp, Tt_Sep.start _ _, Or.inl ⟨rfl, MergeInv.start _ _ _⟩⟩

theorem Tt_dim_combine (a b : Slice (Usize × I64)) (sign : I128) (s : Bool)
    (hsign : sign.val = sgn s) (ha : DimShape a.val) (hb : DimShape b.val)
    (hlen : a.val.length + b.val.length < Usize.max) :
    plan.types.dim_combine a b sign (alloc.vec.Vec.new (Usize × I64)) ⦃ r =>
      match r with
      | some v => DimShape v.val ∧ dimOf v.val = dimOf a.val + sgn s • dimOf b.val
      | none => ¬ (dimOf a.val + sgn s • dimOf b.val).Fits64 ⦄ := by
  unfold plan.types.dim_combine
  step with Tt_dim_combine_loop a b sign s hsign ha hb hlen as ⟨out, fits, hr⟩
  rcases hr with ⟨hf, h1, h2⟩ | ⟨hf, h1⟩
  · subst hf
    simp only [↓reduceIte, spec_ok]
    exact ⟨h1, h2⟩
  · subst hf
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    exact h1

end Lemma.Link
