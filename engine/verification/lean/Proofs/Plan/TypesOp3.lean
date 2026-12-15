module
public import Proofs.Plan.TypesOp2

/-! Package PT-T: `add_type`, `mul_type` and `div_type` of `op_type`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem Tt_sgn_false : sgn false = 1 := by simp [sgn]
theorem Tt_sgn_true : sgn true = -1 := by simp [sgn]

/-- The kind of the first operand in `kind_of` form: a dimension is its list. -/
theorem Tt_kind_of_dim {a : ir.syntax.Elem} {A : Elem} (ha : ElemRep a A) {d : Dimension}
    (hd : A.kind? = some (.dim d)) :
    plan.types.kind_of a ⦃ r => ∃ v, r = some (.Dim v) ∧ DimListRep v.val d ⦄ := by
  refine spec_mono (Tt_kind_of a A ha) ?_
  intro r hr
  cases r with
  | none => rw [hd] at hr; exact absurd hr (by simp)
  | some k =>
    obtain ⟨K, hK, hrep⟩ := hr
    rw [hd] at hK
    cases hK
    cases k with
    | Ratio => exact absurd hrep id
    | Dim v => exact ⟨v, rfl, hrep⟩

theorem Tt_kind_of_ratio {a : ir.syntax.Elem} {A : Elem} (ha : ElemRep a A)
    (hd : A.kind? = some .ratio) :
    plan.types.kind_of a ⦃ r => r = some .Ratio ⦄ := by
  refine spec_mono (Tt_kind_of a A ha) ?_
  intro r hr
  cases r with
  | none => rw [hd] at hr; exact absurd hr (by simp)
  | some k =>
    obtain ⟨K, hK, hrep⟩ := hr
    rw [hd] at hK
    cases hK
    cases k with
    | Ratio => rfl
    | Dim v => exact absurd hrep id

theorem Tt_kind_of_none {a : ir.syntax.Elem} {A : Elem} (ha : ElemRep a A)
    (hd : A.kind? = none) : plan.types.kind_of a ⦃ r => r = none ⦄ := by
  refine spec_mono (Tt_kind_of a A ha) ?_
  intro r hr
  cases r with
  | none => rfl
  | some k => obtain ⟨K, hK, _⟩ := hr; rw [hd] at hK; exact absurd hK (by simp)

theorem Tt_kindRep_ratio {k : plan.types.Kind} {K : Kind} (h : Tt_KindRep k K) (hk : k = .Ratio) :
    K = .ratio := by
  subst hk; cases K <;> simp [Tt_KindRep] at h ⊢

theorem Tt_kindRep_dim {k : plan.types.Kind} {K : Kind} {v : alloc.vec.Vec (Usize × I64)}
    (h : Tt_KindRep k K) (hk : k = .Dim v) : ∃ d, K = .dim d ∧ DimListRep v.val d := by
  subst hk; cases K with
  | ratio => exact absurd h id
  | dim d => exact ⟨d, rfl, h⟩

theorem Tt_mul_type (hP : Platform64) {a b : ir.syntax.Elem} {A B : Elem} (ha : ElemRep a A)
    (hb : ElemRep b B) : plan.types.mul_type a b ⦃ r => Tt_OpRes (mulType A B) r ⦄ := by
  unfold plan.types.mul_type
  step with Tt_kind_of a A ha as ⟨o, ho⟩
  step with Tt_kind_of b B hb as ⟨o1, ho1⟩
  rcases o with _ | k <;> rcases o1 with _ | k1
  · simp [Tt_OpRes, mulType, ho, ho1]
  · simp [Tt_OpRes, mulType, ho]
  · simp [Tt_OpRes, mulType, ho1]
  · obtain ⟨K, hK, hrep⟩ := ho
    obtain ⟨K1, hK1, hrep1⟩ := ho1
    cases k with
    | Ratio =>
      have e1 := Tt_kindRep_ratio hrep rfl
      subst e1
      cases k1 with
      | Ratio =>
        have e2 := Tt_kindRep_ratio hrep1 rfl
        subst e2
        simp only [spec_ok]
        simp [Tt_OpRes, mulType, hK, hK1, ElemRep, MeasRep]
      | Dim w =>
        obtain ⟨d, e2, hd⟩ := Tt_kindRep_dim hrep1 rfl
        subst e2
        step with Tt_of_dim w d hd as ⟨e, he⟩
        simp only [Tt_OpRes, mulType, hK, hK1]
        exact ⟨_, he, rfl⟩
    | Dim v =>
      obtain ⟨d, e1, hd⟩ := Tt_kindRep_dim hrep rfl
      subst e1
      cases k1 with
      | Ratio =>
        have e2 := Tt_kindRep_ratio hrep1 rfl
        subst e2
        step with Tt_of_dim v d hd as ⟨e, he⟩
        simp only [Tt_OpRes, mulType, hK, hK1]
        exact ⟨_, he, rfl⟩
      | Dim w =>
        obtain ⟨d', e2, hd'⟩ := Tt_kindRep_dim hrep1 rfl
        subst e2
        refine spec_mono (Tt_comb_res hP v w d d' hd hd' 1#i128 false (by simp [sgn])) ?_
        intro r hr
        simpa [Tt_sgn_false, mulType, hK, hK1] using hr

end Lemma.Link
