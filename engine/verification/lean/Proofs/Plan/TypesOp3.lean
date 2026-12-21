module
public import Proofs.Plan.TypesOp2

/-! `add_type`, `mul_type` and `div_type` of `op_type`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem Tt_sgn_false : sgn false = 1 := by simp [sgn]
theorem Tt_sgn_true : sgn true = -1 := by simp [sgn]

theorem Tt_kindRep_ratio {k : plan.types.Kind} {K : Kind} (h : Tt_KindRep k K) (hk : k = .Ratio) :
    K = .ratio := by
  subst hk; cases K <;> simp [Tt_KindRep] at h ⊢

theorem Tt_kindRep_dim {k : plan.types.Kind} {K : Kind} {v : Slice (Usize × I64)}
    (h : Tt_KindRep k K) (hk : k = .Dim v) : ∃ d, K = .dim d ∧ ∃ w : alloc.vec.Vec (Usize × I64), v = w.deref ∧ DimListRep w.val d := by
  subst hk; cases K with
  | ratio => exact absurd h id
  | dim d => exact ⟨d, rfl, h⟩

theorem Tt_mul_type {a b : ir.syntax.Elem} {A B : Elem} (ha : ElemRep a A)
    (hb : ElemRep b B) : plan.types.mul_type dimBuffer a b () ⦃ r => checkedType (mulType A B) r ⦄ := by
  unfold plan.types.mul_type
  step with Tt_kind_of a A ha as ⟨o, ho⟩
  step with Tt_kind_of b B hb as ⟨o1, ho1⟩
  rcases o with _ | k <;> rcases o1 with _ | k1
  · simp [checkedType, Tt_OpRes, mulType, ho, ho1]
  · simp [checkedType, Tt_OpRes, mulType, ho]
  · simp [checkedType, Tt_OpRes, mulType, ho1]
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
        simp [checkedType, Tt_OpRes, mulType, hK, hK1, ElemRep, MeasRep]
      | Dim right =>
        obtain ⟨d, e2, w, rfl, hd⟩ := Tt_kindRep_dim hrep1 rfl
        subst e2
        simp only [direct_dimension,Std.bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        step with Tt_of_dim w d hd as ⟨e, he⟩
        simp only [checkedType, Tt_OpRes, mulType, hK, hK1]
        exact ⟨_, he, rfl⟩
    | Dim left =>
      obtain ⟨d, e1, v, rfl, hd⟩ := Tt_kindRep_dim hrep rfl
      subst e1
      cases k1 with
      | Ratio =>
        have e2 := Tt_kindRep_ratio hrep1 rfl
        subst e2
        simp only [direct_dimension,Std.bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        step with Tt_of_dim v d hd as ⟨e, he⟩
        simp only [checkedType, Tt_OpRes, mulType, hK, hK1]
        exact ⟨_, he, rfl⟩
      | Dim right =>
        obtain ⟨d', e2, w, rfl, hd'⟩ := Tt_kindRep_dim hrep1 rfl
        subst e2
        have room := measureLimit_twice
        have hv := Tt_dim_length hd
        have hw := Tt_dim_length hd'
        obtain ⟨n,add,-⟩ := spec_imp_exists (Usize.add_spec (x := v.deref.len) (y := w.deref.len)
          (by simp; omega))
        simp only [add,Std.bind_ok,plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,
          uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        refine spec_mono (Tt_comb_res v w d d' hd hd' 1#i128 false (by simp [sgn])) ?_
        intro r hr
        simpa [Tt_sgn_false, mulType, hK, hK1] using hr

end Lemma.Link
