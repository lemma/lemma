module
public import Proofs.Plan.TypesOp3

/-! `div_type` and `round_type` of `op_type`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem Tt_div_type {a b : ir.syntax.Elem} {A B : Elem} (ha : ElemRep a A)
    (hb : ElemRep b B) : plan.types.div_type dimBuffer a b () ⦃ r => checkedType (divType A B) r ⦄ := by
  unfold plan.types.div_type
  step with Tt_kind_of a A ha as ⟨o, ho⟩
  step with Tt_kind_of b B hb as ⟨o1, ho1⟩
  rcases o with _ | k <;> rcases o1 with _ | k1
  · simp [checkedType, Tt_OpRes, divType, ho, ho1]
  · simp [checkedType, Tt_OpRes, divType, ho]
  · simp [checkedType, Tt_OpRes, divType, ho1]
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
        simp [checkedType, Tt_OpRes, divType, hK, hK1, ElemRep, MeasRep]
      | Dim right =>
        obtain ⟨d, e2, w, rfl, hd⟩ := Tt_kindRep_dim hrep1 rfl
        subst e2
        step as ⟨bw, hbw⟩
        have hz : d = 0 ↔ bw = true := by
          rw [Tt_ofDim_empty hd, hbw]; simp
        by_cases hbe : bw = true
        · simp only [hbe, ↓reduceIte, spec_ok]
          have := hz.mpr hbe
          simp [checkedType, Tt_OpRes, divType, hK, hK1, this, ElemRep, MeasRep]
        · simp only [hbe, Bool.false_eq_true, ↓reduceIte, spec_ok]
          have : d ≠ 0 := fun h => hbe (hz.mp h)
          simp [checkedType, Tt_OpRes, divType, hK, hK1, this]
    | Dim left =>
      obtain ⟨d, e1, v, rfl, hd⟩ := Tt_kindRep_dim hrep rfl
      subst e1
      cases k1 with
      | Ratio =>
        have e2 := Tt_kindRep_ratio hrep1 rfl
        subst e2
        simp only [direct_dimension,Std.bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        step with Tt_of_dim v d hd as ⟨e, he⟩
        simp only [checkedType, Tt_OpRes, divType, hK, hK1]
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
        refine spec_mono (Tt_comb_res v w d d' hd hd' (-1)#i128 true (by simp [sgn])) ?_
        intro r hr
        have : d + sgn true • d' = d - d' := by simp [Tt_sgn_true, sub_eq_add_neg]
        rw [this] at hr
        simpa [divType, hK, hK1] using hr

theorem Tt_round_type (args : Slice ir.syntax.Elem) (Es : List Elem)
    (hF : List.Forall₂ ElemRep args.val Es) :
    plan.types.round_type dimBuffer args () ⦃ r => checkedType (roundType Es) r ⦄ := by
  have hlen := hF.length_eq
  have hl := Slice.len_val args
  unfold plan.types.round_type
  by_cases h1 : args.val.length = 1
  · have e1 : Slice.len args = 1#usize := UScalar.eq_of_val_eq (by rw [hl]; simp; omega)
    simp only [e1, ↓reduceIte]
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1
    rw [ha] at hF
    obtain ⟨A, hA, hnil⟩ : ∃ A, ElemRep a A ∧ Es = [A] := by
      cases hF with
      | cons h t => cases t; exact ⟨_, h, rfl⟩
    subst hnil
    have eI : Slice.index_usize args 0#usize = ok a := by
      rw [Tt_idx args 0#usize (by simp [h1])]; simp [ha]
    simp only [eI, Std.bind_ok]
    step with Tt_kind_of a A hA as ⟨o, ho⟩
    rcases o with _ | k
    · simp [checkedType, Tt_OpRes, roundType, ho]
    · obtain ⟨K, hK, hrep⟩ := ho
      cases k with
      | Ratio =>
        have e2 := Tt_kindRep_ratio hrep rfl
        subst e2
        simp [checkedType, Tt_OpRes, roundType, hK, ElemRep, MeasRep]
      | Dim left =>
        obtain ⟨d, e2, v, rfl, hd⟩ := Tt_kindRep_dim hrep rfl
        subst e2
        simp only [direct_dimension,Std.bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        step with Tt_of_dim v d hd as ⟨e, he⟩
        simp only [checkedType, Tt_OpRes, roundType, hK]
        exact ⟨_, he, rfl⟩
  · by_cases h2 : args.val.length = 2
    · have e1 : ¬ Slice.len args = 1#usize := fun h => h1 (by
        have := congrArg UScalar.val h; rw [hl] at this; simpa using this)
      have e2 : Slice.len args = 2#usize := UScalar.eq_of_val_eq (by rw [hl]; simp; omega)
      simp only [eq_false e1, eq_true e2, ↓reduceIte]
      obtain ⟨a, a', ha⟩ := List.length_eq_two.mp h2
      rw [ha] at hF
      obtain ⟨A, S, hA, hS, hnil⟩ : ∃ A S, ElemRep a A ∧ ElemRep a' S ∧ Es = [A, S] := by
        cases hF with
        | cons h t => cases t with
          | cons h' t' => cases t'; exact ⟨_, _, h, h', rfl⟩
      subst hnil
      have eI0 : Slice.index_usize args 0#usize = ok a := by
        rw [Tt_idx args 0#usize (by simp [h2])]; simp [ha]
      have eI1 : Slice.index_usize args 1#usize = ok a' := by
        rw [Tt_idx args 1#usize (by simp [h2])]; simp [ha]
      simp only [eI0, eI1, Std.bind_ok]
      step with Tt_kind_of a A hA as ⟨o, ho⟩
      step with Tt_kind_of a' S hS as ⟨o1, ho1⟩
      rcases o with _ | k <;> rcases o1 with _ | k1
      · simp [checkedType, Tt_OpRes, roundType, ho, ho1]
      · simp [checkedType, Tt_OpRes, roundType, ho]
      · simp [checkedType, Tt_OpRes, roundType, ho1]
      · obtain ⟨K, hK, hrep⟩ := ho
        obtain ⟨K1, hK1, hrep1⟩ := ho1
        cases k with
        | Ratio =>
          have e3 := Tt_kindRep_ratio hrep rfl
          subst e3
          cases k1 with
          | Ratio =>
            have e4 := Tt_kindRep_ratio hrep1 rfl
            subst e4
            simp [checkedType, Tt_OpRes, roundType, hK, hK1, ElemRep, MeasRep]
          | Dim right =>
            obtain ⟨d, e4, w, rfl, hd⟩ := Tt_kindRep_dim hrep1 rfl
            subst e4
            simp [checkedType, Tt_OpRes, roundType, hK, hK1]
        | Dim left =>
          obtain ⟨d, e3, v, rfl, hd⟩ := Tt_kindRep_dim hrep rfl
          subst e3
          cases k1 with
          | Ratio =>
            have e4 := Tt_kindRep_ratio hrep1 rfl
            subst e4
            simp [checkedType, Tt_OpRes, roundType, hK, hK1]
          | Dim right =>
            obtain ⟨d', e4, w, rfl, hd'⟩ := Tt_kindRep_dim hrep1 rfl
            subst e4
            obtain ⟨bb, hbb, hbb'⟩ := TypesSameDimension_proof (alloc.vec.Vec.deref v)
              (alloc.vec.Vec.deref w) d d' (by simpa [alloc.vec.Vec.deref] using hd)
              (by simpa [alloc.vec.Vec.deref] using hd')
            dsimp only
            rw [hbb]
            by_cases hbe : bb = true
            · simp only [hbe, ↓reduceIte, Std.bind_ok]
              have hdd := hbb'.mp hbe
              subst hdd
              simp only [direct_dimension,Std.bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
              step with Tt_of_dim v d hd as ⟨e, he⟩
              simp only [checkedType, Tt_OpRes, roundType, hK, hK1, ↓reduceIte]
              exact ⟨_, he, rfl⟩
            · simp only [hbe]
              have : d ≠ d' := fun h => hbe (hbb'.mpr h)
              simp [checkedType, Tt_OpRes, roundType, hK, hK1, this]
    · have e1 : ¬ Slice.len args = 1#usize := fun h => h1 (by
        have := congrArg UScalar.val h; rw [hl] at this; simpa using this)
      have e2 : ¬ Slice.len args = 2#usize := fun h => h2 (by
        have := congrArg UScalar.val h; rw [hl] at this; simpa using this)
      dsimp only
      split_ifs <;> try contradiction
      refine (spec_ok _).mpr ?_
      have : ∀ E : List Elem, E.length ≠ 1 → E.length ≠ 2 → roundType E = none := by
        intro E h1 h2
        match E, h1, h2 with
        | [], _, _ => simp [roundType]
        | [_], h, _ => exact absurd rfl h
        | [_, _], _, h => exact absurd rfl h
        | _ :: _ :: _ :: _, _, _ => simp [roundType]
      left
      rw [this Es (by omega) (by omega)]

end Lemma.Link
