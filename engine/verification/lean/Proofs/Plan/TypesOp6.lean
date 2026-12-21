module
public import Proofs.Plan.TypesOp5

/-! `pow_type` of `op_type`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- A power with a literal that is huge: the dimension scaled is beyond an `i64`. -/
theorem Tt_huge_scale {d : Dimension} (hd : d ≠ 0) {n : Int} (hn : 2 ^ 64 ≤ n.natAbs) :
    ¬ (n • d).Fits64 := by
  intro hf
  obtain ⟨m, hm⟩ := Finsupp.ne_iff.mp hd
  have h1 := hf m
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at h1 hm
  have h3 : 1 ≤ (d m).natAbs := Int.natAbs_pos.mpr hm
  have : (n * d m).natAbs = n.natAbs * (d m).natAbs := Int.natAbs_mul _ _
  have h4 : 2 ^ 64 ≤ (n * d m).natAbs := by rw [this]; nlinarith
  omega

theorem Tt_pow_type {a b : ir.syntax.Elem} {A B : Elem} (ha : ElemRep a A)
    (hb : ElemRep b B) (lit : plan.types.Literal) (l : Option ℚ) (hl : LitRep lit l)
    (hk : ∀ k, lit = .Whole k → k.val.natAbs < 2 ^ 64) :
    plan.types.pow_type dimBuffer a b lit () ⦃ r => checkedType (powType A B l) r ⦄ := by
  unfold plan.types.pow_type
  step with Tt_kind_of a A ha as ⟨o, ho⟩
  step with Tt_kind_of b B hb as ⟨o1, ho1⟩
  rcases o with _ | k <;> rcases o1 with _ | k1
  · simp [checkedType, Tt_OpRes, powType, ho, ho1]
  · simp [checkedType, Tt_OpRes, powType, ho]
  · simp [checkedType, Tt_OpRes, powType, ho1]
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
        simp [checkedType, Tt_OpRes, powType, hK, hK1, ElemRep, MeasRep]
      | Dim right =>
        obtain ⟨e, e2, w, rfl, hd⟩ := Tt_kindRep_dim hrep1 rfl
        subst e2
        step as ⟨bw, hbw⟩
        have hz : e = 0 ↔ bw = true := by rw [Tt_ofDim_empty hd, hbw]; simp
        by_cases hbe : bw = true
        · simp only [hbe, ↓reduceIte]
          have := hz.mpr hbe
          simp [checkedType, Tt_OpRes, powType, hK, hK1, this, ElemRep, MeasRep]
        · simp only [hbe]
          have : e ≠ 0 := fun h => hbe (hz.mp h)
          simp [checkedType, Tt_OpRes, powType, hK, hK1, this]
    | Dim left =>
      obtain ⟨d, e1, v, rfl, hd⟩ := Tt_kindRep_dim hrep rfl
      subst e1
      cases k1 with
      | Ratio =>
        have e2 := Tt_kindRep_ratio hrep1 rfl
        subst e2
        step as ⟨bv, hbv⟩
        have hz : d = 0 ↔ bv = true := by rw [Tt_ofDim_empty hd, hbv]; simp
        by_cases hbe : bv = true
        · simp only [hbe, ↓reduceIte]
          have := hz.mpr hbe
          simp [checkedType, Tt_OpRes, powType, hK, hK1, this, ElemRep]
        · simp only [hbe]
          have : d ≠ 0 := fun h => hbe (hz.mp h)
          simp [checkedType, Tt_OpRes, powType, hK, hK1, this]
      | Dim right =>
        obtain ⟨e, e2, w, rfl, he⟩ := Tt_kindRep_dim hrep1 rfl
        subst e2
        step as ⟨bw, hbw⟩
        have hz : e = 0 ↔ bw = true := by rw [Tt_ofDim_empty he, hbw]; simp
        by_cases hbe : bw = true
        · simp only [hbe, ↓reduceIte]
          have he0 := hz.mpr hbe
          step as ⟨bv, hbv⟩
          have hz' : d = 0 ↔ bv = true := by rw [Tt_ofDim_empty hd, hbv]; simp
          by_cases hbd : bv = true
          · simp only [hbd, ↓reduceIte, spec_ok]
            have := hz'.mpr hbd
            simp [checkedType, Tt_OpRes, powType, hK, hK1, this, he0, ElemRep]
          · simp only [hbd, Bool.false_eq_true, ↓reduceIte]
            have hd0 : d ≠ 0 := fun h => hbd (hz'.mp h)
            have hpow : ∀ q : ℚ, l = some q → q.den = 1 → powType A B l = some (Elem.ofDim (q.num • d)) := by
              intro q hq hden
              simp [powType, hK, hK1, he0, hd0, hq, hden]
            cases lit with
            | NotLiteral =>
              simp only []
              refine (spec_ok _).mpr ?_
              left
              have hl' : l = none := hl
              simp [powType, hK, hK1, he0, hd0, hl']
            | Fraction =>
              simp only []
              refine (spec_ok _).mpr ?_
              left
              obtain ⟨q, hq, hden⟩ := hl
              simp [powType, hK, hK1, he0, hd0, hq, hden]
            | Huge =>
              simp only []
              refine (spec_ok _).mpr ?_
              obtain ⟨q, hq, hden, hbig⟩ := hl
              rw [hpow q hq hden]
              apply Tt_opres_ofDim (r := none) (D := q.num • d)
              exact Tt_huge_scale hd0 hbig
            | Whole k2 =>
              obtain ⟨q, hq, hden, hnum, -⟩ := hl
              have hkb := hk k2 rfl
              rw [hpow q hq hden, hnum]
              obtain ⟨hsa, hka, hda⟩ := Tt_dimRep_iff.mp hd
              have hdA : DimShape (alloc.vec.Vec.deref v).val := by simpa [alloc.vec.Vec.deref] using hsa
              simp only [plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,
                Std.bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
              step with Tt_dim_scale (alloc.vec.Vec.deref v) k2 hkb hdA as ⟨o2, ho⟩
              cases o2 with
              | none =>
                simp only [plan.types.of_dim_opt, bind_ok]
                refine (spec_ok _).mpr ?_
                simp only [checkedType]
                apply Tt_opres_ofDim
                simpa [alloc.vec.Vec.deref, hda] using ho
              | some v' =>
                simp only [plan.types.of_dim_opt]
                obtain ⟨hs, hdd⟩ := ho
                have hrep : DimListRep v'.val (k2.val • d) := by
                  apply Tt_rep_scale hd hs
                  simpa [alloc.vec.Vec.deref, hda] using hdd
                step with Tt_of_dim v' _ hrep as ⟨e', he'⟩
                simp only [checkedType]
                apply Tt_opres_ofDim
                exact he'
        · simp only [hbe]
          have : e ≠ 0 := fun h => hbe (hz.mp h)
          simp [checkedType, Tt_OpRes, powType, hK, hK1, this]

end Lemma.Link
