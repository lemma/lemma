module
public import Proofs.Steps.GivenSpecs
public import Proofs.Math.Rationals
public import Proofs.Steps.PureHas

/-! Fixed conversion factors for percentages and permilles. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem gvRatioUnitSize_proof : GvRatioUnitSize := by
  intro u
  cases u <;> unfold eval.request.ratio_unit_size
  all_goals
    refine ⟨_,rfl,⟨⟨by decide,by decide,by decide,by decide⟩,?_⟩,?_⟩
    · rw [Rational.Wf.fits_iff]
      · exact ⟨lt_trans (by decide) smallBound_lt_limit,lt_trans (by decide) smallBound_lt_limit⟩
      · exact ⟨by decide,by decide,by decide,by decide⟩
    · norm_num [Rational.toQ,Rational.value,Small.value,ratioUnitIr,RatioUnit.size]

end Lemma.Link
