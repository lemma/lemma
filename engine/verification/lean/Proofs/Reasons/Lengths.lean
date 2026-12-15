module
public import Specification.Link.ReasonsLengths
public import Proofs.Reasons.LengthsMain
public import Proofs.Reasons.LengthsFlag

/-! `Decide.reasonsLengths`: the reasons of the kind lengths that `lengths_reasons` finds at a spot are
exactly the reports of `Reports` of that kind and spot, each once. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

theorem reasonsLengths_of_flag (hFlag : FlagLengths) : Decide.reasonsLengths := by
  intro d P A L hrep hRep hAnnRep _ sh hsh crowded hcr s x hsx out hout
  obtain ⟨out', hout', new, hnew, hc⟩ := Lemma.Proofs.spec_imp_exists
    (lengths_reports_spec hFlag d P A L hrep hRep hAnnRep sh hsh crowded hcr s x hsx out hout)
  refine ⟨out', ?_, new, hnew, hc⟩
  unfold plan.reasons.lengths_reasons
  exact hout'

theorem reasonsLengths_proof : Decide.reasonsLengths :=
  reasonsLengths_of_flag flagLengths_proof

end Lemma.Link
