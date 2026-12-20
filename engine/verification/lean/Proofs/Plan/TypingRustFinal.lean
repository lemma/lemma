module
public import Proofs.Plan.TypingRustCombine
public import Proofs.Plan.TypingMachineNeeds
public import Proofs.Math.LinkExact

/-! The three theorems of the typer against the Rust, with the hypothesis that remains,
`Decide.opType` (`TypesOp*.lean`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link

/-- `fits` says whether a well formed number fits. -/
theorem ratFits_proof : NeedRatFits := fun _ hq => rationals_fits_ok hq

theorem combine_final (hOp : Decide.opType) : Typer.Combine :=
  combine_proof (typesNeeds_of hOp) ratFits_proof

end Lemma.Link
