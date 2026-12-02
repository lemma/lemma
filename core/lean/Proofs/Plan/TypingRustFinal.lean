module
public import Proofs.Plan.TypingRustCombine
public import Proofs.Plan.TypingMachineNeeds
public import Proofs.Math.LinkExact

/-! The three theorems of the typer against the Rust, with the hypotheses that remain: the
platform has 64 bit words and `Decide.opType` (`TypesOp*.lean`, in progress). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link

/-- `fits` says whether a well formed number fits. -/
theorem ratFits_proof : NeedRatFits := fun _ hq => rationals_fits_ok hq

theorem combine_final (hp : Platform64) (hOp : Decide.opType) : Typer.Combine :=
  combine_proof (typesNeeds_of hp hOp) ratFits_proof

theorem listBase_final (hp : Platform64) (hOp : Decide.opType) : Typer.ListBase :=
  listBase_proof (typesNeeds_of hp hOp)

theorem check_final (hp : Platform64) (hOp : Decide.opType) : Typer.Check :=
  check_proof (typesNeeds_of hp hOp)

end Lemma.Link
