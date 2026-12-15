module
public import Proofs.ProvenanceTheorem
public import Proofs.FinalIsFinal
public import Proofs.PassedTidy
public import Proofs.Stability

/-! The sources of an outcome: the sources of every violation of an answer have no duplicates and,
but for those that fail at the place, come in the order of first read. -/

@[expose] public section

namespace Lemma.Ir

/-- The sources of every violation of an answer have no duplicates, and those that do not fail at the
place are in the order of first read. -/
theorem sourcesTidy (c : Ctx) {es : List Entry} (h : IsAnswer c es) : SourcesTidy c es := by
  intro i e hi
  refine ⟨h.tidy i e hi, ?_⟩
  have hp := provenance c es h i e hi
  exact hp.2.2.1

end Lemma.Ir
