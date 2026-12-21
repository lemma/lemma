module
public import Specification.Link.Plan

@[expose] public section

open Aeneas Aeneas.Std

namespace Lemma.Link

abbrev DiagnosticPaths := alloc.vec.Vec (alloc.vec.Vec Usize × Bool)

/-- A traversal may move an already visited entry into its destination. All later
entries remain available at the same indices. -/
def UnreadPaths {α : Type} (initial current : alloc.vec.Vec α) (next : Nat) : Prop :=
  current.val.length = initial.val.length ∧
  ∀ i, next ≤ i → current.val[i]? = initial.val[i]?

end Lemma.Link
