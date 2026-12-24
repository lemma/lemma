module
public import Specification.Link.Functions

@[expose] public section

open Aeneas.Std Lemma.Ir

namespace Lemma.Link

/-- Structural validation preserves every input field except the disposable
hash index. The reconstructed index must support the same node identifiers.
This contract precedes the planner's typing and scope checks. -/
def StructuralAdmission (source checked : PlanData) : Prop :=
  checked.annotations = source.annotations ∧
  checked.program = { source.program with exprs := checked.program.exprs } ∧
  checked.program.exprs.nodes = source.program.exprs.nodes ∧
  ∃ P A, PlanRep checked P A ∧ P.Representable ∧ Annotations.Representable P A

/-- Each child must be an earlier node. Count repeated references separately,
saturating only above the format's representable occurrence counts. -/
def expandedSize (sizes : List U64) (children : List Nat) : Option Nat := do
  let values ← children.mapM fun i => sizes[i]?
  return min (1 + (values.map (·.val)).sum) (2 ^ 64 - 1)

/-- Storage reports capacity and can grant or refuse growth. Neither operation
can change the logical contents of the caller's vector. -/
structure KeepsCells {M : Type} (host : eval.storage.Storage M) : Prop where
  layout : ∀ {T : Type} (state : M) (v w : alloc.vec.Vec T) size,
    host.layout false state v = .ok (size, w) → w = v
  grow : ∀ {T : Type} (state next : M) (v w : alloc.vec.Vec T) count,
    host.grow state v count = .ok (true, next, w) → w = v

end Lemma.Link
