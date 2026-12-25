module
public import Specification.Ir.QueryWorld

/-! **The order of the keys of `required`.** `Required` says which keys `required` gives. This file says
in which order: ascending by their paths (`Key.Before`), at every place. Two keys are compared
segment by segment from the root and the first difference decides; a key comes before its
extensions. The order is strict, so no key is listed twice, and the keys determine the list
(`ascending_unique`, `Proofs/Query/KeyOrder.lean`). -/

@[expose] public section

namespace Lemma.Ir

/-- The number that a segment holds. -/
def Segment.number : Segment → Nat
  | .label l => l
  | .application n => n
  | .position j => j

/-- The order of two segments: by their kinds (labels, then applications, then positions), then by
their numbers. -/
def Segment.Before (a b : Segment) : Prop :=
  a.kind < b.kind ∨ a.kind = b.kind ∧ a.number < b.number

/-- The order of two keys: by the first segment that differs, and a key before its extensions. -/
def Key.Before : Key → Key → Prop := List.Lex Segment.Before

end Lemma.Ir
