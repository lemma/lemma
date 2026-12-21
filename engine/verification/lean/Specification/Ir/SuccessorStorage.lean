module
public import Specification.Ir.FactStorage

@[expose] public section

namespace Lemma.Ir.Execution

/-- Count each application in the row of its owner. An unresolved
destination contributes no edge. Duplicate destinations keep their order. -/
noncomputable def successorCount (P : Program) (A : Annotations) (d : Nat) : Nat :=
  ((P.applications A).filter fun a =>
    decide (a.1 = d ∧ a.2.1 < P.definitions.length)).length

/-- The queue holds row lengths until all rows have been reserved. Each
nonempty row requests its own exact length, independently of spare capacity. -/
noncomputable def successorEvents (P : Program) (A : Annotations)
    (header word : Nat) : List Event :=
  freshEvents P.definitions.length header ++ freshEvents P.definitions.length word ++
    (List.range P.definitions.length).flatMap fun d => freshEvents (successorCount P A d) word

/-- The traversal clears and reuses the counting buffer. Three flag vectors
record open applications, sealing decisions and visited definitions. -/
noncomputable def sealEvents (P : Program) (A : Annotations)
    (header word : Nat) : List Event :=
  successorEvents P A header word ++ freshEvents P.definitions.length 1 ++
    freshEvents P.definitions.length 1 ++ freshEvents P.definitions.length 1

end Lemma.Ir.Execution
