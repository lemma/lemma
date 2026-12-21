module
public import Specification.Ir.ExpressionStorage

@[expose] public section

namespace Lemma.Ir.Execution


/-- On the way down, each new path gets one fact. Reserving the fact
first makes publishing its index safe. Creating the first index needs
sixteen empty slots. The dense entry and any replacement slots follow. -/
def pathFactEvents (available stride used word : Nat) (first : Bool)
    (insert : List Event) : List Event :=
  appendEvents available stride used ++
    ((if first then freshEvents 16 word else []) ++ insert)

end Lemma.Ir.Execution
