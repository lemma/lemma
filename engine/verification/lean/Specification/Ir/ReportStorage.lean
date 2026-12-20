module
public import Specification.Ir.Preparation
public import Specification.Ir.Representable

@[expose] public section

namespace Lemma.Ir.Execution

/-- One program, one entry per measure and definition, and space for every
member and unit row. Equal labels or equal unit names within a measure
can leave unused slots. The size checks scan the current definition's
own output suffix, so they need no other vector. -/
def reportSlots (P : Program) : Nat :=
  1 + P.measures.length + P.definitions.length + P.memberCount + P.rowCount

def spotEvents (P : Program) (stride : Nat) : List Event :=
  freshEvents (reportSlots P) stride

end Lemma.Ir.Execution
