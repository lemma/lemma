module
public import Specification.Ir.VectorGrowth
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

/-- A scope diagnostic owns its path only on the first report of this
reason at this spot. A repeated path or a failed predicate needs no copy. -/
def diagnosticPath {α : Type} (holds repeated : Bool) (path : List α) : Option (List α) :=
  if holds && !repeated then some path else none

/-- A new reason first acquires its owned path and then one output slot.
An empty root path still needs a report. Duplicate reasons need neither. -/
def diagnosticEvents {α : Type} (out : Growth) (word stride written : Nat)
    (holds repeated : Bool) (path : List α) : List Event :=
  match diagnosticPath holds repeated path with
  | none => []
  | some indices => freshEvents indices.length word ++ out.push stride written

end Lemma.Ir.Execution
