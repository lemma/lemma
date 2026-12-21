module
public import Specification.Ir.VectorGrowth

@[expose] public section

namespace Lemma.Ir.Execution

/-- An existing key keeps both buffers. A new key first needs
space in the entry vector. Only an insertion exceeding half occupancy
requires a fresh index. The old index remains live while it is rebuilt. -/
def indexedEvents (g : Growth) (entry word used slots replacement : Nat)
    (present : Bool) : List Event :=
  if present then [] else
    g.push entry used ++
      if used + 1 > slots / 2 then freshEvents replacement word else []

end Lemma.Ir.Execution
