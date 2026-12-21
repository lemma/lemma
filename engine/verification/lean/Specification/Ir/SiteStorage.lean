module
public import Specification.Ir.FactStorage

@[expose] public section

namespace Lemma.Ir.Execution

/-- Count each source's outgoing edges before reserving its row. The count
buffer is then available for a queue of distinct sites. A root diagnostic
ends the list check before any of these requests. -/
def siteEvents (rows : List Nat) (word header edge : Nat) : List Event :=
  freshEvents rows.length word ++ tableEvents rows id header edge ++
    freshEvents rows.length 1

end Lemma.Ir.Execution
