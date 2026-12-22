module
public import Specification.Ir.VectorGrowth

/-! Storage for returning an explanation in memo order. Each reached entry
already owns its ordered reads. Only the permutation, its merge buffer and
the returned entries need fresh storage. -/

@[expose] public section

namespace Lemma.Ir.Execution

/-- Sorting a singleton performs no merge. Each later pass empties and
reuses the previous input buffer. The permutation visits each read list
once, so the result takes ownership of that list. -/
def explanationOutput (count word entry : Nat) : List Event :=
  freshEvents count word ++
    (if 1 < count then freshEvents count word else []) ++
    freshEvents count entry

theorem explanationOutput_count (count word entry : Nat) :
    (explanationOutput count word entry).length =
      if count = 0 then 0 else if count = 1 then 2 else 3 := by
  rcases count with _ | (_ | n)
  · simp [explanationOutput, freshEvents]
  · simp [explanationOutput, freshEvents]
  · simp [explanationOutput, freshEvents]

/-- A reached place adds its memo position and the vector of reads made by
replay. Each append checks its index. The vectors can have different spare
capacities at the same position. -/
def explanationVisit (position indexCapacity readCapacity word vector : Nat) : List Event :=
  [.index (position + 1)] ++ appendEvents indexCapacity word position ++
    [.index (position + 1)] ++ appendEvents readCapacity vector position

end Lemma.Ir.Execution
