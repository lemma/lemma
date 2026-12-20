module
public import Specification.Ir.Preparation

@[expose] public section

namespace Lemma.Ir.Execution

/-- The entry budget counts possible insertions. Twice that many slots
plus one keeps an empty slot even for a table with no entries. -/
def indexEvents (entries word entry : Nat) : List Event :=
  freshEvents entries entry ++ freshEvents (2 * entries + 1) word

theorem preparation_index (nodes members word entry : Nat) :
    preparationEvents nodes members word entry =
      freshEvents nodes word ++ indexEvents members word entry := by
  simp [preparationEvents,indexEvents]

end Lemma.Ir.Execution
