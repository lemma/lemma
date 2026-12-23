module
public import Specification.Ir.ExpressionStorage

@[expose] public section

namespace Lemma.Ir.Execution

/-- An insertion first asks for the index, then the ordered row. The
allocator can give each buffer different spare capacity. A duplicate
keeps its position and asks for neither buffer. -/
def placeEvents (index : List Event) (places : Growth) (stride used : Nat)
    (added : Bool) : List Event :=
  index ++ if added then places.push stride used else []

theorem placeEvents_hit (entries places : Growth) (entry word place used slots replacement : Nat) :
    placeEvents (indexedEvents entries entry word used slots replacement true)
      places place used false = [] := by
  simp [placeEvents, indexedEvents]

end Lemma.Ir.Execution
