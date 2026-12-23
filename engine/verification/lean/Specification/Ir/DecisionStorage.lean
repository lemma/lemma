module
public import Specification.Ir.PlaceStorage

@[expose] public section

namespace Lemma.Ir.Execution

/-- A decision set stores each distinct id once, in first encounter order.
The index entries and ordered ids can retain different spare capacities. -/
def decisionEvents (entries ids : Growth) (entry word used slots replacement : Nat)
    (present : Bool) : List Event :=
  placeEvents (indexedEvents entries entry word used slots replacement present)
    ids word used (!present)

theorem decisionEvents_present (entries ids : Growth) (entry word used slots replacement : Nat) :
    decisionEvents entries ids entry word used slots replacement true = [] :=
  placeEvents_hit entries ids entry word word used slots replacement

end Lemma.Ir.Execution
