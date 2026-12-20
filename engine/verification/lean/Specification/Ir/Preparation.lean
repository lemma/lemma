module
public import Specification.Ir.Execution

/-! Storage needed to count annotation trees before a planning decision. -/

@[expose] public section

namespace Lemma.Ir.Execution

/-- A fresh vector of nonzero-sized elements needs no storage when empty. -/
def freshEvents (count stride : Nat) : List Event :=
  if count = 0 then [] else [.allocate (count * stride)]

/-- One word per annotation node, one member entry per input position, and
an open-addressed index with room for every position at half occupancy.
The caller's history precedes these events. -/
def preparationEvents (nodes members word entry : Nat) : List Event :=
  freshEvents nodes word ++ freshEvents members entry ++ freshEvents (2 * members + 1) word

/-- Only decisions on the requested allocations matter. Layout and index checks
are separate from the host's decision. -/
def Granted (m : Machine) (events : List Event) : Prop :=
  ∀ prior n rest, events = prior ++ .allocate n :: rest → m.grants prior n = true

/-- Resource checks in execution order, stopping at the first refusal. -/
def checkFrom (m : Machine) (history : List Event) : List Event → Option ResourceFailure
  | [] => none
  | e :: tail => match e.check m history with
    | some cause => some cause
    | none => checkFrom m (history ++ [e]) tail

end Lemma.Ir.Execution
