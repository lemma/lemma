module
public import Specification.Ir.ExpressionStorage

@[expose] public section

namespace Lemma.Ir.Execution

/-- Discovery visits all definitions with one reusable stack. Its two
vectors of entries grow independently. The slot array is replaced at half
occupancy. -/
structure SearchGrowth where
  stack : Growth
  entries : Growth
  applications : Growth

/-- Allocate the empty name index and the visit marks in that order. -/
def searchStart (nodes word : Nat) : List Event :=
  freshEvents 16 word ++ freshEvents nodes word

/-- Push children after the parent has been popped. Capacity is retained
across roots and across definitions. A previously marked node has no pushes. -/
def SearchGrowth.pushes (g : SearchGrowth) (word high top count : Nat) : List Event :=
  g.stack.writes word high (top + count - high)

/-- A name is registered only on its first encounter within a definition.
Its application record follows the successful index insertion. -/
def SearchGrowth.record (g : SearchGrowth)
    (entry word application used slots replacement : Nat) (known : Bool) : List Event :=
  indexedEvents g.entries entry word used slots replacement known ++
    if known then [] else g.applications.push application used

end Lemma.Ir.Execution
