module
public import Specification.Ir.ExpressionStorage

@[expose] public section

namespace Lemma.Ir.Execution

/-- Each expression owns a separate vector of results indexed by scope.
The outer vector and the expression index grow on the first result only. -/
structure TypeGrowth where
  rows : Growth
  entries : Growth
  results : Nat → Growth

/-- Start a fresh inference index before extending the first scope. -/
def typeStart (word : Nat) : List Event := freshEvents 16 word

/-- A new row is complete before the index can refer to it. An existing row
can grow independently, without a write to either of the outer buffers. -/
def TypeGrowth.record (g : TypeGrowth) (word entry row result : Nat)
    (used slots replacement : Nat) (found : Option (Nat × Nat)) : List Event :=
  match found with
  | none =>
    (g.results used).push result 0 ++ g.rows.push row used ++
      indexedEvents g.entries entry word used slots replacement false
  | some (slot, count) => (g.results slot).push result count

/-- Interning an existing parent and type reuses its scope identifier. -/
def scopeWrite (g : Growth) (stride used : Nat) (found : Bool) : List Event :=
  if found then [] else g.push stride used

/-- Only a positive result goes into the operand vector. An untyped child
sets the failure flag without growing the parent frame. -/
def operandWrite (g : Growth) (stride used : Nat) (typed : Bool) : List Event :=
  if typed then g.push stride used else []

/-- Each child replaces the first inactive frame. The first call has
an empty stack, so it must also acquire its root slot. -/
def frameWrite (g : Growth) (stride length top : Nat) : List Event :=
  g.writes stride length (top + 1 - length)

end Lemma.Ir.Execution
