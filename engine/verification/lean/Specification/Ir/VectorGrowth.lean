module
public import Specification.Ir.Preparation

@[expose] public section

namespace Lemma.Ir.Execution

/-- The allocated capacity after each successful append to a particular vector.
Replacing an element or moving a stack cursor leaves the length unchanged. -/
structure Growth where
  capacity : Nat → Nat
  fresh : capacity 0 = 0
  enough : ∀ n, n ≤ capacity n
  reuse : ∀ n, n < capacity n → capacity (n + 1) = capacity n

/-- A push asks only for the size needed for the new element. -/
def Growth.push (g : Growth) (stride length : Nat) : List Event :=
  if g.capacity length < length + 1 then [.allocate ((length + 1) * stride)] else []

/-- The requests for a contiguous sequence of appends, in insertion order. -/
def Growth.writes (g : Growth) (stride start : Nat) : Nat → List Event
  | 0 => []
  | n + 1 => g.push stride start ++ g.writes stride (start + 1) n

end Lemma.Ir.Execution
