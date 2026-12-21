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

/-- The allocator may have left room for several successive doublings. -/
def bufferEvents (available stride count : Nat) : List Event :=
  if available < count then [.allocate (count * stride)] else []

/-- Use the capacity of this particular buffer immediately before the write.
The allocator can grant different spare space on two equal-size requests. -/
def appendEvents (capacity stride length : Nat) : List Event :=
  if capacity < length + 1 then [.allocate ((length + 1) * stride)] else []

/-- A schedule for one growing vector determines its capacity at each append. -/
def Growth.push (g : Growth) (stride length : Nat) : List Event :=
  appendEvents (g.capacity length) stride length

/-- The requests for a contiguous sequence of appends, in insertion order. -/
def Growth.writes (g : Growth) (stride start : Nat) : Nat → List Event
  | 0 => []
  | n + 1 => g.push stride start ++ g.writes stride (start + 1) n

end Lemma.Ir.Execution
