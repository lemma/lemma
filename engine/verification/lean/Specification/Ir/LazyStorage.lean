module
public import Specification.Ir.ChunkStorage
public import Specification.Ir.Answers

/-! A list literal constructs its pending elements in order. The
temporary vector holds one id per expression. Only a miss in the heap
needs room for a permanent range. -/

@[expose] public section

namespace Lemma.Ir.Execution

/-- Each element can intern one pending thunk. The final list occupies
one more cell, and can share a chunk with previously stored id ranges. -/
def ListLayout (bits : Nat) (E : List Entry) (work : Nat) : Prop :=
  ∀ e ∈ E, ∀ xs ty, e.place.expr = .list xs ty →
    (work + xs.length + 1) * 96 < 2 ^ (bits - 1) ∧
    max 65536 xs.length * 8 < 2 ^ (bits - 1)

/-- An application appends its own path segment and then the position
of each enclosing binder, nearest first. It interns one pending thunk
per argument, the instance and its value. Walking the linked frames
directly requires no binder or position vector. -/
def ApplicationLayout (bits : Nat) (E : List Entry) (work : Nat) : Prop :=
  ∀ e ∈ E, ∀ f n args, e.place.expr = .apply f n args →
    (work + e.place.frame.positions.length + args.length + 3) * 96 < 2 ^ (bits - 1) ∧
    max 65536 args.length * 16 < 2 ^ (bits - 1)

end Lemma.Ir.Execution
