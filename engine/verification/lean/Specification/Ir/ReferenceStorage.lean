module
public import Specification.Ir.VectorGrowth
public import Specification.Ir.Answers

/-! Space for forwarding a member or a bound value, and for reading
a choice. Only a successful lookup records a read. A choice can suspend
after it has already recorded the preceding conditions. -/
@[expose] public section

namespace Lemma.Ir.Execution

/-- Maximum number of places written into a fresh read buffer in one
invocation. A condition stops at the first missing or decisive outcome.
There is at most one final read of a branch or the default. -/
def forwardLimit : Expr → Option Nat
  | .name _ | .binder _ => some 1
  | .project .. => some 2
  | .choose _ branches _ => some (branches.length + 1)
  | _ => none

def forwardReads (growth : Growth) (stride count : Nat) : List Event :=
  growth.writes stride 0 count

/-- A name or projection can create a member frame. Self can intern
an instance value. A binder or choice only forwards an id. -/
def ReferenceLayout (bits : Nat) (E : List Entry) (work : Nat) : Prop :=
  ∀ e ∈ E,
    ((e.place.expr = .self ∨ (∃ l, e.place.expr = .name l) ∨
      (∃ x l ds ty, e.place.expr = .project x l ds ty)) →
      (work + 1) * 96 < 2 ^ (bits - 1)) ∧
    (∀ n, forwardLimit e.place.expr = some n → n * 16 < 2 ^ (bits - 1))

end Lemma.Ir.Execution
