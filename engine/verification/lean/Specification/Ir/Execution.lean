module
public import Specification.Ir.Answers

/-! Resources for a single call. The events describe the mathematical computation
in program order, independently of any machine's response. Sizes are natural numbers
before conversion to machine words. -/

@[expose] public section

namespace Lemma.Ir.Execution

inductive Event where
  | input (value : Nat)
  | index (value : Nat)
  | allocate (bytes : Nat)
  | release (bytes : Nat)

structure Machine where
  bits : Nat
  positive : 0 < bits
  /-- The allocator may distinguish calls of equal size by their prior history. -/
  grants : List Event → Nat → Bool

inductive ResourceFailure where
  | input (value : Nat)
  | index (value : Nat)
  | layout (bytes : Nat)
  | refused (bytes : Nat)

inductive Run (α : Type) where
  | returned (answer : α)
  | stopped (cause : ResourceFailure)
  | broken

/-- An index event checks representability only. Proving that an access is in
bounds is a separate obligation of the caller. A layout must fit signed isize. -/
def Event.check (m : Machine) (prior : List Event) : Event → Option ResourceFailure
  | .input n => if n < 2 ^ m.bits then none else some (.input n)
  | .index n => if n < 2 ^ m.bits then none else some (.index n)
  | .allocate n =>
    if n < 2 ^ (m.bits - 1) then
      if m.grants prior n then none else some (.refused n)
    else some (.layout n)
  | .release _ => none

def InputFits (m : Machine) (events : List Event) : Prop :=
  ∀ n, Event.input n ∈ events → n < 2 ^ m.bits

def Addressable (bits : Nat) (events : List Event) : Prop :=
  (∀ n, Event.index n ∈ events → n < 2 ^ bits) ∧
  (∀ n, Event.allocate n ∈ events → n < 2 ^ (bits - 1))

def Sufficient (m : Machine) (events : List Event) : Prop :=
  Addressable m.bits events ∧
  ∀ prior n rest, events = prior ++ .allocate n :: rest → m.grants prior n = true

/-- Only the first unsuccessful required event can justify a stop. -/
def ResourceFailureAt (m : Machine) (events : List Event) (cause : ResourceFailure) : Prop :=
  ∃ prior e rest, events = prior ++ e :: rest ∧ e.check m prior = some cause ∧
    ∀ pre a post, prior = pre ++ a :: post → a.check m pre = none

structure Correct {α : Type} (events : List Event) (law : α → Prop)
    (execute : Machine → Run α) : Prop where
  safe : ∀ m, execute m ≠ .broken
  sound : ∀ m a, execute m = .returned a → law a
  stopped : ∀ m r, execute m = .stopped r → ResourceFailureAt m events r
  completes : ∀ m, InputFits m events → Sufficient m events → ∃ a, execute m = .returned a

/-- Every evaluated entry is a root or a dependency of a later entry. -/
def Evaluation (c : Ctx) (es : List Entry) : Prop :=
  IsAnswer c es ∧ (∀ π, c.RootPlace π → HasEntry es π) ∧
    ∀ i e, es[i]? = some e → c.RootPlace e.place ∨ ReadLater es i

/-- The sweep covers the roots and all members and delayed elements
encountered by following their values. -/
def Sweep (c : Ctx) (es : List Entry) : Prop :=
  IsAnswer c es ∧ (∀ π, Swept c (Memo.ofEntries es) π → HasEntry es π) ∧
    ∀ i e, es[i]? = some e → Swept c (Memo.ofEntries es) e.place ∨ ReadLater es i

/-- A total answer covers exactly the places of the request. -/
def Total (c : Ctx) (es : List Entry) : Prop :=
  IsAnswer c es ∧ (∀ π, Placed c (Memo.ofEntries es) π → HasEntry es π) ∧
    ∀ e ∈ es, Placed c (Memo.ofEntries es) e.place

end Lemma.Ir.Execution
