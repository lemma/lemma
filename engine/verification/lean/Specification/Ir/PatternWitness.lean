module
public import Specification.Ir.DecisionSchedule

@[expose] public section

namespace Lemma.Ir.PatternWitness

/-- Fill every unresolved position with the same positive index.
The supplied keys determine a fresh index when one is needed. -/
def fill (index : Nat) (p : Key) : Key :=
  p.map fun s => if s = .position 0 then .position index else s

def positionIndex : Segment → Nat
  | .position i => i
  | _ => 0

def fresh (supplied : List Key) : Nat :=
  ((supplied.flatten.map positionIndex).max?.getD 0) + 1

def meetSegment (a b : Segment) : Option Segment :=
  if a = b then some a else
    match a, b with
    | .position 0, .position j => some (.position j)
    | .position i, .position 0 => some (.position i)
    | _, _ => none

/-- Intersect only compatible path patterns. A concrete segment
constrains the corresponding wildcard in the other path. -/
def overlap : Key → Key → Option Key
  | [], [] => some []
  | a :: p, b :: q => do
    let x ← meetSegment a b
    return x :: (← overlap p q)
  | _, _ => none

/-- A finite reference construction. Refine whole compatible paths,
never the independent coordinates of a path. Deduplicate after each
pass, including when a pattern refines another completely. -/
def closure (p : Key) (support : List Key) : List Key :=
  support.foldl (fun paths q => (paths ++ paths.filterMap (overlap q)).dedup) [p]

/-- A family represents a target pattern if every key it matches is
covered. Each support pattern matching that key must cover the entire
chosen representative pattern. -/
def Represents (p : Key) (support paths : List Key) : Prop :=
  (∀ q ∈ paths, ∀ k, Key.Matches q k → Key.Matches p k) ∧
  ∀ k, Key.Matches p k → ∃ q ∈ paths, Key.Matches q k ∧
    ∀ a ∈ support, Key.Matches a k → ∀ j, Key.Matches q j → Key.Matches a j

/-- A support contains a path for every missing source at every
place inspected by a split. The same paths work for both decisions. -/
def Supports (c : Ctx) (A : Annotations) (es : List Entry) (support : List Key) : Prop :=
  ∀ π, HasEntry es π → ∀ k, SourceDemand c A π k →
    ∃ p ∈ support, Key.Matches p k ∧ ∀ j, Key.Matches p j →
      c.req j = none → c.RowsSited j → SourceDemand c A π j

/-- The caller can cache the representatives, including the fresh
index, across every guard and decision. -/
def test (point : Place → Bool → Key → Bool) (index : Nat) (paths : Key → List Key)
    (g : Place) (b : Bool) (p : Key) : Bool :=
  (paths p).any fun q => point g b (fill index q)

/-- If every compatible overlap is already present, skip closure.
The target path need not be a member of this support. -/
def closed (support : List Key) : Bool :=
  support.all fun p => support.all fun q =>
    match overlap p q with
    | none => true
    | some d => support.contains d

def samples (support : List Key) (p : Key) : List Key :=
  if closed support then p :: support.filterMap (overlap p) else closure p support

/-- A single fresh fill suffices if no intersecting support path
fixes an additional position. All fully concrete paths satisfy this. -/
def uniform (support : List Key) (p : Key) : Bool :=
  support.all fun q =>
    match overlap p q with
    | none => true
    | some d => d == p

def representatives (support : List Key) (p : Key) : List Key :=
  if uniform support p then [p] else samples support p

end Lemma.Ir.PatternWitness
