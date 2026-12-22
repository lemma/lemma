module
public import Specification.Ir.JunctionStorage
public import Specification.Ir.IntakeStorage

/-! Storage for strict evaluation. Operand reads, outcomes and values
each use at most one slot per argument. A stated violation records the
enclosing rows, the supplied arguments and its single source, in order. -/

@[expose] public section

namespace Lemma.Ir.Execution

/-- The order predicates need two operand positions. A suspended lookup
retains neither. A completed step records them only during replay. -/
def compares : Op → Bool
  | .lt | .le | .gt | .ge | .is => true
  | _ => false


/-- The arithmetic operators borrow text or process bounded rationals.
A two-argument rounding operation can retain the step in its cause. -/
def arithmeticArity (op : Op) (n : Nat) : Bool :=
  match op with
  | .abs | .not | .toNumber | .toRatio | .textLength => n == 1
  | .round | .floor | .ceil => n == 1 || n == 2
  | .add | .sub | .mod | .mul | .div => n == 2
  | _ => false

def ArithmeticLayout (bits : Nat) (E : List Entry) (work : Nat) : Prop :=
  ∀ e ∈ E, ∀ op args, e.place.expr = .prim op args →
    arithmeticArity op args.length → op ≠ .not → (work + 4) * 96 < 2 ^ (bits - 1)

def strictArity : Expr → Option Nat
  | .violate _ args _ => some args.length
  | .prim .not [_] => some 1
  | .prim op [_, _] => if compares op then some 2 else none
  | .lower _ | .upper _ => some 1
  | .range _ _ | .member _ _ | .append _ _ | .top _ _ => some 2
  | .first _ | .last _ => some 2
  | .sizeOf _ _ => some 1
  | _ => none

/-- A new cause adds at most a subject, a source and a violation. Each
enclosing position comes from an existing frame cell. An end selection
reads the list and at most one pending place. A table row can need two
cells. An empty list raises a single source instead. Unit size reads one
place. A nonpositive scale retains both exact magnitudes, together at
most 2,048 four-byte limbs, within the minimum chunk allowance. -/
def StrictLayout (bits : Nat) (E : List Entry) (work : Nat) : Prop :=
  ∀ e ∈ E, ∀ n, strictArity e.place.expr = some n →
    n * 16 < 2 ^ (bits - 1) ∧ (work + 3) * 96 < 2 ^ (bits - 1) ∧
    max 65536 work * 16 < 2 ^ (bits - 1)

/-- Each input length is bounded by the work of the answer. Append
can materialise a value and a ready thunk per row of two tables. Map
can also add a frame and a pending thunk per row of one table.
Top materialises only the selected prefix. All three store one list
of IDs, and map records one input place. -/
def RowLayout (bits : Nat) (E : List Entry) (work : Nat) : Prop :=
  ∀ e ∈ E, ∀ a b, (e.place.expr = .append a b ∨ e.place.expr = .map a b ∨ e.place.expr = .top a b) →
    (work + 2 * (work + work) + 1) * 96 < 2 ^ (bits - 1) ∧
    max 65536 (work + work) * 8 < 2 ^ (bits - 1)

/-- A quantifier can demand one frame after selecting an element of
a table. A completed scan keeps only the list and the consulted prefix.
Its causes come from the outcomes of that prefix. -/
def QuantifierLayout (bits : Nat) (E : List Entry) (work : Nat) : Prop :=
  ∀ e ∈ E, ∀ l body, (e.place.expr = .any l body ∨ e.place.expr = .all l body) →
    (work + 4) * 96 < 2 ^ (bits - 1) ∧ max 65536 work * 8 < 2 ^ (bits - 1)

/-- Filtering and sorting read the list and one outcome per row.
The result, each merge pass and the initial positions have at most
the original row count. The comparison of two exact numbers needs at
most 2,048 four-byte limbs per buffer, within the minimum chunk allowance.
Only the first missed row can extend the heap during the scan. -/
def SelectionLayout (bits : Nat) (E : List Entry) (work : Nat) : Prop :=
  ∀ e ∈ E, ∀ l body, (e.place.expr = .filter l body ∨ ∃ d, e.place.expr = .sort l body d) →
    (work + 4) * 96 < 2 ^ (bits - 1) ∧ max 65536 work * 16 < 2 ^ (bits - 1)

/-- A sum interns its zero. Either fold may keep the partial result
when a step fails, followed by its subject, source and violation. The
read and strict operand buffers cover each row at most once. -/
def FoldLayout (bits : Nat) (E : List Entry) (work : Nat) : Prop :=
  ∀ e ∈ E, ∀ l body, (e.place.expr = .product l body ∨ ∃ t, e.place.expr = .sum l body t) →
    (work + 5) * 96 < 2 ^ (bits - 1) ∧ max 65536 work * 16 < 2 ^ (bits - 1)

/-- Find visits a prefix through the first true or failed predicate.
Its output reads include the list and at most one forced element in
addition to that prefix. Exhaustion can add a subject, a match
requirement and a violation. -/
def FindLayout (bits : Nat) (E : List Entry) (work : Nat) : Prop :=
  ∀ e ∈ E, ∀ l body, e.place.expr = .find l body →
    (work + 4) * 96 < 2 ^ (bits - 1) ∧ max 65536 work * 16 < 2 ^ (bits - 1)

/-- A bound argument reads at most its pending place. A missing input
can intern the path of its key before forwarding a fallback or retaining
a subject, a presence requirement and a single-source violation. -/
def GivenLayout (bits : Nat) (E : List Entry) (work : Nat) : Prop :=
  ∀ e ∈ E, ∀ label fallback, e.place.expr = .given label fallback →
    (work + 4) * 96 < 2 ^ (bits - 1) ∧ max 65536 (work + 1) * 16 < 2 ^ (bits - 1)

/-- A shape violation retains the declared type in a separate heap table.
A hit borrows the declaration. A miss can copy definition sets, key parts
and the dimensions of those parts before reserving a type slot. The byte
allowance for each nested buffer follows from the program size. -/
inductive ExpectedTypeWrites (cells bytes : Nat) : List Event → Prop where
  | empty : ExpectedTypeWrites cells bytes []
  | buffer {count stride} : count * stride ≤ bytes →
      ExpectedTypeWrites cells bytes (freshEvents count stride)
  | slot {g : Growth} {stride n} : stride ≤ 96 → n ≤ cells + 1 →
      ExpectedTypeWrites cells bytes (g.push stride n)
  | append {xs ys} : ExpectedTypeWrites cells bytes xs → ExpectedTypeWrites cells bytes ys →
      ExpectedTypeWrites cells bytes (xs ++ ys)

/-- A supplied row count allocates one temporary array of thunk IDs.
Each row can add its position, an instance with an empty argument
slice, its value and a ready thunk. The final list owns the ordered
array. Each insertion can reuse an existing cell. -/
inductive RowWrites (bound : Nat) (store : Nat → Nat → List Event → Prop) :
    List Event → Prop where
  | empty : RowWrites bound store []
  | piece {n size events} : n ≤ bound → size ≤ 16 → store n size events →
      RowWrites bound store events
  | append {xs ys} : RowWrites bound store xs → RowWrites bound store ys →
      RowWrites bound store (xs ++ ys)

/-- A supplied scalar borrows the request until the heap stores it.
A Boolean or a small number needs no words. A large number needs at
most 2,048 limbs. Text is charged to its length in the request, even
though it adds at most one cell. -/
inductive SuppliedWrites (bound : Nat) (words : Nat → List Event → Prop) : List Event → Prop where
  | empty : SuppliedWrites bound words []
  | scalar {count events} : count ≤ max 2048 bound → words count events →
      SuppliedWrites bound words events

/-- A supplied numeric range reads the left and right number in that
order. It can stop at either number. Once both are available it uses
the ordinary interval comparison and stores one ordered interval. -/
inductive RangeWrites (bound : Nat) (number : List Event → Prop)
    (interval : Nat → List Event → Prop) : List Event → Prop where
  | left {xs} : number xs → RangeWrites bound number interval xs
  | right {xs ys} : number xs → number ys → RangeWrites bound number interval (xs ++ ys)
  | ordered {xs ys zs n} : number xs → number ys → n ≤ bound → interval n zs →
      RangeWrites bound number interval ((xs ++ ys) ++ zs)

/-- A list of self-contained inputs holds one temporary ID per item.
The suffix after a suspended cursor precedes the complete read. Ready
thunks replace the temporary IDs in order, and the final heap entry
stores the same sequence. A refused write ends the allocation history. -/
inductive InputListWrites (element storage : List Event → Prop) : List Event → Prop where
  | empty : InputListWrites element storage []
  | item {writes} : element writes → InputListWrites element storage writes
  | ids {writes} : storage writes → InputListWrites element storage writes
  | append {xs ys} : InputListWrites element storage xs → InputListWrites element storage ys →
      InputListWrites element storage (xs ++ ys)

/-- Each named path costs a walk up to the nearest cached ancestor and
one cache entry per new segment on the way down. Only applications and
rows need a frame. A row reads its list and at most one pending element.
The root instance and frame writes follow the heap's storage protocol.
A refusal ends the history at the reservation that failed. -/
inductive RouteWrites (bound : Nat) (cell : List Event → Prop) : List Event → Prop where
  | empty : RouteWrites bound cell []
  | reads {stride count : Nat} : stride ≤ 16 → count ≤ 2 * bound →
      RouteWrites bound cell (freshEvents count stride)
  | cache {xs} : PathWrites (bound + 1) xs → RouteWrites bound cell xs
  | heap {xs} : cell xs → RouteWrites bound cell xs
  | append {xs ys} : RouteWrites bound cell xs → RouteWrites bound cell ys →
      RouteWrites bound cell (xs ++ ys)

end Lemma.Ir.Execution
