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
  | .abs | .not | .toNumber | .toRatio | .textLength
  | .sqrt | .exp | .log | .sin | .cos | .tan | .asin | .acos | .atan => n == 1
  | .round | .floor | .ceil => n == 1 || n == 2
  | .add | .sub | .mod | .mul | .div | .pow => n == 2
  | _ => false

def ArithmeticLayout (bits : Nat) (E : List Entry) (work : Nat) : Prop :=
  ∀ e ∈ E, ∀ op args, e.place.expr = .prim op args →
    arithmeticArity op args.length → op ≠ .not → (work + 4) * 96 < 2 ^ (bits - 1)

def strictArity : Expr → Option Nat
  | .violate _ args _ => some args.length
  | .lookup _ keys => some (keys.length + 1)
  | .prim .not [_] => some 1
  | .prim op [_, _] => if compares op then some 2 else none
  | .lower _ | .upper _ => some 1
  | .range _ _ | .member _ _ | .append _ _ | .top _ _ => some 2
  | .first _ | .last _ => some 2
  | .sizeOf _ _ => some 1
  | _ => none

/-- A new cause adds at most a subject, a source and a violation. Each
enclosing position comes from an existing frame cell. An end selection
reads the list and at most one pending place. Lookup borrows the key
values. One vector holds the table place and the key places, in that
order. A missing match records only the key IDs. A table row can need two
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

/-- A list element contributes at most one forced place before its key.
Each key member can intern a frame. Only a memo hit appends the member
place and its outcome. An absent key ends the scan at that frame. -/
inductive KeyReadWrites (width : Nat) (frame : List Event → Prop) : List Event → Prop where
  | empty : KeyReadWrites width frame []
  | member {events} : frame events → KeyReadWrites width frame events
  | place {g : Growth} {stride n} : stride ≤ 16 → n ≤ width →
      KeyReadWrites width frame (g.push stride n)
  | result {g : Growth} {stride n} : stride ≤ 16 → n < width →
      KeyReadWrites width frame (g.push stride n)
  | append {xs ys} : KeyReadWrites width frame xs → KeyReadWrites width frame ys →
      KeyReadWrites width frame (xs ++ ys)

/-- The first pass can suspend after any element. The collecting pass
stores the list place once, the reads of each element in order and one
item per element. A stored row is converted to an instance value only
after the last read. A row contributes at most one operand in addition
to its key fields. -/
inductive KeyScanWrites (rows width : Nat) (frame : List Event → Prop)
    (operands : Nat → List Event → Prop) : List Event → Prop where
  | empty : KeyScanWrites rows width frame operands []
  | element {xs} : KeyReadWrites width frame xs → KeyScanWrites rows width frame operands xs
  | list {stride} : stride ≤ 16 → KeyScanWrites rows width frame operands (freshEvents 1 stride)
  | item {g : Growth} {stride n} : stride ≤ 64 → n < rows →
      KeyScanWrites rows width frame operands (g.push stride n)
  | reads {xs} : operands (1 + rows * (width + 1)) xs →
      KeyScanWrites rows width frame operands xs
  | values {xs} : operands (rows * (width + 1)) xs →
      KeyScanWrites rows width frame operands xs
  | row {xs} : frame xs → KeyScanWrites rows width frame operands xs
  | append {xs ys} : KeyScanWrites rows width frame operands xs →
      KeyScanWrites rows width frame operands ys → KeyScanWrites rows width frame operands (xs ++ ys)

/-- A parsed row uses an instance and two offsets into the input values.
An empty range contributes its original ID, in row and field order.
Each comparison keeps its own scratch requests, even on a failed write. -/
inductive KeyRowsWrites (values : Nat) (compare : List Event → Prop) : List Event → Prop where
  | empty : KeyRowsWrites values compare []
  | row {g : Growth} {stride n} : stride ≤ 24 → n < values →
      KeyRowsWrites values compare (g.push stride n)
  | order {xs} : compare xs → KeyRowsWrites values compare xs
  | part {g : Growth} {stride n} : stride ≤ 8 → n < values →
      KeyRowsWrites values compare (g.push stride n)
  | append {xs ys} : KeyRowsWrites values compare xs → KeyRowsWrites values compare ys →
      KeyRowsWrites values compare (xs ++ ys)

/-- Grouping conflict candidates and building the lookup index share
the same storage bounds. Every retained row has a
distinct position in the input. The range and group indexes gain at most
one entry per row. The individual sorts, including their comparisons,
start from the same history as the surrounding index operations. -/
inductive ConflictWrites (rows : Nat) (index order : List Event → Prop) : List Event → Prop where
  | empty : ConflictWrites rows index order []
  | table {xs} : index xs → ConflictWrites rows index order xs
  | sort {xs} : order xs → ConflictWrites rows index order xs
  | space {n stride} : n ≤ rows → stride ≤ 24 →
      ConflictWrites rows index order (freshEvents n stride)
  | push {g : Growth} {n stride} : n < rows → stride ≤ 24 →
      ConflictWrites rows index order (g.push stride n)
  | append {xs ys} : ConflictWrites rows index order xs → ConflictWrites rows index order ys →
      ConflictWrites rows index order (xs ++ ys)

/-- Key diagnostics share a subject. Empty ranges precede conflicting
rows, and a conflicting row borrows its ordered key from the input.
Only interning a fresh source can require storage for that key. The
first-occurrence index and result vector grow with distinct sources. -/
inductive KeyIssueWrites (values : Nat)
    (subject : List Event → Prop) (source : Nat → List Event → Prop)
    (merge : List Event → Prop) (violation : Nat → List Event → Prop) : List Event → Prop where
  | empty : KeyIssueWrites values subject source merge violation []
  | owner {xs} : subject xs → KeyIssueWrites values subject source merge violation xs
  | cause {xs width} : width ≤ values → source width xs →
      KeyIssueWrites values subject source merge violation xs
  | keep {xs} : merge xs → KeyIssueWrites values subject source merge violation xs
  | finish {xs count} : count ≤ values → violation count xs →
      KeyIssueWrites values subject source merge violation xs
  | append {xs ys} : KeyIssueWrites values subject source merge violation xs →
      KeyIssueWrites values subject source merge violation ys →
      KeyIssueWrites values subject source merge violation (xs ++ ys)

/-- A table hit reuses the cell and its lookup index. On a miss the
lookup is built privately, then the payloads and the publication slots
are reserved. A refusal at any stage stops before the cell is visible. -/
inductive TableWrites (build rows fields registry cell mapping : List Event → Prop) :
    List Event → Prop where
  | hit : TableWrites build rows fields registry cell mapping []
  | lookup {a} : build a → TableWrites build rows fields registry cell mapping a
  | rowData {a b} : build a → rows b →
      TableWrites build rows fields registry cell mapping (a ++ b)
  | fieldData {a b c} : build a → rows b → fields c →
      TableWrites build rows fields registry cell mapping (a ++ b ++ c)
  | registrySlot {a b c d} : build a → rows b → fields c → registry d →
      TableWrites build rows fields registry cell mapping (a ++ b ++ c ++ d)
  | cellSlot {a b c d e} : build a → rows b → fields c → registry d → cell e →
      TableWrites build rows fields registry cell mapping (a ++ b ++ c ++ d ++ e)
  | publish {a b c d e f} : build a → rows b → fields c → registry d → cell e → mapping f →
      TableWrites build rows fields registry cell mapping (a ++ b ++ c ++ d ++ e ++ f)

/-- A keyed result parses the operands and records empty keys before
testing conflicts. A refusal keeps exactly the prefix through that
request. The final write is either an ordered diagnostic, a Boolean
or the table and its index. -/
inductive KeyResultWrites (scan conflicts issues boolean table : List Event → Prop) :
    List Event → Prop where
  | parse {a} : scan a → KeyResultWrites scan conflicts issues boolean table a
  | emptyParts {a b} : scan a → scan b → KeyResultWrites scan conflicts issues boolean table (a ++ b)
  | check {a b c} : scan a → scan b → conflicts c →
      KeyResultWrites scan conflicts issues boolean table (a ++ b ++ c)
  | finish {a b c d} : scan a → scan b → conflicts c → (issues d ∨ boolean d ∨ table d) →
      KeyResultWrites scan conflicts issues boolean table (a ++ b ++ c ++ d)

/-- A suspended keyed scan returns before the strict operand pass.
A strict violation returns without parsing a table. -/
inductive KeyStepWrites (scan strict result : List Event → Prop) : List Event → Prop where
  | visit {a} : scan a → KeyStepWrites scan strict result a
  | gather {a b} : scan a → strict b → KeyStepWrites scan strict result (a ++ b)
  | finish {a b c} : scan a → strict b → result c → KeyStepWrites scan strict result (a ++ b ++ c)

end Lemma.Ir.Execution
