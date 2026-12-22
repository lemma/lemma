module
public import Specification.Link.BinderStorage
public import Specification.Ir.TypeStorage

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir.Execution

namespace Lemma.Link

/-- Each active expression has its own operand vector. The frame stack
keeps its high-water mark as siblings enter and leave. -/
structure InferenceLayout where
  copies : BinderLayout
  word : Usize
  entry : Usize
  /-- Header of a vector stored in a type or dimension table. -/
  row : Usize
  result : Usize
  frame : Usize
  operand : Usize
  memo : TypeGrowth
  stack : Growth
  scope : Usize
  scopes : Growth
  children : Usize → Usize → Growth
  /-- Name resolution queues an expression index and its own binder scope. -/
  resolution : Usize
  pendingNames : Growth
  /-- Word queues contain distinct holders or reachable measures in discovery order. -/
  measureQueue : Growth
  /-- Each inferred unit factor uses the same working storage as a declared
  dimension. A nonzero term owns a measure index and its signed exponent.
  Cancellation emits no term. The final coefficients use copies.sizes.dimension. -/
  term : Usize
  dimensionTerms : Growth
  /-- Ranking entries own both the inherited scope and the operand ranks. -/
  rankingItem : Usize
  rankingQueue : Growth
  rankPair : Usize

/-- Upper bounds for the concrete planner buffers on the supported targets. -/
structure InferenceLayout.Fits (s : InferenceLayout) : Prop where
  wordSize : s.word.val ≤ 8
  entrySize : s.entry.val ≤ 32
  rowSize : s.row.val ≤ 24
  resultSize : s.result.val ≤ 128
  frameSize : s.frame.val ≤ 128
  operandSize : s.operand.val ≤ 128
  scopeSize : s.scope.val ≤ 128
  resolutionSize : s.resolution.val ≤ 128
  rankingSize : s.rankingItem.val ≤ 128
  pairSize : s.rankPair.val ≤ 16
  termSize : s.term.val ≤ 48

/-- A dimension term holds a measure ID, a sign and a vector of limbs.
On a narrow target the ID and the vector fields each occupy one word. -/
structure InferenceLayout.Native (s : InferenceLayout) : Prop extends s.Fits where
  narrowTerm : System.Platform.numBits = 32 → s.term.val ≤ 24

/-- All schedules preserve the 64-bit bound. Local dimension reads also
fit the executing target, including a 32-bit evaluator. -/
structure InferenceLayout.ReadSize (s : InferenceLayout) (nested : Bool)
    (events : List Event) : Prop where
  wide : s.Fits → Addressable 64 events
  native : nested = false → s.Native → Addressable System.Platform.numBits events

/-- Checking a child copies its operands before transferring the complete
entry into the queue. An empty operand list needs no reservation. -/
def InferenceLayout.rankOperands (s : InferenceLayout) (count : Nat) : List Event :=
  freshEvents count s.rankPair.val

/-- Install binders from the outside in. Copying precedes the search for
an existing node, so even a hit can require space for the type itself. -/
def InferenceLayout.bind (s : InferenceLayout) (t : ir.syntax.Ty)
    (used : Nat) (found : Bool) : List Event :=
  s.copies.sizes.typeCopy t ++ scopeWrite s.scopes s.scope.val used found

/-- A list supplies its element type. A keyed list first copies the
candidate definition set, even when validation rejects the set. Key
descriptors remain in the operand and need no copy. -/
def InferenceLayout.listBase (s : InferenceLayout) : ir.syntax.Ty → List Event
  | .Elem _ => []
  | .List e => s.copies.sizes.element e
  | .Keyed ids _ => freshEvents ids.val.length s.copies.sizes.word

/-- Only a valid element type can extend the scope. Its buffers move
into the scope node without a second copy. -/
def InferenceLayout.body (s : InferenceLayout) (t : ir.syntax.Ty)
    (used : Nat) (found : Option Bool) : List Event :=
  s.listBase t ++ match found with
  | none => []
  | some hit => scopeWrite s.scopes s.scope.val used hit

end Lemma.Link
