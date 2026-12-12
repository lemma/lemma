module
public import Proofs.Steps.GivenAmountFactor

/-! Package F2-C2: the invariant of the loop over the factors of an amount, and what the loop and
the rest of the reading must give: soundness (`AmSound`) and completeness (`AmCompl`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The state of the loop over the factors, after `i` of them: the heap, the places and the outcomes
so far, and what they stand for (`rjP`, `osP`), which are what `PathsReadW` says of the first `i`
paths. -/
structure AmState (A : AmIn) (h1 : eval.heap.Heap) (reads : alloc.vec.Vec eval.outcome.Place)
    (os : alloc.vec.Vec eval.outcome.Outcome) (i : Nat) (rjP : List Place) (osP : List Outcome) :
    Prop where
  le : i ≤ A.fl.length
  ext : HeapExtends A.heap0 h1
  wf : WfHeap A.nodes h1
  small : CellsSmall h1
  len : h1.cells.val.length ≤ A.heap0.cells.val.length + A.growth i
  reads : List.Forall₂ (PlaceRep A.nodes h1) reads.val rjP
  os : List.Forall₂ (OutcomeRep A.nodes h1) os.val osP
  paths : PathsReadW A.c A.M A.w (A.ks.take i) osP rjP
  grow : ∀ S : List RoomLedger.SObj, (∀ x ∈ A.objs, x ∈ S) → Grow A.nodes S 0 A.heap0 h1

/-- The growth of the heap by a reading of the amount: no cell besides the objects of reading the
paths (`AmIn.objs`), the raises of `withinExactLimit` and the object of the outcome it gives. -/
def AmGrowY (A : AmIn) (y : eval.outcome.Stepped × eval.heap.Heap) : Prop :=
  ∀ S : List RoomLedger.SObj, (∀ x ∈ A.objs ++ A.exactObjs, x ∈ S) →
    (match y.1 with
     | .Done _ o => ∀ o', OutcomeRep A.nodes y.2 o o' → ∀ x ∈ voObjs o', x ∈ S
     | .Need _ _ => True) →
    Grow A.nodes S 0 A.heap0 y.2

/-- What the result of the reading must be, whatever it is: the heap grows by at most the cost of
the value and by no cell besides the objects of the reading (`AmGrowY`), and the places and the
outcome stand for a `ReadsSup` of the memo, or the place that is
needed stands for a place. `rjP` and `osP` are what the first `i` paths gave. -/
def AmSound (A : AmIn) (i : Nat) (rjP : List Place) (osP : List Outcome)
    (y : eval.outcome.Stepped × eval.heap.Heap) : Prop :=
  PathsReadW A.c A.M A.w (A.ks.take i) osP rjP →
    HeapExtends A.heap0 y.2 ∧ WfHeap A.nodes y.2 ∧ CellsSmall y.2 ∧
    y.2.cells.val.length ≤ A.heap0.cells.val.length + A.cost ∧ AmGrowY A y ∧
    match y.1 with
    | .Done rs o =>
      (∃ rs' o', DoneRep A.nodes y.2 rs o rs' o') ∧
        ∀ rs' o', DoneRep A.nodes y.2 rs o rs' o' →
          ReadsSup A.c A.M A.Φ A.I A.l A.Tm (.elem (.measure A.M')) (.amount A.nq A.fl) rs' o'
    | .Need q _ => ∃ πq, PlaceRep A.nodes y.2 q πq

/-- The places that a reading of the amount reads, given what the first `i` paths gave and what the
others give in an extension of the memo. -/
def AmReads (A : AmIn) (rjP rjT : List Place) (osAll : List Outcome) : List Place :=
  rjP ++ rjT ++ sizePlaces A.names osAll

/-- Completeness: for every extension of the memo and every reading of the other paths, the sizes
and the strict operator, the run gives the places and the outcome when the memo has all of them, and
otherwise the first one that it has not. -/
def AmCompl (A : AmIn) (i : Nat) (rjP : List Place) (osP : List Outcome)
    (run : Result (eval.outcome.Stepped × eval.heap.Heap)) : Prop :=
  ∀ (M' : Memo) (osT : List Outcome) (rjT : List Place) (osS : List Outcome) (o' : Outcome),
    (∀ x v, A.M x = some v → M' x = some v) →
    PathsReadW A.c M' A.w (A.ks.drop i) osT rjT →
    Gets M' (sizePlaces A.names (osP ++ osT)) osS →
    strict (osP ++ osT ++ osS) A.sup = some o' →
    ((∀ r ∈ AmReads A rjP rjT (osP ++ osT), A.M r ≠ none) →
      ∃ rs o heap', run = .ok (.Done rs o, heap') ∧
        DoneRep A.nodes heap' rs o (AmReads A rjP rjT (osP ++ osT)) o') ∧
    ((¬ ∀ r ∈ AmReads A rjP rjT (osP ++ osT), A.M r ≠ none) →
      ∃ q k heap' πq, run = .ok (.Need q k, heap') ∧ PlaceRep A.nodes heap' q πq ∧
        ∃ pre post, AmReads A rjP rjT (osP ++ osT) = pre ++ πq :: post ∧ A.M πq = none ∧
          ∀ r ∈ pre, A.M r ≠ none)

/-- Soundness and completeness of a run. -/
def AmRun (A : AmIn) (i : Nat) (rjP : List Place) (osP : List Outcome)
    (run : Result (eval.outcome.Stepped × eval.heap.Heap)) : Prop :=
  (∀ y, run = .ok y → AmSound A i rjP osP y) ∧ AmCompl A i rjP osP run

end Lemma.Link
