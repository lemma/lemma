module
public import Specification.Ir.LabelFree
public import Specification.Ir.RequiredOrder

public import Specification.Link.Query
public import Specification.Link.QueryReps

/-! The contract of `query` and `required` of the Rust, split in two.

- `QueryCorrect`, `RequiredCorrect`: the call returns; what it returns stands for exactly the keys of
  `Open` and `Known`, or of `RequiredByForm`, or it is a stop for the indices (`Stop.Index`). Step 6 of
  `archive/NO_LIMITS_PLAN.md`.
- `QueryWork`, `RequiredWork`: for a work, the call does not stop when the machine has the indices
  that the work asks. `rustWorks` (`Theorems.lean`) has the works.

`QueryRefines` and `RequiredRefines` follow from the two (`queryRefines_of`, `requiredRefines_of`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The inputs of `query` and `required`: Rust data that stand for the Lean data and are well formed, with
the memo of an answer for every place of the request, at a place of that answer. The heap is any one
in which they do, such as the one that `total` returns (`QueryContract.inputs_of_total`) or the one that
the runtime keeps after an explanation. -/
structure QueryInputs (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (π : Place) : Prop where
  rep : CtxRep ctx heap c
  wf : WfCtx ctx heap
  small : CellsSmall heap
  representable : c.Fits
  precision : c.δ = δRust
  setup : Setup c c.ann
  memo : MemoRep c ctx.program.exprs.nodes.val heap memo es
  total : TotalLaw c es
  place : PlaceRep ctx.program.exprs.nodes.val heap place π
  entry : HasEntry es π

/-- What `query` returns stands for `Open` and `Known`; the edges and the ends of both
graphs are between their nodes; and the open graph has no end exactly when it spells no key. -/
def QueryGood (c : Ctx) (π : Place) (g : eval.query.graph.KeyGraph × eval.query.graph.KeyGraph) :
    Prop :=
  (∀ k, Open c c.ann π k ↔ (decodeGraph g.1).Spells k) ∧
    (∀ k, Known c c.ann π k ↔ (decodeGraph g.2).Spells k) ∧
    GraphWf g.1 ∧ GraphWf g.2 ∧
    (g.1.ends.val = [] ↔ ∀ k, ¬ (decodeGraph g.1).Spells k)

/-- The path identifiers represent precisely the selected predicate, each once and in the order in
which they were found. -/
def KeyFound (required : Key → Prop) (heap2 : eval.heap.Heap) :
    eval.query.machine.RequiredKeys → Prop
  | .All => ∀ k, required k
  | .Keys ks => ks.val.Nodup ∧
    (∃ xs, List.Forall₂ (fun i k => PathRep heap2 i.val k) ks.val xs) ∧
      ∀ xs, List.Forall₂ (fun i k => PathRep heap2 i.val k) ks.val xs →
        ∀ k, required k ↔ k ∈ xs

/-- The path identifiers represent precisely the selected predicate, in ascending order
(`Key.Before`). -/
def KeyAnswer (required : Key → Prop) (heap2 : eval.heap.Heap) :
    eval.query.machine.RequiredKeys → Prop
  | .All => ∀ k, required k
  | .Keys ks =>
    (∃ xs, List.Forall₂ (fun i k => PathRep heap2 i.val k) ks.val xs) ∧
      ∀ xs, List.Forall₂ (fun i k => PathRep heap2 i.val k) ks.val xs →
        xs.Pairwise Key.Before ∧ ∀ k, required k ↔ k ∈ xs

abbrev RequiredGood (c : Ctx) (π : Place) := KeyAnswer (Required c c.ann π)

/-- **`query` is correct**: it returns the graphs of `Open` and `Known`, or stops for the
indices. -/
def QueryCorrect : Prop :=
  ∀ ctx heap c memo es place π, QueryInputs ctx heap c memo es place π →
    ∃ r heap2, eval.query ctx heap memo place = .ok (r, heap2) ∧
      match r with
      | .Ok g => QueryGood c π g
      | .Err s => s = .Index

/-- **`required` is correct**: it returns the keys of `Required` in ascending order, or stops for the
indices. -/
def RequiredCorrect : Prop :=
  ∀ ctx heap c memo es place π, QueryInputs ctx heap c memo es place π →
    ∃ r heap2, eval.required ctx heap memo place = .ok (r, heap2) ∧
      match r with
      | .Ok mk => RequiredGood c π heap2 mk
      | .Err s => s = .Index

/-- **The work of `query`**: it does not stop when the machine has the indices that the cells of the
heap it starts in and `q` ask. -/
def QueryWork (q : Ctx → Annotations → Place → Nat) : Prop :=
  ∀ ctx heap c memo es place π, QueryInputs ctx heap c memo es place π →
    64 * (heap.cells.val.length + q c c.ann π) < 2 ^ Usize.numBits →
    ∀ r heap2, eval.query ctx heap memo place = .ok (r, heap2) → ∃ g, r = .Ok g

/-- **The work of `required`**: it does not stop when the machine has the indices that the cells of the
heap it starts in and `m` ask. -/
def RequiredWork (m : Ctx → Annotations → Place → Nat) : Prop :=
  ∀ ctx heap c memo es place π, QueryInputs ctx heap c memo es place π →
    64 * (heap.cells.val.length + m c c.ann π) < 2 ^ Usize.numBits →
    ∀ r heap2, eval.required ctx heap memo place = .ok (r, heap2) → ∃ mk, r = .Ok mk

end Lemma.Link
