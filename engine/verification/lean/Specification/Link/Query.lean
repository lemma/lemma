module
public import Specification.Ir.LabelFree
public import Specification.Ir.ConditionalQuery
public import Specification.Ir.InspectionScan
public import Specification.Ir.ViableDemand
public import Specification.Link.Functions

/-! `query` and `required` of the Rust as the functions of the specification.

A key graph of the Rust is the Lean key graph of its numbers (`decodeGraph`). `query` and `required` of
the Rust run on the place of the answer of `total` that stands for the place, on the memo and in the
heap that `total` returns. Each is stated to refine its Lean set of keys (`QueryRefines`,
`RequiredRefines`): for Rust data that stand for the Lean data and are well formed, it returns `ok`, and
what it returns stands for exactly the keys of `Open` and `Known`, or of `Required`, or it is a stop
for its work (`Returns`).
`rustFunctions` is the `Functions` that the functions of the Rust give. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-! ## Key graphs -/

/-- A part of a key that an edge of a Rust key graph spells. -/
def decodeSegPat : eval.query.graph.SegPat → SegPat
  | .Label u => .label u.val
  | .Application u => .application u.val
  | .Positions a b => .positions a.val b.val
  | .AnyPosition => .anyPosition

/-- A Rust key graph is the Lean key graph of its numbers. -/
def decodeGraph (g : eval.query.graph.KeyGraph) : KeyGraph where
  nodes := g.nodes.val
  edges := g.edges.val.map fun e => (e.1.val, decodeSegPat e.2.1, e.2.2.val)
  ends := g.ends.val.map (·.val)

/-- The key graph with no node: it spells no key. -/
def emptyGraph : KeyGraph := ⟨0, [], []⟩

/-! ## The functions of the Rust -/

/-- A function of the Rust that runs on the place of the answer of `total` that stands for a place,
on the memo and in the heap that `total` returns. It is broken when `total` gives no answer with an
entry for the place. -/
noncomputable def onTotal {α β : Type} (work : Nat) (c : Ctx) (π : Place)
    (run : eval.context.Ctx → eval.heap.Heap → eval.outcome.Memo → eval.outcome.Place →
      Result (core.result.Result α eval.storage.Stop × eval.heap.Heap))
    (f : α → eval.heap.Heap → β) : Execution.Run β :=
  match encodeCtx c with
  | none => .broken
  | some d =>
    match runCtx d with
    | some (.Ok ctx) =>
      match okOpt (eval.total ctx d.heap) with
      | some (.Ok m, h1) =>
        open Classical in
        if hp : ∃ e ∈ m.entries.val, PlaceRep ctx.program.exprs.nodes.val h1 e.place π then
          runStop work (run ctx h1 m hp.choose.place) f
        else .broken
      | _ => .broken
    | _ => .broken

/-- `query` of the Rust: on the place of the answer of `total` that stands for the place, in the heap
that `total` returns. -/
noncomputable def rustQuery (W : Works) (c : Ctx) (A : Annotations) (π : Place) :
    Execution.Run (KeyGraph × KeyGraph) :=
  onTotal (W.query c A π) c π eval.query fun g _ => (decodeGraph g.1, decodeGraph g.2)

/-- The keys that path ids of a heap stand for, if there are some. -/
noncomputable def decodeKeys (heap : eval.heap.Heap) (ks : alloc.vec.Vec Usize) : List Key :=
  open Classical in
  if h : ∃ xs, List.Forall₂ (fun i k => PathRep heap i.val k) ks.val xs then h.choose else []

/-- `required` of the Rust, as `rustQuery`: every key, or the keys that the path ids it returns stand
for in the heap it returns. -/
noncomputable def rustRequired (W : Works) (c : Ctx) (A : Annotations) (π : Place) :
    Execution.Run RequiredKeys :=
  onTotal (W.required c A π) c π eval.required fun mk h2 =>
    match mk with
    | .All => .all
    | .Keys ks => .keys (decodeKeys h2 ks)

/-- The functions of the Rust: `Functions` of the specification, with the working precision that the
Rust decides, for the work of the calls. -/
noncomputable def rustFunctions (W : Works) : Functions where
  precision := δRust
  machine := rustMachine
  plan := rustPlan W
  lists := rustLists W
  intake := rustIntake W
  eval := fun c _ => rustAnswer W eval.eval EvalLaw c
  sweep := fun c _ => rustAnswer W eval.sweep SweepLaw c
  total := fun c _ => rustAnswer W eval.total TotalLaw c
  explain := fun c _ π => rustExplain W c π
  query := rustQuery W
  required := rustRequired W

/-! ## The refinements -/

/-- `query`, run on a place of the answer of `total` (on the memo and in the heap that `total`
returns), returns two key graphs that spell exactly `Open` and `Known`, or it stops for
its work. -/
def QueryRefines (W : Works) : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap heap1 : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry)
    (place : eval.outcome.Place) (π : Place),
    CtxRep ctx heap c → WfCtx ctx heap → InitialHeap c heap → c.Fits → c.δ = δRust →
    Setup c c.ann →
    eval.total ctx heap = .ok (.Ok memo, heap1) → WfHeap ctx.program.exprs.nodes.val heap1 →
    MemoRep c ctx.program.exprs.nodes.val heap1 memo es →
    PlaceRep ctx.program.exprs.nodes.val heap1 place π → HasEntry es π →
    ∃ r heap2, eval.query ctx heap1 memo place = .ok (r, heap2) ∧
      Returns (W.query c c.ann π) r fun g =>
        (∀ k, Open c c.ann π k ↔ (decodeGraph g.1).Spells k) ∧
        (∀ k, Known c c.ann π k ↔ (decodeGraph g.2).Spells k)

/-- `required`, run as `query`, returns every key, and then every key is in `Required`, or path ids
that stand for keys in the heap it returns: exactly the keys of `Required`, in ascending order
(`Key.Before`); or it stops for its work. -/
def RequiredRefines (W : Works) : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap heap1 : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry)
    (place : eval.outcome.Place) (π : Place),
    CtxRep ctx heap c → WfCtx ctx heap → InitialHeap c heap → c.Fits → c.δ = δRust →
    Setup c c.ann →
    eval.total ctx heap = .ok (.Ok memo, heap1) → WfHeap ctx.program.exprs.nodes.val heap1 →
    MemoRep c ctx.program.exprs.nodes.val heap1 memo es →
    PlaceRep ctx.program.exprs.nodes.val heap1 place π → HasEntry es π →
    ∃ r heap2, eval.required ctx heap1 memo place = .ok (r, heap2) ∧
      Returns (W.required c c.ann π) r fun mk =>
        match mk with
        | .All => ∀ k, Required c c.ann π k
        | .Keys ks =>
          (∃ xs, List.Forall₂ (fun i k => PathRep heap2 i.val k) ks.val xs) ∧
          ∀ xs, List.Forall₂ (fun i k => PathRep heap2 i.val k) ks.val xs →
            xs.Pairwise Key.Before ∧ ∀ k, Required c c.ann π k ↔ k ∈ xs

end Lemma.Link
