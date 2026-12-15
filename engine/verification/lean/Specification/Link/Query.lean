module
public import Specification.Link.Functions

/-! `query` and `must` of the Rust as the functions of the specification (theorem 0, design q5 C.1,
C.4).

A key graph of the Rust is the Lean key graph of its numbers (`decodeGraph`). `query` and `must` of
the Rust run on the place of the answer of `total` that stands for the place, on the memo and in the
heap that `total` returns, with the rows of the limits. Each is stated to refine its Lean set of keys
(`QueryRefines`, `MustRefines`): for Rust data that stand for the Lean data and are well formed, it
returns `ok`, and what it returns stands for exactly the keys of `Needed` and `Known`, or of `Must`.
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

/-- `query` of the Rust: on the place of the answer of `total` that stands for the place, in the heap
that `total` returns, with the rows of the limits. Data that are not representable, a panic and a
place with no entry give the empty graphs. -/
noncomputable def rustQuery (c : Ctx) (L : Limits) (π : Place) : KeyGraph × KeyGraph :=
  match encodeCtx c, encodeLimits L with
  | some d, some rl =>
    match runCtx d with
    | none => (emptyGraph, emptyGraph)
    | some ctx =>
      match okOpt (eval.total ctx d.heap) with
      | none => (emptyGraph, emptyGraph)
      | some (m, h1) =>
        open Classical in
        if hp : ∃ e ∈ m.entries.val, PlaceRep ctx.program.exprs.nodes.val h1 e.place π then
          match okOpt (eval.query ctx h1 m hp.choose.place rl.rows) with
          | some ((gn, gk), _) => (decodeGraph gn, decodeGraph gk)
          | none => (emptyGraph, emptyGraph)
        else (emptyGraph, emptyGraph)
  | _, _ => (emptyGraph, emptyGraph)

/-- The keys that path ids of a heap stand for, if there are some. -/
noncomputable def decodeKeys (heap : eval.heap.Heap) (ks : alloc.vec.Vec Usize) : List Key :=
  open Classical in
  if h : ∃ xs, List.Forall₂ (fun i k => PathRep heap i.val k) ks.val xs then h.choose else []

/-- `must` of the Rust, as `rustQuery`: every key, or the keys that the path ids it returns stand
for in the heap it returns. Data that are not representable, a panic and a place with no entry give
no key. -/
noncomputable def rustMust (c : Ctx) (L : Limits) (π : Place) : MustKeys :=
  match encodeCtx c, encodeLimits L with
  | some d, some rl =>
    match runCtx d with
    | none => .keys []
    | some ctx =>
      match okOpt (eval.total ctx d.heap) with
      | none => .keys []
      | some (m, h1) =>
        open Classical in
        if hp : ∃ e ∈ m.entries.val, PlaceRep ctx.program.exprs.nodes.val h1 e.place π then
          match okOpt (eval.must ctx h1 m hp.choose.place rl.rows) with
          | some (.All, _) => .all
          | some (.Keys ks, h2) => .keys (decodeKeys h2 ks)
          | none => .keys []
        else .keys []
  | _, _ => .keys []

/-- The functions of the Rust: `Functions` of the specification, with the working precision that the
Rust decides. -/
noncomputable def rustFunctions : Functions where
  precision := δRust
  plan := rustPlan
  intake := rustIntake
  eval := fun c _ _ => rustAnswer eval.eval c
  sweep := fun c _ _ => rustAnswer eval.sweep c
  total := fun c _ _ => rustAnswer eval.total c
  explain := fun c _ _ π => rustExplain c π
  query := fun c _ L π => rustQuery c L π
  must := fun c _ L π => rustMust c L π

/-! ## The refinements -/

/-- `query`, run on a place of the answer of `total` (on the memo and in the heap that `total`
returns), with the rows of the limits, returns two key graphs that spell exactly the keys that the
answer for the place may still need (`Needed`) and those it knows (`Known`). -/
def QueryRefines : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap heap1 : eval.heap.Heap) (c : Ctx) (L : Limits)
    (rl : plan.reports.Limits) (memo : eval.outcome.Memo) (es : List Entry)
    (place : eval.outcome.Place) (π : Place),
    CtxRep ctx heap c → WfCtx ctx heap → InitialHeap heap → c.Representable → c.δ = δRust →
    Setup c c.ann L → LimitsRep rl L → L.Representable →
    eval.total ctx heap = .ok (memo, heap1) → WfHeap ctx.program.exprs.nodes.val heap1 →
    MemoRep c ctx.program.exprs.nodes.val heap1 memo es →
    PlaceRep ctx.program.exprs.nodes.val heap1 place π → HasEntry es π →
    ∃ gn gk heap2, eval.query ctx heap1 memo place rl.rows = .ok ((gn, gk), heap2) ∧
      (∀ k, Needed c c.ann L π k ↔ (decodeGraph gn).Spells k) ∧
      (∀ k, Known c c.ann L π k ↔ (decodeGraph gk).Spells k)

/-- `must`, run as `query`, returns every key, and then every key is one without which the place
never has a value (`Must`), or path ids that stand for keys in the heap it returns, and exactly the
keys of `Must`. -/
def MustRefines : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap heap1 : eval.heap.Heap) (c : Ctx) (L : Limits)
    (rl : plan.reports.Limits) (memo : eval.outcome.Memo) (es : List Entry)
    (place : eval.outcome.Place) (π : Place),
    CtxRep ctx heap c → WfCtx ctx heap → InitialHeap heap → c.Representable → c.δ = δRust →
    Setup c c.ann L → LimitsRep rl L → L.Representable →
    eval.total ctx heap = .ok (memo, heap1) → WfHeap ctx.program.exprs.nodes.val heap1 →
    MemoRep c ctx.program.exprs.nodes.val heap1 memo es →
    PlaceRep ctx.program.exprs.nodes.val heap1 place π → HasEntry es π →
    ∃ mk heap2, eval.must ctx heap1 memo place rl.rows = .ok (mk, heap2) ∧
      match mk with
      | .All => ∀ k, Must c c.ann L π k
      | .Keys ks =>
        (∃ xs, List.Forall₂ (fun i k => PathRep heap2 i.val k) ks.val xs) ∧
        ∀ xs, List.Forall₂ (fun i k => PathRep heap2 i.val k) ks.val xs →
          ∀ k, Must c c.ann L π k ↔ k ∈ xs

end Lemma.Link
