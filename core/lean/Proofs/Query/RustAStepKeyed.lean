module

public import Proofs.Query.RustAStepSearch

/-! Part C7c of goal 5: **`abstract_step` at `unique`, `index` and `lookup`**: `keyed` and
`lookup` (`astep/lists.rs`, part C8). C8 proves them; until then their posts are the premises
`KeyedPost` and `LookupPost`, each the post of `abstract_step` (`AStepPost`) at the call
`abstract_step` makes, and `KeyedErrPost` and `LookupErrPost`, the post of its error
(`AStepErrPost`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir

/-- The nodes of `unique` and `index`, and the node of the list. -/
def keyedNode : ir.program.Node → Option Usize
  | .Unique l | .Index l => some l
  | _ => none

theorem abstract_step_keyed {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {reps : eval.query.astep.ReadReps}
    {place : eval.outcome.Place} {more : alloc.vec.Vec eval.outcome.Place}
    {n : ir.program.Node} {lI : Usize}
    (hel : eval.query.astep.is_element ctx heap place = ok false)
    (hnode : ctx.program.exprs.nodes.val[place.expr.val]? = some n)
    (hs : keyedNode n = some lI) :
    eval.query.astep.abstract_step ctx heap depths limit reps place more =
      (do
        let (r, heap1) ← eval.query.astep.lists.keyed ctx heap { ctx, reps, limit } place lI
        ok (r, heap1, depths, more)) := by
  unfold eval.query.astep.abstract_step
  rw [hel, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [s1_node_index ctx place _ hnode, bind_ok]
  cases n <;> simp only [keyedNode, reduceCtorEq, Option.some.injEq] at hs <;> subst hs <;>
    simp only [bind_ok]

theorem abstract_step_lookup {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {reps : eval.query.astep.ReadReps}
    {place : eval.outcome.Place} {more : alloc.vec.Vec eval.outcome.Place}
    {t : Usize} {v : alloc.vec.Vec Usize}
    (hel : eval.query.astep.is_element ctx heap place = ok false)
    (hnode : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Lookup t v)) :
    eval.query.astep.abstract_step ctx heap depths limit reps place more =
      eval.query.astep.lists.lookup ctx heap depths { ctx, reps, limit } place more := by
  unfold eval.query.astep.abstract_step
  rw [hel, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [s1_node_index ctx place _ hnode, bind_ok]
  simp only [bind_ok]

/-- **Premise (part C8, `keyed`)**: the post of `abstract_step` at `π` (`unique` or `index` of
the list node `lI`), the table of depths and the places `more` unchanged. -/
def KeyedPost (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (depths : eval.query.table.DepthTable) (limit : Usize) (rr : eval.query.astep.ReadReps)
    (place : eval.outcome.Place) (lI : Usize) (more : alloc.vec.Vec eval.outcome.Place)
    (w : World) (ps : List Place) (π : Place) : Prop :=
  eval.query.astep.lists.keyed ctx heap { ctx, reps := rr, limit } place lI ⦃ r =>
    AStepPost ctx.program.exprs.nodes.val w ps π heap more (r.1, r.2, depths, more) ⦄

/-- **Premise (part C8, `lookup`)**: the post of `abstract_step` at `π` (a `lookup`). -/
def LookupPost (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (depths : eval.query.table.DepthTable) (limit : Usize) (rr : eval.query.astep.ReadReps)
    (place : eval.outcome.Place) (more : alloc.vec.Vec eval.outcome.Place)
    (w : World) (ps : List Place) (π : Place) : Prop :=
  eval.query.astep.lists.lookup ctx heap depths { ctx, reps := rr, limit } place more ⦃ r =>
    AStepPost ctx.program.exprs.nodes.val w ps π heap more r ⦄

/-- **Premise (part C8, `keyed`)**: the error of `keyed` is `AStepErrPost` (`more` unchanged). -/
def KeyedErrPost (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (limit : Usize)
    (rr : eval.query.astep.ReadReps) (place : eval.outcome.Place) (lI : Usize)
    (more : alloc.vec.Vec eval.outcome.Place) (w : World) (π : Place) : Prop :=
  eval.query.astep.lists.keyed ctx heap { ctx, reps := rr, limit } place lI ⦃ r =>
    ∀ q, r.1 = .Err q → AStepErrPost ctx.program.exprs.nodes.val w π r.2 more more q ⦄

/-- **Premise (part C8, `lookup`)**: the error of `lookup` is `AStepErrPost`. -/
def LookupErrPost (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (depths : eval.query.table.DepthTable) (limit : Usize) (rr : eval.query.astep.ReadReps)
    (place : eval.outcome.Place) (more : alloc.vec.Vec eval.outcome.Place)
    (w : World) (π : Place) : Prop :=
  eval.query.astep.lists.lookup ctx heap depths { ctx, reps := rr, limit } place more ⦃ r =>
    ∀ q, r.1 = .Err q → AStepErrPost ctx.program.exprs.nodes.val w π r.2.1 more r.2.2.2 q ⦄

/-- **The growth of `keyed`** (sl-run-3, the additive room): at most `G` cells; `keyed` adds no
place to `more`. -/
def KeyedGrow (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (limit : Usize)
    (rr : eval.query.astep.ReadReps) (place : eval.outcome.Place) (lI : Usize) (G : Nat) : Prop :=
  eval.query.astep.lists.keyed ctx heap { ctx, reps := rr, limit } place lI ⦃ r =>
    r.2.cells.val.length ≤ heap.cells.val.length + G ⦄

/-- **The growth of `lookup`** (sl-run-3, the additive room): at most `G` cells and `G` places
added to `more`. -/
def LookupGrow (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (depths : eval.query.table.DepthTable) (limit : Usize) (rr : eval.query.astep.ReadReps)
    (place : eval.outcome.Place) (more : alloc.vec.Vec eval.outcome.Place) (G : Nat) : Prop :=
  eval.query.astep.lists.lookup ctx heap depths { ctx, reps := rr, limit } place more ⦃ r =>
    AStepGrow heap more G r ⦄

theorem astep_keyed_spec {w : World} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {rr : eval.query.astep.ReadReps}
    {ps : List Place} {place : eval.outcome.Place} {π : Place}
    {more : alloc.vec.Vec eval.outcome.Place} {n : ir.program.Node} {lI : Usize}
    (hie : eval.query.astep.is_element ctx heap place = ok false)
    (hnode : ctx.program.exprs.nodes.val[place.expr.val]? = some n)
    (hs : keyedNode n = some lI)
    (hK : KeyedPost ctx heap depths limit rr place lI more w ps π)
    (hKe : KeyedErrPost ctx heap limit rr place lI more w π) :
    eval.query.astep.abstract_step ctx heap depths limit rr place more ⦃ r =>
      AStepFull ctx.program.exprs.nodes.val w ps π heap more r ⦄ := by
  rw [abstract_step_keyed hie hnode hs]
  refine spec_bind (spec_and hK hKe) ?_
  rintro ⟨a, b⟩ ⟨hr, he⟩
  simp only [Std.uncurry_apply_pair]
  rw [spec_ok]
  exact ⟨hr, he⟩

theorem astep_lookup_spec {w : World} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {rr : eval.query.astep.ReadReps}
    {ps : List Place} {place : eval.outcome.Place} {π : Place}
    {more : alloc.vec.Vec eval.outcome.Place} {t : Usize} {v : alloc.vec.Vec Usize}
    (hie : eval.query.astep.is_element ctx heap place = ok false)
    (hnode : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Lookup t v))
    (hL : LookupPost ctx heap depths limit rr place more w ps π)
    (hLe : LookupErrPost ctx heap depths limit rr place more w π) :
    eval.query.astep.abstract_step ctx heap depths limit rr place more ⦃ r =>
      AStepFull ctx.program.exprs.nodes.val w ps π heap more r ⦄ := by
  rw [abstract_step_lookup hie hnode]
  exact spec_and hL hLe

/-- **`abstract_step` at `unique`/`index` with its growth** (sl-run-3): `AStepFull` and at most
`G` new cells, `more` unchanged. -/
theorem astep_keyed_grow_spec {w : World} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {rr : eval.query.astep.ReadReps}
    {ps : List Place} {place : eval.outcome.Place} {π : Place}
    {more : alloc.vec.Vec eval.outcome.Place} {n : ir.program.Node} {lI : Usize} {G : Nat}
    (hie : eval.query.astep.is_element ctx heap place = ok false)
    (hnode : ctx.program.exprs.nodes.val[place.expr.val]? = some n)
    (hs : keyedNode n = some lI)
    (hK : KeyedPost ctx heap depths limit rr place lI more w ps π)
    (hKe : KeyedErrPost ctx heap limit rr place lI more w π)
    (hG : KeyedGrow ctx heap limit rr place lI G) :
    eval.query.astep.abstract_step ctx heap depths limit rr place more ⦃ r =>
      AStepFull ctx.program.exprs.nodes.val w ps π heap more r ∧ AStepGrow heap more G r ⦄ := by
  rw [abstract_step_keyed hie hnode hs]
  refine spec_bind (spec_and (spec_and hK hKe) hG) ?_
  rintro ⟨a, b⟩ ⟨⟨hr, he⟩, hg⟩
  simp only [Std.uncurry_apply_pair]
  rw [spec_ok]
  exact ⟨⟨hr, he⟩, hg, Nat.le_add_right _ _⟩

/-- **`abstract_step` at `lookup` with its growth** (sl-run-3): `AStepFull` and `AStepGrow` at
`G`. -/
theorem astep_lookup_grow_spec {w : World} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {rr : eval.query.astep.ReadReps}
    {ps : List Place} {place : eval.outcome.Place} {π : Place}
    {more : alloc.vec.Vec eval.outcome.Place} {t : Usize} {v : alloc.vec.Vec Usize} {G : Nat}
    (hie : eval.query.astep.is_element ctx heap place = ok false)
    (hnode : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Lookup t v))
    (hL : LookupPost ctx heap depths limit rr place more w ps π)
    (hLe : LookupErrPost ctx heap depths limit rr place more w π)
    (hG : LookupGrow ctx heap depths limit rr place more G) :
    eval.query.astep.abstract_step ctx heap depths limit rr place more ⦃ r =>
      AStepFull ctx.program.exprs.nodes.val w ps π heap more r ∧ AStepGrow heap more G r ⦄ := by
  rw [abstract_step_lookup hie hnode]
  exact spec_and (spec_and hL hLe) hG

end Lemma.Link.QueryAStep
