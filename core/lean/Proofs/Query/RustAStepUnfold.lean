module

public import Proofs.Query.RustAStepSpec

/-! Part C7c of goal 5: **the branches of `abstract_step`** (`astep.rs`), each as the code it runs.

- `searchNode`: the nodes whose rule is the search alone, with its mode (`Pass`, at `Choose`
  `Cond`); `searchRule`: that branch as extracted; `abstract_step_search`.
- `searchNode_of_expr`: a searched expression that is neither a projection nor `and`/`or` has such a
  node, in the mode of the rule. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
open Lemma.Link.QuerySearch

/-- The nodes whose rule in `abstract_step` is the search alone, and its mode. -/
def searchNode : ir.program.Node → Option eval.query.astep.Mode
  | .Boolean _ | .Number _ | .Text _ | .Given _ _ | .SelfInstance | .Name _ | .Binder _
  | .Apply _ _ _ | .Unit _ | .List _ _ | .Append _ _ | .Top _ _ => some .Pass
  | .Choose _ _ _ => some .Cond
  | _ => none

/-- The branch of `abstract_step` that runs the search alone, as extracted. -/
def searchRule (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (depths : eval.query.table.DepthTable) (limit : Usize) (reps : eval.query.astep.ReadReps)
    (place : eval.outcome.Place) (mode : eval.query.astep.Mode)
    (more : alloc.vec.Vec eval.outcome.Place) :
    Result ((core.result.Result eval.query.astep.AResult eval.outcome.Place) ×
      eval.heap.Heap × eval.query.table.DepthTable × (alloc.vec.Vec eval.outcome.Place)) := do
  let s ← lift (Array.to_slice (Std.Array.empty eval.outcome.Entry))
  let (r, heap1, depths1, more1) ←
    eval.query.astep.search heap depths { ctx, reps, limit } place mode s more
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← eval.query.astep.Gathered.into_result val
    ok (core.result.Result.Ok a, heap1, depths1, more1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        eval.query.astep.AResult (core.convert.FromSame eval.outcome.Place) residual
    ok (r1, heap1, depths1, more1)

/-- At a node of `searchNode`, not an element, `abstract_step` is `searchRule` in its mode. -/
theorem abstract_step_search {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {reps : eval.query.astep.ReadReps}
    {place : eval.outcome.Place} {more : alloc.vec.Vec eval.outcome.Place}
    {n : ir.program.Node} {mode : eval.query.astep.Mode}
    (hel : eval.query.astep.is_element ctx heap place = ok false)
    (hnode : ctx.program.exprs.nodes.val[place.expr.val]? = some n)
    (hs : searchNode n = some mode) :
    eval.query.astep.abstract_step ctx heap depths limit reps place more =
      searchRule ctx heap depths limit reps place mode more := by
  unfold eval.query.astep.abstract_step searchRule
  rw [hel, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [s1_node_index ctx place _ hnode, bind_ok]
  cases n <;> simp only [searchNode, reduceCtorEq, Option.some.injEq] at hs <;> subst hs <;>
    simp only [bind_ok] <;> rfl

/-- At an element, `abstract_step` gives the empty result. -/
theorem abstract_step_element {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {reps : eval.query.astep.ReadReps}
    {place : eval.outcome.Place} {more : alloc.vec.Vec eval.outcome.Place}
    (hel : eval.query.astep.is_element ctx heap place = ok true) :
    eval.query.astep.abstract_step ctx heap depths limit reps place more =
      (do
        let g ← eval.query.astep.Gathered.new
        let a ← eval.query.astep.Gathered.into_result g
        ok (core.result.Result.Ok a, heap, depths, more)) := by
  unfold eval.query.astep.abstract_step
  rw [hel, bind_ok]
  simp only [↓reduceIte]

/-- A searched expression that is neither a projection nor `and`/`or` has a node of `searchNode`,
in the mode of the rule. -/
theorem searchNode_of_expr {nodes : List ir.program.Node} {i : Nat} {x : Expr}
    (hx : ExprRep nodes i x) (hk : Searched x) (hnp : ∀ e l ds ty, x ≠ .project e l ds ty)
    (hao : ∀ es, x ≠ .and es ∧ x ≠ .or es) :
    ∃ n mode, nodes[i]? = some n ∧ searchNode n = some mode ∧ modeOf' mode = modeOf x := by
  cases hx with
  | boolean h => exact ⟨_, _, h, rfl, rfl⟩
  | number h => exact ⟨_, _, h, rfl, rfl⟩
  | text h => exact ⟨_, _, h, rfl, rfl⟩
  | givenNone h => exact ⟨_, _, h, rfl, rfl⟩
  | givenSome h => exact ⟨_, _, h, rfl, rfl⟩
  | «self» h => exact ⟨_, _, h, rfl, rfl⟩
  | «name» h => exact ⟨_, _, h, rfl, rfl⟩
  | binder h => exact ⟨_, _, h, rfl, rfl⟩
  | project => exact absurd rfl (hnp _ _ _ _)
  | apply h => exact ⟨_, _, h, rfl, rfl⟩
  | unit h => exact ⟨_, _, h, rfl, rfl⟩
  | and => exact absurd rfl (hao _).1
  | or => exact absurd rfl (hao _).2
  | choose h => exact ⟨_, _, h, rfl, rfl⟩
  | list h => exact ⟨_, _, h, rfl, rfl⟩
  | append h => exact ⟨_, _, h, rfl, rfl⟩
  | top h => exact ⟨_, _, h, rfl, rfl⟩
  | _ => exact hk.elim

theorem forall₂_ids {nodes : List ir.program.Node} {v : alloc.vec.Vec Usize} {es : List Expr}
    (he : List.Forall₂ (ExprRep nodes) (ids v) es) :
    List.Forall₂ (ExprRep nodes) ((alloc.vec.Vec.deref v).val.map (·.val)) es := by
  simpa [ids, alloc.vec.Vec.deref] using he

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

end Lemma.Link.QueryAStep
