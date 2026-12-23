module
public import Proofs.Query.DirectMerge
public import Proofs.Query.FoldOperands

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.eval Lemma.eval.query.astep Lemma.plan.occurrences.Direct.Insts
open Lemma.Link.QueryTable Lemma.Link.QueryAStep

variable (ctx : context.Ctx) (h : heap.Heap) (rr : ReadReps) (p : outcome.Place)
  (more : alloc.vec.Vec outcome.Place)

/-- In the direct specialization, refusal is impossible even before we
    know whether this node has operands to fold. -/
theorem operands_granted (n : ir.program.Node) (reason : storage.Stop)
    (call : try_fold_operands (Lemma_irPlanPremisesTableBuffer outcome.Place)
      ctx h p n () = ok (.Err reason,())) : False := by
  cases n <;> simp [try_fold_operands,direct_fold_places,lift,HeapSpec.bind_eq_ok] at call
  obtain ⟨_,_,_,_,_,(_|e),_,bad⟩ := call <;>
    simp [HeapSpec.bind_eq_ok] at bad

abbrev StepAnswer := Result (DirectResult AResult)

def searchAnswer (mode : Mode) (src : Slice outcome.Entry) : StepAnswer := do
  let (r,h1,m1) ← directSearch h ⟨ctx,rr⟩ p mode src more
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue g =>
    let a ← g.into_result
    ok (.Ok a,h1,m1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      AResult (core.convert.FromSame query.table.Halt) residual
    ok (err,h1,m1)

def projectAnswer : StepAnswer := do
  let src ← lift (Array.to_slice (Std.Array.empty outcome.Entry))
  let (r,h1,m1) ← directSearch h ⟨ctx,rr⟩ p .Pass src more
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue g =>
    let (r1,h2,m2) ← directMember ctx h1 rr p m1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue member =>
      let joined ← directMerge g member
      let a ← joined.into_result
      ok (.Ok a,h2,m2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        AResult (core.convert.FromSame query.table.Halt) residual
      ok (err,h2,m2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      AResult (core.convert.FromSame query.table.Halt) residual
    ok (err,h1,m1)

def junctionAnswer (es : alloc.vec.Vec Usize) (b : Bool) : StepAnswer := do
  let (r,h1,_) ← try_and_or (Lemma_irPlanPremisesTableBuffer outcome.Place)
    QueryTable.directIds (Lemma_irPlanTypingSlot outcome.Place)
    (Lemma_irPlanTypingSlot query.table.Rep) Lemma_irEvalCellsOperandBuffer
    h ⟨ctx,rr⟩ p.frame (alloc.vec.Vec.deref es) b ()
  ok (r,h1,more)

def plainAnswer (mode : Mode) : StepAnswer := do
  let src ← lift (Array.to_slice (Std.Array.empty outcome.Entry))
  searchAnswer ctx h rr p more mode src

def nodeAnswer (n : ir.program.Node) : StepAnswer :=
  match n with
  | .Map l _ | .Filter l _ | .Sort l _ _ | .Find l _ | .Any l _ | .All l _
  | .Sum l _ _ | .Product l _ => directBody ctx h ⟨ctx,rr⟩ p l more
  | .First l | .Last l => directEnd ctx h ⟨ctx,rr⟩ p l more
  | .Unique l | .Index l => directKeyed h ⟨ctx,rr⟩ p l more
  | .Lookup _ _ => directLookup ctx h ⟨ctx,rr⟩ p more
  | .Project _ _ _ _ => projectAnswer ctx h rr p more
  | .And es => junctionAnswer ctx h rr p more es false
  | .Or es => junctionAnswer ctx h rr p more es true
  | .Given _ _ => searchAnswer ctx h rr p more .Pass (alloc.vec.Vec.deref rr.followed.met)
  | .Choose _ _ _ => plainAnswer ctx h rr p more .Cond
  | _ => plainAnswer ctx h rr p more .Pass

/-- The direct caller discards only the final unit state. -/
def stepView : StepAnswer := do
  let element ← is_element ctx h p
  if element then
    let g ← directNew
    let a ← g.into_result
    ok (.Ok a,h,more)
  else
    let n ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Node)
      ctx.program.exprs.nodes p.expr
    let (r,_) ← try_fold_operands (Lemma_irPlanPremisesTableBuffer outcome.Place) ctx h p n ()
    let fold ← plan.types.copied r
    let violation ← ok (match n with | .Violate _ _ _ => true | _ => false)
    match fold with
    | none => nodeAnswer ctx h rr p more n
    | some operands =>
      let (res,h1) ← directFold ctx h rr p ⟨operands,violation⟩
      ok (res,h1,more)

end Lemma.Link.QueryLists
