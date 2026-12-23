module
public import Proofs.Query.DirectOperators
public import Proofs.Query.SizeKeyFirst
public import Proofs.Query.DecisionSet

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryTable

open Lemma.eval.query.astep Lemma.eval

theorem direct_distinct (ps : Slice outcome.Place) :
    try_distinct directIds (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot outcome.Place)
      ps () = Std.bind (Lemma.Link.QueryLists.directDistinct ps) (fun v => ok (.Ok v, ())) := by
  have work := Lemma.Size.direct_distinct_size ps
  unfold Lemma.Link.QueryLists.directDistinct
  unfold directIds
  generalize try_distinct _ _ ps () = x at *
  cases x with
  | ret a =>
    obtain ⟨v,hv,_⟩ := post_ok.mp work
    rcases a with ⟨r,⟨⟩⟩
    change r = _ at hv
    subst r
    simp only [uncurry,bind_ok,plan.types.copied]
  | div => simp only [Std.bind_div]
  | vis e k =>
    cases e with
    | fail err =>
      have hk : k = PEmpty.elim := funext (fun z => nomatch z)
      subst hk
      rw [← Result.fail_eq_vis]
      simp only [bind_fail]

theorem direct_and_or (heap : eval.heap.Heap) (look : Look) (frame : Usize)
    (esV : alloc.vec.Vec Usize) (b : Bool) (more : alloc.vec.Vec outcome.Place) :
    (do
      let (r1, heap1, _) ← try_and_or
        (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer outcome.Place)
        directIds (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot outcome.Place)
        (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.query.table.Rep)
        plan.occurrences.Direct.Insts.Lemma_irEvalCellsOperandBuffer
        heap look frame (alloc.vec.Vec.deref esV) b ()
      ok (r1, heap1, more) : Result (core.result.Result AResult eval.query.table.Halt × eval.heap.Heap × alloc.vec.Vec outcome.Place)) =
    (do
      let i := alloc.vec.Vec.len esV
      let r ← eval.query.table.step_room i
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s := alloc.vec.Vec.deref esV
        let v ← eval.reads.places_of frame s
        let s1 := alloc.vec.Vec.deref v
        let ps ← Lemma.Link.QueryLists.directDistinct s1
        let g ← Lemma.Link.QueryLists.directNew
        let s2 := alloc.vec.Vec.deref ps
        let (r1, heap1, g1) ←
          Lemma.Link.QueryLists.directJunction heap look none s2 b g
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let a ← eval.query.astep.Gathered.into_result g1
          ok (core.result.Result.Ok a, heap1, more)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              eval.query.astep.AResult (core.convert.FromSame
              eval.query.table.Halt) residual
          ok (r2, heap1, more)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            eval.query.astep.AResult (core.convert.FromSame
            eval.query.table.Halt) residual
        ok (r1, heap, more)) := by
  have length : Slice.len (alloc.vec.Vec.deref esV) = alloc.vec.Vec.len esV := by
    apply UScalar.eq_of_val_eq
    simp
  unfold try_and_or
  simp only [length,Std.bind_assoc]
  congr 1
  funext r
  cases r with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok u =>
    simp only [plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,
      lists.allocated,direct_distinct,direct_gather,core.result.Result.Insts.CoreOpsTry.branch,
      reads.places_of,Lemma.Link.QueryLists.directJunction,Std.bind_assoc,uncurry,bind_ok]
    congr 1
    funext v
    congr 1
    funext ps
    congr 1
    funext g
    congr 1
    funext out
    congr 1
    funext cf
    cases cf <;> simp only [Std.bind_assoc,bind_ok,uncurry]

end Lemma.Link.QueryTable
