module
public import Proofs.Query.DirectOperators
public import Proofs.Query.SizeListBatch

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

open Lemma.Link.QueryTable Lemma.Link.QueryLists eval.query.astep
open Lemma.plan.occurrences.Direct.Insts

variable {C : Caps} {cells : List eval.heap.Cell}

open Aeneas.Std.Result in
/-- Project the checked operations onto the ordinary evaluator. Allocation
    effects disappear only when all growth requests are granted. -/
theorem body_dispatch (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (look : Look) (place : eval.outcome.Place) (l : Usize)
    (more : alloc.vec.Vec eval.outcome.Place) :
    Lemma.Link.QueryLists.directBody ctx heap look place l more = (do
      let r ← lists.rep_of look { place with expr := l }
      let status ← core.result.Result.Insts.CoreOpsTry.branch r
      match status with
      | core.ops.control_flow.ControlFlow.Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          AResult (core.convert.FromSame eval.query.table.Halt) residual
        ok (err,heap,more)
      | core.ops.control_flow.ControlFlow.Continue val =>
        let g ← Lemma.Link.QueryLists.directNew
        let b ← val.is_top
        if b then
          let res ← g.into_result
          ok (.Ok res,heap,more)
        else
          let n ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Node)
            ctx.program.exprs.nodes place.expr
          let map ← lists.is_map n
          if map then
            let s ← lift (Array.to_slice (Std.Array.empty eval.outcome.Entry))
            let (r1,heap1,more1) ← Lemma.Link.QueryLists.directSearch heap look place .Pass s more
            let moved ← core.result.Result.Insts.CoreOpsTry.branch r1
            match moved with
            | core.ops.control_flow.ControlFlow.Continue result =>
              let res ← result.into_result
              ok (.Ok res,heap1,more1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                AResult (core.convert.FromSame eval.query.table.Halt) residual
              ok (err,heap1,more1)
          else
            let failed ← eval.query.decide.may_violation val
            let g1 ← if failed then do
                let violation ← directFinal
                let merged ← directJoinRep g violation
                directRead merged { place with expr := l }
              else ok g
            let vs ← val.lists
            let (r1,heap1,g2,more1) ← directBatch heap
              {ctx,look,place,rho := {place with expr := l}} vs g1 more
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let res ← g2.into_result
              ok (.Ok res,heap1,more1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                AResult (core.convert.FromSame eval.query.table.Halt) residual
              ok (r2,heap1,more1)) := by
  unfold Lemma.Link.QueryLists.directBody lists.try_body_operator
  simp only [direct_gather,direct_read,direct_join,direct_violation,blankViolation,
    direct_search,batch_direct,Std.bind_assoc,uncurry,bind_ok,lists.allocated,
    core.result.Result.Insts.CoreOpsTry.branch,Bool.false_eq_true,↓reduceIte]
  repeat' first | (congr 1; funext x) | (split <;>
    simp_all only [Std.bind_assoc,uncurry,bind_ok])



theorem eval_query_astep_lists_body_operator {c : eval.context.Ctx} {l : eval.query.astep.Look}
    {p : eval.outcome.Place} {x : Usize} {h : eval.heap.Heap}
    {more : alloc.vec.Vec eval.outcome.Place} {N : Nat} (h1 : C.lists ≤ 1)
    (hl : RepsIn C h.cells.val l.reps)
    (hm : ∀ a b, c.program.exprs.nodes.val[p.expr.val]? = some (.Map a b) → PlainSearch l p .Pass h more N)
    (hs : ∀ r, eval.query.astep.lists.rep_of l { p with expr := x } = .ok (.Ok r) →
      eval.query.table.Rep.is_top r = .ok false → ∀ vs, eval.query.table.Rep.lists r = .ok vs →
      ∀ v ∈ vs.val, EverySearch ⟨c, l, p, { p with expr := x }⟩ h v more N) :
    Post (Lemma.Link.QueryLists.directBody c h l p x more)
      (RuleSize h more (overLen C.len N + 1) (C.len + N)) := by
  rw [body_dispatch]
  refine post_bind (post_and (post_eq _) (eval_query_astep_lists_rep_of hl { p with expr := x })) ?_
  rintro r ⟨e1, e2, e3⟩
  refine post_branch (fun a ha => ?_) (fun e ha => ?_) <;> subst ha
  swap
  · refine post_residual (post_ok.mpr ?_)
    exact ⟨(Grew.refl _).mono (Nat.zero_le _), StopOf.mono e3 False.elim, Nat.le_add_right _ _⟩
  refine post_bind (P := fun g => g.reads.val = []) ?_ fun g hg => ?_
  · rw [Lemma.Link.QueryTable.new_gathered]
    lists_walk
    rfl
  refine post_bind_eq fun b hb => ?_
  cases b with
  | true =>
    simp only [↓reduceIte]
    lists_walk
    exact ⟨(Grew.refl _).mono (Nat.zero_le _), trivial, Nat.le_add_right _ _⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine post_bind (Aeneas_Std_alloc_vec_Vec_index _ _) fun n hn => ?_
    cases n <;> simp only [lists.is_map,bind_ok,Bool.false_eq_true,↓reduceIte]
    all_goals first
      | exact body_rest h1 hl e2 (hs _ e1 hb) g hg
      | exact SearchSize.rule (hm _ _ hn) (by unfold overLen; omega) (Nat.le_add_left _ _)

theorem eval_query_astep_lists_end {c : eval.context.Ctx} {l : eval.query.astep.Look}
    {p : eval.outcome.Place} {x : Usize} {h : eval.heap.Heap}
    {more : alloc.vec.Vec eval.outcome.Place} {N : Nat} (h1 : C.lists ≤ 1)
    (hl : RepsIn C h.cells.val l.reps) (hm : PlainSearch l p .Pass h more N) :
    Post (Lemma.Link.QueryLists.directEnd c h l p x more)
      (RuleSize h more (4 * N + 4) N) := by
  unfold PlainSearch SearchSize at hm
  unfold RuleSize
  unfold Lemma.Link.QueryLists.directEnd eval.query.astep.lists.try_end
  simp only [Lemma.Link.QueryLists.direct_search,Std.bind_assoc]
  refine post_bind (eval_query_astep_lists_rep_of hl { p with expr := x }) ?_
  rintro r ⟨e2, e3⟩
  refine post_branch (fun a ha => ?_) (fun e ha => ?_) <;> subst ha
  swap
  · simp only [Std.bind_assoc]
    refine post_residual ?_
    simp only [bind_ok,uncurry,post_ok]
    exact ⟨(Grew.refl _).mono (Nat.zero_le _), StopOf.mono e3 False.elim, Nat.le_add_right _ _⟩
  simp only [Std.bind_assoc]
  refine post_bind (post_true _) fun n _ => post_bind (post_true _) fun b _ => ?_
  refine post_bind (eval_query_table_Rep_lists (n := C.len) (i := C.insts) (l := C.lists) a e2) fun vs hv => ?_
  lists_walk
  all_goals try rfl
  all_goals size_done

theorem eval_query_astep_lists_reps_in_order {l : eval.query.astep.Look}
    (hl : RepsIn C cells l.reps) (ps : Slice eval.outcome.Place) :
    Post (eval.query.astep.lists.reps_in_order Lemma.Link.QueryTable.directIds
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.query.table.Rep) l ps ())
        fun r => OnStop r.1 False := by
  unfold eval.query.astep.lists.reps_in_order eval.query.astep.lists.reps_in_order_loop
  refine post_loop (fun _ => True) trivial ?_
  rintro ⟨⟨⟩, rs, b, k⟩ -
  simp only [eval.query.astep.lists.reps_in_order_loop.body,
    plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,bind_ok]
  lists_walk
  size_done

end Lemma.Size
