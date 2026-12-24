module
public import Proofs.ExecutionMap
public import Proofs.ExecutionStated
public import Proofs.Steps.ListsStepEnd

/-! Selection forces one thunk. A pending memo miss retains no temporary
places. A completed selection records the list followed by the place of
the thunk, if any. An empty list raises a single final cause. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {ctx : context.Ctx}
    {c : Ctx} {es : List Entry} {memo : outcome.Memo} {place p : outcome.Place}
    {a t : Usize} {Φ : Frame} {le : Expr} {step : outcome.Stepped} {first : Bool}

private theorem no_storage {bound : Nat} : StrictWrites bound 2 [] :=
  .store (n := 0) (size := 0) (Nat.zero_le _) (by decide) .empty

private theorem StrictHost.one_place (b : StrictHost host m live) {bound : Nat} :
    StrictWrites bound 2 (freshEvents 1 b.place.val) :=
  .store (n := 1) (size := 16) (by omega) le_rfl (.start b.placeSize)

theorem StrictHost.selected (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (ordinary : steps_lists.end_force directMap.planpremisesTableBufferSelfPlaceInst
      h memo p t () = ok (.Ok step,())) (bound : Nat) :
    ∃ writes, StrictWrites bound 2 writes ∧ ∃ next,
      (steps_lists.end_force (plan.premises.TableBuffer.Blanket outcome.Place host) h memo p t state =
        ok (.Ok step,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, steps_lists.end_force (plan.premises.TableBuffer.Blanket outcome.Place host)
        h memo p t state = ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  unfold steps_lists.end_force at ordinary ⊢
  obtain ⟨pick,run,rest⟩ := (bind_eq_ok ..).mp ordinary
  simp only [run,bind_ok]
  cases pick with
  | Ok v =>
    obtain ⟨rs,reads,next,⟨call,pass⟩ | ⟨reason,call,stop⟩⟩ := b.one_read width here paid p
    · simp only [reads,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at rest
      cases ok_injective rest
      exact ⟨_,b.one_place,next,.inl ⟨by simp [call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch],pass⟩⟩
    · exact ⟨_,b.one_place,next,.inr ⟨reason,by simp [call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],stop⟩⟩
  | Err q =>
    dsimp only at rest
    obtain ⟨hit,get,rest⟩ := (bind_eq_ok ..).mp rest
    simp only [get,bind_ok]
    cases hit with
    | none =>
      cases ok_injective rest
      exact ⟨[],no_storage,state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩
    | some o =>
      simp only [plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,uncurry,
        bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at rest
      obtain ⟨r,push,rest⟩ := (bind_eq_ok ..).mp rest
      obtain ⟨s,more,rest⟩ := (bind_eq_ok ..).mp rest
      cases ok_injective rest
      obtain ⟨next,⟨call,pass⟩ | ⟨reason,call,bytes,denied⟩⟩ :=
        CopyTrace.checked_fresh b.places width ⟨here,paid⟩ 2#usize
      all_goals change plan.premises.TableBuffer.Blanket.fresh outcome.Place host state 2#usize = _ at call
      · exact ⟨_,.fresh b.placeSize,next,.inl ⟨by simp [call,push,more,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch],pass⟩⟩
      · refine ⟨_,.fresh b.placeSize,next,.inr ⟨reason,?_,?_⟩⟩
        · simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.convert.FromSame.from,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        · rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩


theorem StrictHost.endpoint (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h)
    (stored : MemoReads ctx.program.exprs.nodes.val h memo es)
    (frame : FrameRep ctx.program.exprs.nodes.val h place.frame.val Φ)
    (src : ExprRep ctx.program.exprs.nodes.val a.val le)
    (room : HeapStepRoom h) (small : CellsSmall h)
    (ordinary : steps_lists.step_end ctx h memo place a first = ok (step,out)) :
    ∃ writes, StrictWrites h.cells.val.length 2 writes ∧ ∃ next,
      (steps_lists.try_step_end (steps_lists.EndBuffer.Blanket host) ctx h memo place a first state =
        ok (.Ok step,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, steps_lists.try_step_end (steps_lists.EndBuffer.Blanket host)
        ctx h memo place a first state = ok (.Err reason,partialHeap,next) ∧
        HeapExtends h partialHeap ∧ WfHeap ctx.program.exprs.nodes.val partialHeap ∧
        GrowthStop m (prior ++ writes) reason := by
  unfold steps_lists.step_end steps_lists.try_step_end at ordinary
  unfold steps_lists.try_step_end
  have valid := wf.2.2.1
  have reserve := room.slack
  rcases list_operand_spec h memo es place.frame a Φ le stored valid wf.1.1 frame src
      (.of_stepRoom room small) with ⟨_,_,_,_,bad⟩ | read
  · simp [bad] at ordinary
  obtain ⟨⟨lr,h1⟩,pick,eq,matchRead⟩ := spec_imp_exists read
  change h1 = h at eq
  subst h1
  simp only [pick,bind_ok,uncurry] at ordinary ⊢
  cases lr with
  | Need p =>
    simp only [uncurry,bind_ok] at ordinary
    cases ok_injective ordinary
    exact ⟨[],no_storage,state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩
  | Pass p o =>
    obtain ⟨rs,reads,next,⟨run,pass⟩ | ⟨reason,run,stop⟩⟩ := b.one_read width here paid p
    · simp only [reads,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at ordinary
      cases ok_injective ordinary
      exact ⟨_,b.one_place,next,.inl ⟨by simp [run,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch],pass⟩⟩
    · exact ⟨_,b.one_place,next,.inr ⟨reason,h,by simp [run,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
        heapExtends_refl _,valid,stop⟩⟩
  | Elements p value n =>
    by_cases empty : n = 0#usize
    · obtain ⟨rs,reads,s1,⟨readRun,alive,pass⟩ | ⟨reason,readRun,stop⟩⟩ := b.one_read width here paid p
      case inr =>
        exact ⟨_,b.one_place,s1,.inr ⟨reason,h,by simp [empty,readRun,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,core.convert.FromSame.from,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
          heapExtends_refl _,valid,stop⟩⟩
      simp only [empty,ite_true,reads,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        plan.occurrences.Direct.Insts.Lemma_irEvalSteps_listsEndBuffer.empty_list] at ordinary
      obtain ⟨ret,body,done⟩ := (bind_eq_ok ..).mp ordinary
      obtain ⟨mid,emptyCall,rest⟩ := (bind_eq_ok ..).mp body
      obtain ⟨⟨o,h2⟩,raised,result⟩ := (bind_eq_ok ..).mp emptyCall
      cases ok_injective result
      simp only [uncurry,bind_ok] at rest
      cases ok_injective rest
      cases ok_injective done
      obtain ⟨_,charge,next,ret⟩ := b.raise_single width alive pass env wf frame
        (by omega) .empty raised
      refine ⟨_,b.one_place.append charge,next,?_⟩
      rw [← List.append_assoc]
      rcases ret with ⟨call,passed⟩ | ⟨reason,partialHeap,call,ext,wf',stop⟩
      · exact .inl ⟨by simp [empty,readRun,uncurry,steps_lists.EndBuffer.Blanket.empty_list,call,
          core.result.Result.Insts.CoreOpsTry.branch],passed⟩
      · exact .inr ⟨reason,partialHeap,by simp [empty,readRun,uncurry,
          steps_lists.EndBuffer.Blanket.empty_list,call,core.result.Result.Insts.CoreOpsTry.branch,
          core.convert.FromSame.from,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
          ext,wf',stop⟩
    cases hit : Memo.ofEntries es ⟨Φ,le⟩ with
    | none => rw [hit] at matchRead; exact matchRead.elim
    | some res =>
    cases res with
    | violation => rw [hit] at matchRead; exact matchRead.elim
    | val x =>
    rw [hit] at matchRead
    obtain ⟨_,rep,ts,list,len,short⟩ := matchRead
    obtain ⟨i,index,below⟩ : ∃ i : Usize,
        (if first then ok 0#usize else n - 1#usize) = ok i ∧ i.val < ts.length := by
      cases first
      · obtain ⟨i,sub,hi⟩ := usize_sub_ok (x := n) (y := 1#usize) (by scalar_tac)
        exact ⟨i,sub,by scalar_tac⟩
      · exact ⟨0#usize,rfl,by scalar_tac⟩
    have slack : h.cells.val.length + 2 < Usize.max := by omega
    obtain ⟨⟨id,dst⟩,elem,grew,_⟩ :=
      spec_imp_exists (element_spec h value i x ts valid slack rep list below)
    obtain ⟨_,row,s1,⟨picked,active,pass⟩ | ⟨reason,partialHeap,picked,ext,wf',stop⟩⟩ :=
      b.collect.element (bound := h.cells.val.length + 2) (length := 0)
        width here paid valid slack (by omega) rep list below elem
    all_goals have bill : StrictWrites h.cells.val.length 2 _ := .store (Nat.zero_le _) (by decide) row
    case inr =>
      exact ⟨_,bill,s1,.inr ⟨reason,partialHeap,by simp [empty,index,picked,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],ext,wf',stop⟩⟩
    simp only [empty,ite_false,index,direct_element elem,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch] at ordinary
    obtain ⟨r,body,done⟩ := (bind_eq_ok ..).mp ordinary
    obtain ⟨⟨res,⟨⟩⟩,finish,body⟩ := (bind_eq_ok ..).mp body
    cases ok_injective body
    cases res with
    | Err => simp [uncurry] at done
    | Ok val =>
      cases ok_injective done
      obtain ⟨_,charge,next,ret⟩ := b.selected width active pass finish h.cells.val.length
      refine ⟨_,bill.append charge,next,?_⟩
      rw [← List.append_assoc]
      rcases ret with ⟨call,passed⟩ | ⟨reason,call,stop⟩
      · exact .inl ⟨by simp [empty,index,picked,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch],
          passed⟩
      · exact .inr ⟨reason,out,by simp [empty,index,picked,call,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch],grew.1,grew.2.1,stop⟩

end Lemma.Ir.Execution
