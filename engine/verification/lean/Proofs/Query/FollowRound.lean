module
public import Proofs.Query.FollowCache

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval Lemma.Machine Follow PlanRoom PathsSpec Lemma.Link.Lists
open QueryDepthW QueryDepthW.Rank QueryDepthW.Family QueryDepthW.TS
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
    {w : Late.World} {A : Annotations} {es : List Entry} {W K P : Nat}
    {am : alloc.vec.Vec Usize} {rvu lu : Usize} {rv : ReqVal} {np : paths.NamedPaths}
    {p : outcome.Place} {Φ : Frame} {fb : Option Expr} {D : Definition} {member : MemberDecl}

/-- The same host pays for the path cache, its isolated visits and both
entry tables. The entries met on a path are independent of later reads. -/
structure PathStorage (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (w : Late.World) (A : Annotations) (W P : Nat) where
  width : m.bits = Usize.numBits
  strict : StrictHost host m live
  physical : ∀ s xs, live s xs → StepBuffers host m s xs
  retained : ∀ s xs t π n writes, live s xs → StepAction host m s xs t π n writes none →
    Passed m (xs ++ writes) → live t (xs ++ writes)
  cells : (W + 4) * 96 < 2 ^ (m.bits - 1)
  items : max 65536 (W + 1) * 16 < 2 ^ (m.bits - 1)
  index : w.ctx.requestIndex ≤ W
  program : planWork w.ctx.prog w.ctx.ann ≤ W
  layout : ∀ π o, MetPlace w.ctx π → StepFree w.ctx π o → Late.GoodP w A π →
    Late.Rooted w A π → StepLayout m.bits [⟨π,o,[]⟩] W
  entries : ∃ dense word, SlotsAt outcome.Entry host m live dense ∧ FreshHost Usize host m live word ∧
    FreshHost outcome.Entry host m live dense ∧ 16 * word.val < 2 ^ (m.bits - 1) ∧
    P * dense.val < 2 ^ (m.bits - 1) ∧ 4 * P * word.val < 2 ^ (m.bits - 1)

set_option maxHeartbeats 1000000 in
/-- Each successful round matches the direct call, including an index stop.
A storage refusal returns at the failed operation with the paid prefix. -/
theorem checked_follow_round (b : PathStorage host m live w A W P)
    (env : Follow.Env w A ctx h) (met : MetMemo w A ctx.program.exprs.nodes.val h memo es)
    (inv : NInv ctx w.ctx h (Memo.ofEntries es) np)
    (agree : Encode.CtxAgree ctx w.ctx.prog w.ctx.ann)
    (input : Sup w A ctx h p lu rvu Φ fb D member rv)
    (fit : ReqStepRoom rv) (collect : ctx.request.amounts rvu = ok am)
    (cost : MetCost w A K) (space : h.cells.val.length + 2 * w.ctx.requestPaths + 1 + K ≤ W)
    (weighted : ∀ q v, Memo.ofEntries es q = some v → v.listLen * (w.ctx.prog.maxKey + 1) ≤ W)
    (maxEntries : MetMax w A P)
    (known : given.KnownPaths) (active : ScanActive m live prior state) :
    paths.NamedPaths.follow_round (stacks.VisitBuffer.Blanket host) (paths.PathBuffer.Blanket host)
      (plan.typing.Slot.Blanket given.KnownPath host) (plan.typing.Slot.Blanket paths.Found host)
      (steps.ApplicationBuffer.Blanket host) (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket outcome.Place host) (context.DimensionBuffer.Blanket host)
      np ctx h memo known (p,(lu,rvu),alloc.vec.Vec.deref am) state ⦃ r =>
        (paths.NamedPaths.follow_round Lemma_irEvalStacksVisitBuffer Lemma_irEvalPathsPathBuffer
          (Lemma_irPlanTypingSlot given.KnownPath) (Lemma_irPlanTypingSlot paths.Found)
          Lemma_irEvalStepsApplicationBuffer Lemma_irEvalCellsFrameBuffer
          (Lemma_irPlanPremisesTableBuffer outcome.Place) Lemma_irEvalContextDimensionBuffer
          np ctx h memo known (p,(lu,rvu),alloc.vec.Vec.deref am) () =
          ok (r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,()) ∧ ScanActive m live prior r.2.2.2.2.2) ∨
        ∃ reason, r.1 = .Err reason ∧ ScanDenied m prior r.2.2.2.2.2 reason ⦄ := by
  unfold paths.NamedPaths.follow_round
  dsimp only
  obtain ⟨check,read,fact⟩ := spec_imp_exists (room_spec (alloc.vec.Vec.len h.cells))
  simp only [read,bind_ok]
  cases check with
  | Err reason => simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry,WorldId.from_err,bind_ok,spec_ok]; exact .inl ⟨trivial,active⟩
  | Ok u =>
  have room : HeapStepRoom h := by simpa [HeapStepRoom] using fact
  obtain ⟨size,test,bound⟩ := spec_imp_exists (step_room_spec (alloc.vec.Vec.len memo.entries))
  simp only [core.result.Result.Insts.CoreOpsTry.branch,test,bind_ok]
  cases size with
  | Err reason => simp only [uncurry,WorldId.from_err,bind_ok,spec_ok]; exact .inl ⟨trivial,active⟩
  | Ok u =>
  obtain ⟨empty,cache,initial,create,plain,shaped,shape,res,dst,out,look,routes,
    ext,wf,small,inv1,info⟩ := follow_route_spec env input fit collect met inv room
  obtain ⟨walk,src,raw,get,atIndex,inspect,route⟩ :=
    direct_follow_calls (self := np) (place := p) plain shape look
  have le : h.cells.val.length ≤ W := by omega
  obtain ⟨ps,inv0⟩ := inv.1
  rcases checked_path_amounts b.strict env met inv0 create input.val fit collect room
      (by have := b.cells; omega) plain active with
    ⟨next,call,names,current⟩ | ⟨why,next,partialCache,partialPaths,call,stop⟩
  case inr =>
    simp only [create,call,bind_ok,uncurry,WorldId.from_err,spec_ok]
    exact .inr ⟨_,rfl,stop⟩
  obtain ⟨src1,raw1,get1,at1,check⟩ := checked_path_shape b.strict env met input names fit shape current
  rw [get] at get1
  cases ok_injective get1
  rw [vec_index_ok at1] at atIndex
  cases ok_injective atIndex
  simp only [create,call,walk,get,vec_index_ok at1,inspect,route,bind_ok,uncurry]
  rcases check with ⟨t,check,ready⟩ | ⟨reason,t,check,stop⟩
  case inr =>
    simp only [check,bind_ok,uncurry,WorldId.from_err,spec_ok]
    exact .inr ⟨_,rfl,stop⟩
  rcases checked_path_route b.strict b.width routes le (by omega) b.cells b.items ready with
    ⟨last,paid,endState⟩ | ⟨reason,last,held,part,paid,_,_,stop⟩
  case inr =>
    simp only [check,paid,bind_ok,uncurry,WorldId.from_err,spec_ok]
    exact .inr ⟨_,rfl,stop⟩
  simp only [check,paid,bind_ok,uncurry]
  cases res with
  | Ok found => simp only [spec_ok]; exact .inl ⟨trivial,endState⟩
  | Err target =>
  obtain ⟨growth,π,o,hp,missing,path,free,good,rooted⟩ := info
  obtain ⟨_,_,_,occ⟩ := good_placeTyW good
  have has := occ_hasExpr occ.1
  have met1 := met.mono ext
  obtain ⟨guard,allowed,guarded⟩ := spec_imp_exists
    (rule_room_spec env.wf.1.1 wf met1.rep met1.nodup hp (parts_room env.rep has))
  simp only [allowed,bind_ok]
  cases guard with
  | Err reason => simp only [WorldId.from_err,bind_ok,spec_ok]; exact .inl ⟨trivial,endState⟩
  | Ok u =>
  have env1 := env.mono ext wf small
  have side := met_side env.fam env.rep met1 small path good guarded has
  have core := env1.core met1
  have stepEnv : StepEnv ctx out w.ctx memo es :=
    ⟨core.1,core.2.1,core.2.2.1,core.2.2.2.1,core.2.2.2.2.1,core.2.2.2.2.2.1,
      core.2.2.2.2.2.2,guarded.1,small⟩
  obtain ⟨result,held,heap2,plainVisit,ext2,wf2,_,_,_,post⟩ :=
    named_step stepRefines stepCursor_proof (k := 0#usize) (keep := true) stepEnv inv1 hp
      (fun q eq => (path.no_lit.1 q eq).elim) has side (.inl rfl) (fun _ _ h => h)
      (free.2.2 (Memo.ofEntries es)) free.2.1
  obtain ⟨xs,ax,here,pass⟩ := endState
  have localBound : out.cells.val.length + suppliedCost w.ctx π + w.ctx.requestPaths ≤ W := by
    have := cost π o path free good rooted
    have := inv1.2.2
    omega
  rcases checked_path_visit b.width env1 met1 inv1 agree hp path free good guarded has
      weighted localBound b.index b.program (b.layout π o path free good rooted)
      (b.physical _ _ here) b.strict here pass (fun _ _ _ => b.retained _ _ _ _ _ _ here) plainVisit with
    ⟨s,visit,active1⟩ | ⟨reason,s,part,held1,visit,_,_,stop⟩
  case inr =>
    simp only [visit,bind_ok,uncurry,WorldId.from_err,spec_ok]
    exact .inr ⟨_,rfl,ScanDenied.extend ax stop⟩
  have active2 := ScanActive.extend ax active1
  simp only [visit,bind_ok,uncurry,Lemma_irEvalStacksVisitBuffer.visit,plainVisit]
  cases result with
  | Err reason =>
    simp only [bind_ok,WorldId.from_err,spec_ok]
    exact .inl ⟨trivial,active2⟩
  | Ok step =>
  cases step with
  | Need q k =>
    obtain ⟨_,_,_,forced,_⟩ := post
    cases forced _ (fun _ _ h => h) _ _ (free.2.2 (Memo.ofEntries es))
  | Done reads value =>
    obtain ⟨rs,v,rep,_,rule,_⟩ := post
    obtain ⟨_,rfl⟩ := Step.det (Memo.Agree.refl' _) rule (free.2.2 (Memo.ofEntries es))
    have operand := heapExtends_place ext2 hp
    have stored := met1.mono ext2
    have len : es.length ≤ stepRoom := by
      have := met.rep.1.length_eq
      replace bound : memo.entries.val.length ≤ stepRoom := by simpa using bound
      omega
    obtain ⟨more,push,met2⟩ := spec_imp_exists (push_met stored len operand rep missing
      ⟨path,free⟩ ⟨good,rooted⟩)
    have lt : memo.entries.val.length < P := by
      have := met2.length_le maxEntries
      rw [List.length_append,List.length_singleton] at this
      rw [met.rep.1.length_eq]
      exact this
    obtain ⟨idx,absent,facts⟩ := spec_imp_exists
      (index_of_entries_spec env.wf.1.1 wf2 stored.rep operand)
    rw [facts.1.mpr (fun e he => Lemma.Ir.ofEntries_none met.nodup missing e he)] at absent
    obtain ⟨dense,word,entries,slots,_,_,cellRoom,indexRoom⟩ := b.entries
    obtain ⟨t,⟨publish,finalState⟩ | ⟨reason,rest,publish,stop⟩⟩ :=
      entries.publishes (prior := prior) slots b.width cellRoom indexRoom s memo _ more active2 lt absent push
    all_goals dsimp only [stacks.VisitBuffer.Blanket] at publish
    · simp only [bind_ok,uncurry,publish,Lemma_irEvalStacksVisitBuffer.publish,push,spec_ok]
      exact .inl ⟨trivial,finalState⟩
    · simp only [bind_ok,uncurry,publish,WorldId.from_err,spec_ok]
      exact .inr ⟨_,rfl,stop⟩

end Lemma.Ir.Execution
