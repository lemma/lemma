module
public import Proofs.Query.FollowAlone
public import Proofs.Query.SizeSearchTree
public import Proofs.Query.RustSearchAt
public import Proofs.Query.RustSearchRun
public import Proofs.Query.FollowVisit

/-! Two calls of the query answer by the meaning of the data: the step of a search and the visit of
a path. In the checked run they use other algorithms than in the direct run. This file states what
holds at each such call, and gives the storage of the direct run with these two calls guarded: a
call at which the statement does not hold fails. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Simulation

open Lemma.eval Lemma.Link.QuerySearch Lemma.Link.Follow
open Lemma.Link.WorldEnsure (from_halt table_room_spec)
open Lemma.Machine Lemma.Link.Lists QueryDepthW QueryDepthW.Rank QueryDepthW.Family QueryDepthW.TS
open plan.occurrences.Direct.Insts

/-- What holds at a step of a search: the search stands for a place, and the heap and the memo are
at a node of its tree. -/
def Resumable (look : query.astep.Look) (h : heap.Heap) (memo : outcome.Memo)
    (target : outcome.Place) (cursor : Usize) : Prop :=
  ∃ w A initial ps R π mode fixed F fs, ∃ P : SearchAt w A look initial ps R target π mode fixed F,
    NodeAt P.loop fs h memo ∧ Came P.loop look target h memo cursor

/-- What holds at a visit of a path: the rule of the place reads nothing and has room. -/
def Visitable (np : paths.NamedPaths) (ctx : context.Ctx) (h : heap.Heap) (memo : outcome.Memo)
    (p : stacks.Pending) (keep : Bool) : Prop :=
  keep = true ∧ p.cursor = 0#usize ∧ ∃ w A es π o, Follow.Env w A ctx h ∧
    MetMemo w A ctx.program.exprs.nodes.val h memo es ∧
    NInv ctx w.ctx h (Memo.ofEntries es) np ∧ PlaceRep ctx.program.exprs.nodes.val h p.place π ∧
    MetPlace w.ctx π ∧ StepFree w.ctx π o ∧ Late.GoodP w A π ∧ RuleRoomOk es π h ∧
    (w.ctx.prog.HasExpr π.expr ∨ ∃ u v, π.expr = .sizeOf u v)

open Classical in
noncomputable def resume (s : plan.occurrences.Direct) (look : query.astep.Look) (h : heap.Heap)
    (memo : outcome.Memo) (place : outcome.Place) (cursor : Usize) :
    Result (core.result.Result outcome.Stepped query.table.Halt × plan.occurrences.Direct ×
      heap.Heap) :=
  if Resumable look h memo place cursor then
    Lemma_irEvalQueryAstepSearchStep.resume s look h memo place cursor
  else .fail .panic

open Classical in
noncomputable def visit (s : plan.occurrences.Direct) (ctx : context.Ctx) (h : heap.Heap)
    (memo : outcome.Memo) (np : paths.NamedPaths) (p : stacks.Pending) (keep : Bool) :
    Result (core.result.Result outcome.Stepped storage.Stop × plan.occurrences.Direct ×
      heap.Heap × paths.NamedPaths) :=
  if Visitable np ctx h memo p keep then Lemma_irEvalStacksVisitBuffer.visit s ctx h memo np p keep
  else .fail .panic

@[reducible] noncomputable def searchStep : query.astep.SearchStep plan.occurrences.Direct :=
  ⟨resume⟩

@[reducible] noncomputable def visitBuffer : stacks.VisitBuffer plan.occurrences.Direct :=
  ⟨visit,Lemma_irEvalStacksVisitBuffer.begin_memo,Lemma_irEvalStacksVisitBuffer.publish⟩

/-- The facts of a search loop, with the statement at each of its steps. -/
structure LoopHyp (L : LoopEnv) (p : ir.program.Program) (a : ir.annotations.Annotations)
    (t : context.Tables) (r : request.Request) (place : outcome.Place)
    (mode : query.astep.Mode) (reps : query.astep.ReadReps) : Prop where
  base : QuerySearch.LoopHyp L p a t r place mode reps
  guard : ∀ fs h memo k, NodeAt L fs h memo → Came L ⟨⟨p,a,t,r⟩,reps⟩ place h memo k →
    Resumable ⟨⟨p,a,t,r⟩,reps⟩ h memo place k

section Loop
variable {L : LoopEnv} {p : ir.program.Program} {a : ir.annotations.Annotations}
  {t : context.Tables} {r : request.Request} {place : outcome.Place} {mode : query.astep.Mode}
  {reps : query.astep.ReadReps}

theorem LoopHyp.toLoopFacts (H : LoopHyp L p a t r place mode reps) :
    LoopFacts L p a t r mode reps := H.base.toLoopFacts

theorem LoopHyp.node (H : LoopHyp L p a t r place mode reps) :
    NodeOk L ⟨⟨p,a,t,r⟩,reps⟩ place := H.base.node

theorem LoopHyp.cursor (H : LoopHyp L p a t r place mode reps) :
    ∀ {fs heap memo k}, NodeAt L fs heap memo → Came L ⟨⟨p,a,t,r⟩,reps⟩ place heap memo k →
      query.astep.concrete_step ⟨⟨p,a,t,r⟩,reps⟩ heap memo place k =
        query.astep.concrete_step ⟨⟨p,a,t,r⟩,reps⟩ heap memo place 0#usize := H.base.cursor

theorem body_guarded {more : alloc.vec.Vec outcome.Place} {h : heap.Heap} {memo : outcome.Memo}
    {choices : query.astep.Choices} {g : query.astep.Gathered}
    {missing : alloc.vec.Vec outcome.Place} {seen : table.KeyTable} {searching : Bool}
    {cursor : Usize}
    (holds : searching = true → Resumable ⟨⟨p,a,t,r⟩,reps⟩ h memo place cursor) :
    query.astep.try_search_loop.body Lemma_irEvalQueryAstepSearchBuffer searchStep p a t r reps
      place mode more p a t r reps h () memo choices g missing seen searching cursor =
    query.astep.try_search_loop.body Lemma_irEvalQueryAstepSearchBuffer
      Lemma_irEvalQueryAstepSearchStep p a t r reps place mode more p a t r reps h () memo choices
      g missing seen searching cursor := by
  unfold query.astep.try_search_loop.body
  cases searching with
  | false => rfl
  | true => simp only [resume,holds rfl,ite_true]

/-- A round of the guarded loop that returns is the round of the direct loop. -/
theorem body_runs {more : alloc.vec.Vec outcome.Place} {h : heap.Heap} {memo : outcome.Memo}
    {choices : query.astep.Choices} {g : query.astep.Gathered}
    {missing : alloc.vec.Vec outcome.Place} {seen : table.KeyTable} {searching : Bool}
    {cursor : Usize} {x}
    (run : query.astep.try_search_loop.body Lemma_irEvalQueryAstepSearchBuffer searchStep p a t r
      reps place mode more p a t r reps h () memo choices g missing seen searching cursor = ok x) :
    query.astep.try_search_loop.body Lemma_irEvalQueryAstepSearchBuffer
      Lemma_irEvalQueryAstepSearchStep p a t r reps place mode more p a t r reps h () memo choices
      g missing seen searching cursor = ok x := by
  by_cases holds : searching = true → Resumable ⟨⟨p,a,t,r⟩,reps⟩ h memo place cursor
  · rwa [← body_guarded holds]
  obtain ⟨on,never⟩ := Classical.not_imp.mp holds
  subst on
  unfold query.astep.try_search_loop.body at run ⊢
  simp only [ite_true,resume,never,ite_false,bind_fail] at run ⊢
  obtain ⟨r1,c1,run⟩ := (HeapSpec.bind_eq_ok ..).mp run
  rw [c1,bind_ok]
  cases r1 with
  | Err => simpa only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] using run
  | Ok =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run ⊢
  obtain ⟨r2,c2,run⟩ := (HeapSpec.bind_eq_ok ..).mp run
  rw [c2,bind_ok]
  cases r2 with
  | Err => simpa only [bind_ok] using run
  | Ok =>
  simp only [bind_ok] at run ⊢
  obtain ⟨r3,c3,run⟩ := (HeapSpec.bind_eq_ok ..).mp run
  rw [c3,bind_ok]
  cases r3 with
  | Err => simpa only [bind_ok] using run
  | Ok => simp at run

theorem body_post {more : alloc.vec.Vec outcome.Place} {h : heap.Heap} {memo : outcome.Memo}
    {choices : query.astep.Choices} {g : query.astep.Gathered}
    {missing : alloc.vec.Vec outcome.Place} {seen : table.KeyTable} {searching : Bool}
    {cursor : Usize} {Q}
    (post : Post (query.astep.try_search_loop.body Lemma_irEvalQueryAstepSearchBuffer
      Lemma_irEvalQueryAstepSearchStep p a t r reps place mode more p a t r reps h () memo choices
      g missing seen searching cursor) Q) :
    Post (query.astep.try_search_loop.body Lemma_irEvalQueryAstepSearchBuffer searchStep p a
      t r reps place mode more p a t r reps h () memo choices g missing seen searching cursor) Q :=
  post_iff.mpr fun _ run => post.out (body_runs run)

/-- The statement of a step holds where the loop is at a node of its tree. -/
theorem LoopHyp.holds (H : LoopHyp L p a t r place mode reps) {h : heap.Heap}
    {memo : outcome.Memo} {choices : query.astep.Choices} {g : query.astep.Gathered}
    {missing : alloc.vec.Vec outcome.Place} {seen : table.KeyTable} {searching : Bool}
    {cursor : Usize}
    (at_ : LoopInv L ⟨⟨p,a,t,r⟩,reps⟩ place (h,(),memo,choices,g,missing,seen,searching,cursor))
    (on : searching = true) : Resumable ⟨⟨p,a,t,r⟩,reps⟩ h memo place cursor := by
  obtain ⟨kept,open_,_⟩ := at_
  obtain ⟨_,_,current,_,came⟩ := open_ on
  have facts := live_facts H.base.wit current
  exact H.guard _ _ _ _ ⟨current.2.2.2.1,kept,facts.2.2.1,facts.2.2.2.1⟩ came

end Loop

theorem search_hyp {w : Late.World} {A : Annotations} {look : query.astep.Look} {h : heap.Heap}
    {ps : List Place} {R : Place → ARec} {place : outcome.Place} {π : Place}
    {mode : query.astep.Mode} {fixedR : List outcome.Entry} {F : List Entry}
    (P : SearchAt w A look h ps R place π mode fixedR F) :
    LoopHyp P.loop look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request place
      mode look.reps :=
  ⟨P.hyp,fun _ _ _ _ node came => ⟨_,_,_,_,_,_,_,_,_,_,P,node,came⟩⟩

section Follow
variable {w : Late.World} {A : Annotations} {ctx : context.Ctx} {heap : heap.Heap}
  {place : outcome.Place} {lu rvu : Usize} {Φ : Ir.Frame} {fb : Option Expr} {D : Definition}
  {m : MemberDecl} {rv : ReqVal}

/-- The round visits its path where the statement of a visit holds. -/
theorem round_guarded (E : Follow.Env w A ctx heap)
    (V : Sup w A ctx heap place lu rvu Φ fb D m rv) (hsr : ReqStepRoom rv)
    {am : alloc.vec.Vec Usize} (collected : ctx.request.amounts rvu = ok am)
    {self : eval.paths.NamedPaths} {memo : eval.outcome.Memo} {es : List Entry}
    (hM : MetMemo w A ctx.program.exprs.nodes.val heap memo es)
    (hN : NInv ctx w.ctx heap (Memo.ofEntries es) self) (known : eval.given.KnownPaths) :
    eval.paths.NamedPaths.follow_round visitBuffer Lemma_irEvalPathsPathBuffer
      (Lemma_irPlanTypingSlot eval.given.KnownPath) (Lemma_irPlanTypingSlot eval.paths.Found)
      Lemma_irEvalStepsApplicationBuffer Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanPremisesTableBuffer eval.outcome.Place) Lemma_irEvalContextDimensionBuffer
      self ctx heap memo known (place,(lu,rvu),alloc.vec.Vec.deref am) () =
    eval.paths.NamedPaths.follow_round Lemma_irEvalStacksVisitBuffer Lemma_irEvalPathsPathBuffer
      (Lemma_irPlanTypingSlot eval.given.KnownPath) (Lemma_irPlanTypingSlot eval.paths.Found)
      Lemma_irEvalStepsApplicationBuffer Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanPremisesTableBuffer eval.outcome.Place) Lemma_irEvalContextDimensionBuffer
      self ctx heap memo known (place,(lu,rvu),alloc.vec.Vec.deref am) () := by
  unfold eval.paths.NamedPaths.follow_round
  dsimp only
  obtain ⟨check,read,fact⟩ := spec_imp_exists (room_spec (alloc.vec.Vec.len heap.cells))
  simp only [read,bind_ok]
  cases check with
  | Err => simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry,WorldId.from_err,bind_ok]
  | Ok =>
  have room : HeapStepRoom heap := by simpa [HeapStepRoom] using fact
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  obtain ⟨size,test,_⟩ := spec_imp_exists (step_room_spec (alloc.vec.Vec.len memo.entries))
  simp only [test,bind_ok]
  cases size with
  | Err => simp only [uncurry,WorldId.from_err,bind_ok]
  | Ok =>
  obtain ⟨empty,cache,initial,create,plain,shaped,shape,res,dst,out,look,_,
    ext,wf,small,inv1,info⟩ := follow_route_spec E V hsr collected hM hN room
  obtain ⟨walk,src,raw,get,atIndex,inspect,route⟩ :=
    direct_follow_calls (self := self) (place := place) plain shape look
  simp only [create,walk,get,atIndex,inspect,route,bind_ok,uncurry]
  cases res with
  | Ok => rfl
  | Err target =>
  obtain ⟨_,π,o,hp,_,path,free,good,_⟩ := info
  obtain ⟨_,_,_,occ⟩ := good_placeTyW good
  have has := occ_hasExpr occ.1
  have met := hM.mono ext
  obtain ⟨guard,allowed,guarded⟩ := spec_imp_exists
    (rule_room_spec E.wf.1.1 wf met.rep met.nodup hp (parts_room E.rep has))
  simp only [allowed,bind_ok]
  cases guard with
  | Err => simp only [WorldId.from_err,bind_ok]
  | Ok =>
  have holds : Visitable dst ctx out memo ⟨target,0#usize⟩ true :=
    ⟨rfl,rfl,w,A,es,π,o,E.mono ext wf small,met,inv1,hp,path,free,good,guarded,has⟩
  simp only [visit,holds,ite_true]

end Follow

end Lemma.Simulation
