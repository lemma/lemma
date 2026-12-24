module
public import Proofs.Apply.SizeRule
public import Proofs.ExecutionStated
public import Proofs.ExecutionOrder
public import Proofs.ExecutionMap

/-! The scale is the outcome of an expression in the size frame. A
nonpositive scale makes a final source, keeping the exact magnitude.
The last read allocation sees the history after that insertion. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lists F1

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {ctx : context.Ctx}
    {c : Ctx} {f measure unit : Usize} {Φ : Frame} {input answer : outcome.Outcome}
    {o : Outcome} {es : List Entry} {memo : outcome.Memo} {place : outcome.Place}
    {step : outcome.Stepped}

private theorem no_storage {bound : Nat} : StrictWrites bound 1 [] :=
  .store (n := 0) (size := 0) (Nat.zero_le _) (by decide) .empty

theorem StrictHost.scale (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h)
    (frame : FrameRep ctx.program.exprs.nodes.val h f.val Φ)
    (room : h.cells.val.length + 4 ≤ Usize.max)
    (rep : OutcomeRep ctx.program.exprs.nodes.val h input o)
    (ordinary : units.size_out directSize ctx h f measure unit input () =
      ok (.Ok (some answer),out,())) :
    ∃ writes, StrictWrites h.cells.val.length 1 writes ∧ ∃ next,
      (units.size_out (units.SizeBuffer.Blanket host) ctx h f measure unit input state =
        ok (.Ok (some answer),out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, units.size_out (units.SizeBuffer.Blanket host)
        ctx h f measure unit input state = ok (.Err reason,partialHeap,next) ∧
        HeapExtends h partialHeap ∧ WfHeap ctx.program.exprs.nodes.val partialHeap ∧
        GrowthStop m (prior ++ writes) reason := by
  unfold units.size_out at ordinary ⊢
  cases rep with
  | violation =>
    cases ok_injective ordinary
    exact ⟨[],no_storage,state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩
  | @val v x hv =>
    obtain ⟨value,events,read,meaning⟩ := magnitude_call hv
    have bill : StrictWrites h.cells.val.length 1 events := .comparison read.writes
    obtain ⟨start,⟨loaded,alive,pass⟩ | ⟨reason,loaded,stop⟩⟩ := b.compute width here paid read
    case inr =>
      exact ⟨_,.comparison read.writes,start,.inr ⟨reason,h,by simp [loaded,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
        heapExtends_refl _,wf.2.2.1,stop⟩⟩
    simp only [read.direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at ordinary
    simp only [loaded,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    cases num : numOf x with
    | none =>
      rw [num] at meaning
      subst value
      simp at ordinary
    | some q =>
    rw [num] at meaning
    obtain ⟨r,rfl,good,_⟩ := meaning
    obtain ⟨zero,isZero,_⟩ := rationals_is_zero_ok good.wf
    obtain ⟨neg,isNeg,_⟩ := rationals_is_negative_ok good.wf
    by_cases rejected : zero = true ∨ neg = true
    case neg =>
      obtain ⟨pos,nonzero⟩ := not_or.mp rejected
      simp only [isZero,isNeg,pos,nonzero,bind_ok] at ordinary ⊢
      cases ok_injective ordinary
      exact ⟨_,bill,start,.inl ⟨rfl,alive,pass⟩⟩
    have bad := or_iff_not_imp_left.mp rejected
    by_cases is0 : zero = true
    case' pos => simp only [isZero,is0,ite_true,bind_ok] at ordinary ⊢
    case' neg => simp only [isZero,is0,isNeg,bad is0,ite_true,bind_ok] at ordinary ⊢
    all_goals
      simp only [plan.occurrences.Direct.Insts.Lemma_irEvalUnitsSizeBuffer.raise_scale] at ordinary
      obtain ⟨mid,call,rest⟩ := (bind_eq_ok ..).mp ordinary
      obtain ⟨⟨o,h1⟩,raise,body⟩ := (bind_eq_ok ..).mp call
      cases ok_injective body
      simp only [uncurry,bind_ok] at rest
      cases ok_injective rest
      obtain ⟨_,charge,next,ret⟩ := b.raise_single width alive pass env wf frame
        room (.scale good) raise
      refine ⟨_,bill.append charge,next,?_⟩
      rw [← List.append_assoc]
      rcases ret with ⟨call,active,passed⟩ | ⟨reason,partialHeap,call,ext,wf',stop⟩
      · exact .inl ⟨by simp [units.SizeBuffer.Blanket.raise_scale,call,uncurry],active,passed⟩
      · exact .inr ⟨reason,partialHeap,by simp [units.SizeBuffer.Blanket.raise_scale,call,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from],ext,wf',stop⟩

theorem StrictHost.size_step (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h)
    (frame : FrameRep ctx.program.exprs.nodes.val h place.frame.val Φ)
    (stored : MemoReads ctx.program.exprs.nodes.val h memo es)
    (room : h.cells.val.length + 4 ≤ Usize.max) (small : CellsSmall h)
    {ml ul : Nat} (hm : NatRep measure ml) (hu : NatRep unit ul)
    (ordinary : steps.step_size_of ctx h memo place measure unit = ok (step,out)) :
    ∃ writes, StrictWrites h.cells.val.length 1 writes ∧ ∃ next,
      (steps.try_step_size_of (units.SizeBuffer.Blanket host) ctx h memo place measure unit state =
        ok (.Ok step,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, steps.try_step_size_of (units.SizeBuffer.Blanket host)
        ctx h memo place measure unit state = ok (.Err reason,partialHeap,next) ∧
        HeapExtends h partialHeap ∧ WfHeap ctx.program.exprs.nodes.val partialHeap ∧
        GrowthStop m (prior ++ writes) reason := by
  have valid := wf.2.2.1
  obtain ⟨bare,check,_⟩ := spec_imp_exists (Apply.is_size_frame_spec frame)
  obtain ⟨j,instanceId,inst⟩ := s1_frame_inst h frame
  obtain ⟨d,definition,_⟩ := s1_inst_def h inst
  obtain ⟨row,lookup,found,_⟩ := spec_imp_exists
    (Apply.size_row_char env.1 wf.2.2.2.2 d measure unit)
  unfold steps.step_size_of steps.try_step_size_of at ordinary
  unfold steps.try_step_size_of
  cases bare with
  | false => simp [check,massert] at ordinary
  | true =>
  simp only [check,massert,ite_true,instanceId,definition,lookup,bind_ok] at ordinary ⊢
  cases row with
  | none => simp at ordinary
  | some expr =>
  obtain ⟨_,e,_,_,element⟩ := found expr rfl
  let p := {place with expr := expr}
  have input : PlaceRep ctx.program.exprs.nodes.val h p ⟨Φ,e⟩ := ⟨frame,element⟩
  obtain ⟨hit,get,meaning⟩ := spec_imp_exists (s1_get_spec valid wf.1.1 stored input)
  dsimp only [p] at get
  simp only [get,bind_ok] at ordinary ⊢
  cases hit with
  | none =>
    simp only [uncurry,bind_ok] at ordinary
    cases ok_injective ordinary
    exact ⟨[],no_storage,state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩
  | some actual =>
  cases value : Memo.ofEntries es ⟨Φ,e⟩ with
  | none => rw [value] at meaning; exact meaning.elim
  | some abstractValue =>
  rw [value] at meaning
  have rep : OutcomeRep ctx.program.exprs.nodes.val h actual abstractValue := meaning
  obtain ⟨⟨r,dst,⟨⟩⟩,result,answer,success,grow,_⟩ := spec_imp_exists
    (size_out_spec env.1 wf.2.2.2.2 wf.1 valid small room frame hm hu rep)
  change r = .Ok answer at success
  subst r
  simp only [result,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at ordinary
  cases answer with
  | none => simp at ordinary
  | some o =>
  obtain ⟨_,charge,afterScale,⟨done,alive,pass⟩ | ⟨reason,partialHeap,failed,ext,good,stop⟩⟩ :=
    b.scale width here paid env wf frame room rep result
  case inr =>
    exact ⟨_,charge,afterScale,.inr ⟨reason,partialHeap,by simp [failed,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,core.convert.FromSame.from,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],ext,good,stop⟩⟩
  obtain ⟨rs,reads,next,call⟩ := b.one_read width alive pass p
  dsimp only [p] at reads call
  simp only [reads,uncurry,bind_ok] at ordinary
  cases ok_injective ordinary
  refine ⟨_,charge.append (.fresh b.placeSize),next,?_⟩
  rw [← List.append_assoc]
  rcases call with ⟨run,paid2⟩ | ⟨reason,run,stop⟩
  · exact .inl ⟨by simp [done,run,uncurry,core.result.Result.Insts.CoreOpsTry.branch],paid2⟩
  · exact .inr ⟨reason,out,by simp [done,run,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.convert.FromSame.from,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
      grow.1,grow.2.1,stop⟩

end Lemma.Ir.Execution
