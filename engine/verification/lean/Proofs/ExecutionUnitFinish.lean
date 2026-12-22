module
public import Proofs.ExecutionUnitStrict
public import Proofs.ExecutionUnitColumns
public import Proofs.ExecutionUnitInclude

/-! Size reads share the machine's memo with instance reads. A suspended
unit retains the frames already interned, even when the caller discards
its temporary vectors. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom F1

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {ctx : context.Ctx} {h out : heap.Heap} {c : Ctx}
    {memo : outcome.Memo} {es : List Entry} {terms : units.UnitTerms} {Φ : Frame}
    {fl : List (Key × Nat × Nat × Int)} {os : alloc.vec.Vec outcome.Outcome} {os' : List Outcome}
    {reads : alloc.vec.Vec outcome.Place} {result : outcome.Stepped}
    {nl : List (Nat × Nat)} {paths : Nat}

def unitAfterInputs (ctx : context.Ctx) (h : heap.Heap) (memo : outcome.Memo)
    (terms : units.UnitTerms) (reads : alloc.vec.Vec outcome.Place) (os : alloc.vec.Vec outcome.Outcome) :
    Result (outcome.Stepped × heap.Heap) := do
  let (sizes,h1) ← units.size_places ctx h terms.names os.deref
  let g ← eval.reads.gather memo sizes.deref
  match g with
  | .Got x =>
    let rs ← steps.step_unit_loop0 reads sizes 0#usize
    let all ← steps.step_unit_loop1 x os 0#usize
    unitStrict ctx h1 terms rs all
  | .Need q => ok (.Need q 0#usize,h1)

theorem StrictHost.finish_unit (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : StepEnvCore ctx h c memo es)
    (stored : Lists.MemoReads ctx.program.exprs.nodes.val h memo es)
    (place : FrameRep ctx.program.exprs.nodes.val h terms.frame.val Φ)
    (info : UnitTermsRep c terms fl)
    (data : SizeInputs ctx h terms.names os.deref nl os')
    (aligned : os'.length = terms.names.val.length)
    (room : h.cells.val.length + terms.names.val.length + 4 ≤ Usize.max)
    (length : reads.val.length ≤ paths + terms.names.val.length)
    (fit : paths + 2 * terms.names.val.length < Usize.max)
    (ordinary : unitAfterInputs ctx h memo terms reads os = ok (result,out)) :
    let call := units.try_finish_unit host ctx h memo terms reads os state
    ∃ writes, UnitCost m.bits h.cells.val.length terms.names.val.length paths writes ∧ ∃ next,
      (call = ok (.Ok result,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, call = ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap ctx.program.exprs.nodes.val partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  dsimp only
  have valid := env.2.1.2.2.1
  obtain ⟨⟨sizes,h1⟩,direct,grew,sRep⟩ := s1_spec_exists
    (size_places_spec valid data.tables terms.names os.deref nl os' data.namesRep data.values
      data.found data.room)
  simp only at grew sRep
  obtain ⟨ws,cost,s,⟨frames,active,grants⟩ | ⟨why,dst,frames,ext,wf,stop⟩⟩ :=
    b.size_places width here paid valid data direct
  case inr =>
    refine ⟨_,.frames ⟨_,b.placeSize,cost⟩,s,.inr ⟨why,dst,?_,ext,wf,stop⟩⟩
    simp [units.try_finish_unit,frames,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  have first : UnitCost m.bits h.cells.val.length terms.names.val.length paths ws :=
    .frames ⟨_,b.placeSize,cost⟩
  have env1 := ga_stepEnv_ext env grew.1 grew.2.1
  have stored1 : Lists.MemoReads ctx.program.exprs.nodes.val h1 memo es :=
    ⟨env1.2.2.2.2.2.1,stored.2⟩
  have names := data.namesRep.length_eq
  have sl : sizes.val.length ≤ terms.names.val.length := by
    rw [sRep.length_eq,sizePlaces_eq]
    have := List.length_filterMap_le (fun p : (Nat × Nat) × Outcome => sizePlaceOf p.1 p.2)
      (nl.zip os')
    rw [List.length_zip] at this
    omega
  obtain ⟨g,gather,post,ys,bill,t,call⟩ :=
    b.toJunctionHost.unit_operands width active grants env1 stored1 sRep h.cells.val.length
  have second : UnitCost m.bits h.cells.val.length terms.names.val.length paths ys :=
    .reads ⟨_,by omega,bill⟩
  simp only [units.try_finish_unit,frames,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rcases call with ⟨checked,liveT,passT⟩ | ⟨why,checked,stop⟩
  case inr =>
    refine ⟨_,.append first second,t,.inr ⟨why,h1,?_,grew.1,grew.2.1,by rwa [← List.append_assoc]⟩⟩
    simp [checked,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only [unitAfterInputs,direct,uncurry,bind_ok,gather] at ordinary
  simp only [checked,uncurry,bind_ok]
  cases g with
  | Need q =>
    cases ok_injective ordinary
    exact ⟨_,.append first second,t,.inl ⟨rfl,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩⟩
  | Got x =>
    obtain ⟨xs,xRep,gets⟩ := post
    have xl : x.val.length = sizes.val.length :=
      xRep.length_eq.trans ((Gets.length_eq gets).trans sRep.length_eq.symm)
    have vals := data.values
    rw [deref_val] at vals
    have ol := vals.length_eq
    obtain ⟨rs,appendPlaces,rsVal⟩ := s1_spec_exists
      (Apply.unit_loop1_spec reads sizes 0#usize (by simp) (by omega))
    obtain ⟨all,appendOutcomes,allVal⟩ := s1_spec_exists
      (Apply.unit_loop2_spec x os 0#usize (by simp) (by omega))
    simp only [appendPlaces,appendOutcomes,bind_ok] at ordinary
    have rsLen : rs.val.length ≤ paths + 2 * terms.names.val.length := by
      rw [rsVal,List.length_append,List.length_drop]; omega
    have allLen : all.val.length ≤ paths + 2 * terms.names.val.length := by
      rw [allVal,List.length_append,List.length_drop]; omega
    obtain ⟨ps,charges,u,places⟩ := SlotsAt.append_operands b.reads b.placeSize width liveT passT
      (sizes := sizes.deref) (i := 0#usize) (row := reads) (by rwa [deref_val]) rsLen h.cells.val.length
    have third : UnitCost m.bits h.cells.val.length terms.names.val.length paths ps :=
      .reads ⟨_,le_rfl,charges⟩
    simp only [units.append_operands]
    rcases places with ⟨pushed,liveU,passU⟩ | ⟨why,pushed,stop⟩
    case inr =>
      refine ⟨_,.append (.append first second) third,u,.inr ⟨why,h1,?_,grew.1,grew.2.1,
        by rwa [← List.append_assoc,← List.append_assoc]⟩⟩
      simp [pushed,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    simp only [pushed,uncurry,bind_ok]
    obtain ⟨vs,charged,v,outcomes⟩ := SlotsAt.append_operands b.outcomes b.valueSize width liveU passU
      (sizes := x.deref) (i := 0#usize) (row := os) (by rwa [deref_val]) allLen h.cells.val.length
    have fourth : UnitCost m.bits h.cells.val.length terms.names.val.length paths vs :=
      .reads ⟨_,le_rfl,charged⟩
    rcases outcomes with ⟨added,liveV,passV⟩ | ⟨why,added,stop⟩
    case inr =>
      refine ⟨_,.append (.append (.append first second) third) fourth,v,.inr ⟨why,h1,?_,grew.1,grew.2.1,
        by simpa only [List.append_assoc] using stop⟩⟩
      simp [added,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    have rep : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val h1) all.val (os' ++ xs) := by
      have eq : all.val = os.val ++ x.val := by simpa using allVal
      rw [eq]
      exact List.rel_append (vals.imp fun _ _ val => heapExtends_outcome grew.1 val) xRep
    have size := grew.2.2.1
    rw [List.length_zip] at size
    have few := xRep.length_eq
    obtain ⟨back,price,last,done⟩ := b.unit_strict (bound := h.cells.val.length) width liveV passV
      env1 (heapExtends_frame grew.1 place) (by omega) info rep
      (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) ordinary (by omega) paths
    refine ⟨_,.append (.append (.append (.append first second) third) fourth) price,last,?_⟩
    simp only [added,uncurry,bind_ok]
    simp only [unitStrictCall,core.result.Result.Insts.CoreOpsTry.branch] at done
    rcases done with ⟨okRun,finalLive,finalPass⟩ | ⟨why,dst,failRun,ext,wf,stop⟩
    · exact .inl ⟨okRun,by simpa only [List.append_assoc] using finalLive,
        by simpa only [List.append_assoc] using finalPass⟩
    · exact .inr ⟨why,dst,failRun,heapExtends_trans grew.1 ext,wf,
        by simpa only [List.append_assoc] using stop⟩

end Lemma.Ir.Execution
