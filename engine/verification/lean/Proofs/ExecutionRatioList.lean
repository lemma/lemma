module
public import Proofs.ExecutionInputList
public import Proofs.ExecutionRatioItem
public import Proofs.ExecutionStrictResult

/-! A supplied list of ratio values or intervals completes its strict merge
before using the successful list construction path. A violation needs
neither ready thunks nor a list payload. -/

@[expose] public section
open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution
open Lemma.eval PlanRoom Lists Lemma.Machine

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {ctx : context.Ctx} {c : Ctx}
    {known : given.KnownPaths} {memo : outcome.Memo} {e : ir.syntax.Elem}
    {bound : Nat} {f i d l : Usize} {items : alloc.vec.Vec Usize}

theorem StrictHost.list_result (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {vs : alloc.vec.Vec outcome.Outcome} (reads : alloc.vec.Vec outcome.Place)
    (valid : WfHeap ctx.program.exprs.nodes.val h)
    (size : vs.val.length = items.val.length)
    (each : ∀ o ∈ vs.val, ∃ v, OutcomeRep ctx.program.exprs.nodes.val h o v)
    (len : items.val.length ≤ stepRoom)
    (room : h.cells.val.length + items.val.length + 2 ≤ Usize.max)
    (le : h.cells.val.length + items.val.length ≤ bound) :
    let call := paths.try_list_result host h vs.deref state
    ∃ merge rows, StrictWrites h.cells.val.length vs.val.length merge ∧
      RowCost bound rows ∧ ∃ next,
      (∃ o out, call = ok (.Ok o,out,next) ∧
        gvrListFin (γ := heap.Heap × Usize) h reads vs =
          ok (.done (.Done reads o,out)) ∧
        live next (prior ++ (merge ++ rows)) ∧ Passed m (prior ++ (merge ++ rows))) ∨
      ∃ reason part, call = ok (.Err reason,part,next) ∧
        HeapExtends h part ∧ WfHeap ctx.program.exprs.nodes.val part ∧
        GrowthStop m (prior ++ (merge ++ rows)) reason := by
  dsimp only
  obtain ⟨xs,related⟩ := Typing.forall₂_exists
    (R := OutcomeRep ctx.program.exprs.nodes.val h) vs.val each
  have repr : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val h) vs.deref.val xs := by
    rwa [deref_val]
  obtain ⟨merged,after,original,_,post⟩ := s1_spec_exists_pair
    (s1_strict valid (by omega) vs.deref repr)
  obtain ⟨_,cost,s4,done⟩ := b.result width here paid valid (by omega) repr original
  rw [deref_val] at cost
  rcases done with ⟨call4,live4,pass4⟩ | ⟨reason,call4,stop⟩
  case inr =>
    refine ⟨_,[],cost,.empty,s4,.inr ⟨reason,h,?_,heapExtends_refl _,valid,by simpa using stop⟩⟩
    simp [paths.try_list_result,core.result.Result.Insts.CoreOpsTry.branch,call4,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  cases merged with
  | Violation o =>
    refine ⟨_,[],cost,.empty,s4,.inl ⟨o,after,?_,?_,by simpa using live4,by simpa using pass4⟩⟩
    · simp [paths.try_list_result,core.result.Result.Insts.CoreOpsTry.branch,call4,uncurry]
    · simp [gvrListFin,original,uncurry]
  | Values ids' =>
    obtain rfl := s1_strict_values_heap original
    obtain ⟨vals,mapped,rep⟩ := post
    have length : ids'.val.length = items.val.length := by
      have count := rep.length_eq
      simp only [ids,List.length_map] at count
      rw [count,s1_mapM_value_length mapped,← related.length_eq,size]
    obtain ⟨thunks,last,id,final,direct,trace,g,length',make⟩ :=
      finish_values reads valid original rep length len room
    rw [← length] at length' g
    obtain ⟨_,cost5,s5,endRun⟩ := b.ready_items (bound := bound) width live4 pass4
      valid (by omega) (by omega) trace g length' make
    refine ⟨_,_,cost,cost5,s5,?_⟩
    rw [← List.append_assoc]
    rcases endRun with ⟨mid,call5,call6,alive,pass⟩ | ⟨reason,part,fail,ext,wf,stop⟩
    · refine .inl ⟨.Val id,final,?_,direct,alive,pass⟩
      simp [paths.try_list_result,core.result.Result.Insts.CoreOpsTry.branch,call4,call5,call6,uncurry]
    · refine .inr ⟨reason,part,?_,ext,wf,stop⟩
      rcases fail with call5 | ⟨t,call5,call6⟩ <;>
        simp_all [paths.try_list_result,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]

theorem StrictHost.ratio_list (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (data : IndependentList RatioItem ctx h c memo f i d l e items bound)
    (known : given.KnownPaths) (cursor : Usize)
    (len : items.val.length ≤ stepRoom)
    (room : h.cells.val.length + 2 * (itemCells e * items.val.length) +
      items.val.length + 64 ≤ Usize.max)
    (le : h.cells.val.length + 2 * (itemCells e * items.val.length) +
      items.val.length + 2 ≤ bound) :
    let call := paths.try_ratio_list host ctx h (gvrSup f i d l e) items.deref cursor state
    ∃ writes, InputListCost bound writes ∧ ∃ next,
      (∃ o out, call = ok (.Ok o,out,next) ∧
        given.reads_top_loop0 ctx.program ctx.annotations ctx.tables ctx.request.values
          ctx.request.entries ctx.request.first h memo known f i d l e items cursor =
          ok (.Done (alloc.vec.Vec.new _) o,out) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason part, call = ok (.Err reason,part,next) ∧
        HeapExtends h part ∧ WfHeap ctx.program.exprs.nodes.val part ∧
        GrowthStop m (prior ++ writes) reason := by
  dsimp only
  obtain ⟨_,env⟩ := data.model
  have cap : items.deref.len.val ≤ bound := by simp [deref_val]; omega
  obtain ⟨s1,⟨call1,live1,pass1⟩ | ⟨reason,call1,bytes,denied⟩⟩ :=
    CopyTrace.checked_fresh b.results width ⟨here,paid⟩ items.deref.len
  all_goals
    change plan.premises.TableBuffer.Blanket.fresh outcome.Outcome host state items.deref.len = _ at call1
    have c1 : InputListCost bound _ := .item (.ratio
      (.results (show 0 ≤ bound by omega) cap (.fresh b.valueSize)))
    simp only [paths.try_ratio_list,call1,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch]
  case inr =>
    refine ⟨_,c1,s1,.inr ⟨reason,h,?_,heapExtends_refl _,env.2.1.2.2.1,?_⟩⟩
    · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩
  obtain ⟨_,cost,s3,⟨dst,vs,⟨mid,s2,resumed,call3⟩,growth,⟨start,suffix,scan,all⟩,live3,pass3⟩ |
      ⟨reason,part,failed,ext,wf,stop⟩⟩ :=
    StrictHost.item_passes (b.ratio_item width) live1 pass1 data known cursor (by omega) (by omega)
  all_goals have c3 := c1.append cost
  case inr =>
    refine ⟨_,c3,s3,.inr ⟨reason,part,?_,ext,wf,by rwa [← List.append_assoc]⟩⟩
    rcases failed with ⟨nz,call2⟩ | ⟨mid,s2,⟨rfl,rfl,rfl⟩ | ⟨nz,call2⟩,call3⟩ <;>
      simp_all [uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  rw [List.append_assoc] at live3 pass3
  have few := growth.2.2.1
  have size := all.summary.2.1
  simp at size
  obtain ⟨_,_,each⟩ := all.summary
  obtain ⟨os,second,records⟩ := all.collect (alloc.vec.Vec.new _) rfl
  have same : os = vs := by
    apply alloc.vec.Vec.ext
    simpa [alloc.vec.Vec.new] using records
  subst os
  obtain ⟨_,_,merge,rows,s4,finish⟩ := b.list_result (bound := bound) width live3 pass3
    (alloc.vec.Vec.new _) growth.2.1 size each len (by omega) (by omega)
  have last : InputListCost bound _ := .append
    (.item (.ratio (.results (by omega) (by omega) merge))) (.ids rows)
  refine ⟨_,c3.append last,s4,?_⟩
  rw [← List.append_assoc]
  rcases finish with ⟨o,final,call4,direct,current,pass⟩ | ⟨reason,part,fail,ext,wf,stop⟩
  · refine .inl ⟨o,final,?_,scan.scan second direct,current,pass⟩
    rcases resumed with ⟨rfl,rfl,rfl⟩ | ⟨nz,call2⟩
    · simp [call3,call4,uncurry]
    · simp [nz,call2,call3,call4,uncurry]
  · refine .inr ⟨reason,part,?_,heapExtends_trans growth.1 ext,wf,stop⟩
    rcases resumed with ⟨rfl,rfl,rfl⟩ | ⟨nz,call2⟩
    · simp [call3,fail,uncurry]
    · simp [nz,call2,call3,fail,uncurry]

end Lemma.Ir.Execution
