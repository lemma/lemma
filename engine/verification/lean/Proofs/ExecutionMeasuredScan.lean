module
public import Proofs.ExecutionMeasuredCollect

/-! The search starts at the unfinished item. A suspension records its
index, and only the complete suffix starts collection at zero. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lemma.Machine

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {start dst out : heap.Heap} {u : given.MeasuredInput} {c : Ctx} {es : List Entry}
    {Φ : Frame} {l bound : Nat} {e : ir.syntax.Elem} {E : Elem}
    {items : alloc.vec.Vec Usize} {xs : List ReqVal} {bs : List Nat}
    {collected : alloc.vec.Vec outcome.Place} {values : alloc.vec.Vec outcome.Outcome}
    {result : outcome.Stepped}

private theorem finished_list {γ : Type} {next : ControlFlow γ (outcome.Stepped × heap.Heap)}
    (finish : gvrListFin dst collected values = ok next) :
    ∃ r, next = .done r := by
  unfold gvrListFin at finish
  obtain ⟨⟨merge,h⟩,_,tail⟩ := (bind_eq_ok ..).mp finish
  cases merge with
  | Violation o => exact ⟨_,(Result.ok_injective tail).symm⟩
  | Values vs =>
    simp only [uncurry] at tail
    obtain ⟨⟨_,_⟩,_,more⟩ := (bind_eq_ok ..).mp tail
    obtain ⟨⟨_,_⟩,_,final⟩ := (bind_eq_ok ..).mp more
    exact ⟨_,(Result.ok_injective final).symm⟩

theorem StrictHost.measured_scan (b : StrictHost host m live)
    {state : M} {prior : List Event} {h : heap.Heap} {i : Usize}
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (data : MeasuredBatch u start c es Φ l E e items xs bs bound)
    (scan : FirstSt u.ctx start xs i.val h)
    (run : given.reads_top_loop0 u.ctx.program u.ctx.annotations u.ctx.tables
      u.ctx.request.values u.ctx.request.entries u.ctx.request.first h u.memo u.known
      u.member.frame u.member.instance u.member.definition u.member.label e items i = ok (result,out)) :
    MeasuredResult m live bound prior u.ctx.program.exprs.nodes.val h
      (paths.try_measured_list host u h items.deref i state) result out := by
  obtain ⟨ext,valid,small,budget⟩ := scan
  unfold given.reads_top_loop0 at run
  rw [ga_loop_eq] at run
  unfold paths.try_measured_list paths.try_measured_list_loop
  rw [ga_loop_eq]
  dsimp only at run ⊢
  rw [given.reads_top_loop0.body] at run
  rw [paths.try_measured_list_loop.body]
  have len : items.deref.len = items.len := UScalar.eq_of_val_eq (by simp [deref_val])
  by_cases lt : i.val < items.val.length
  case neg =>
    have done : ¬ i < items.len := by simpa [alloc.vec.Vec.len] using lt
    have finish : i ≥ items.deref.len := by rw [len]; scalar_tac
    obtain ⟨cf,body,more⟩ := (bind_eq_ok ..).mp run
    simp only [done,ite_false] at body
    obtain ⟨⟨dst,reads,os⟩,second,fin⟩ := (bind_eq_ok ..).mp body
    change gvrListFin dst reads os = ok cf at fin
    obtain ⟨pair,rfl⟩ := finished_list fin
    cases Result.ok_injective more
    have total := seqCells_take_le elemCells xs i.val
    have count := data.length
    have col : SuppliedUnitCost m.bits bound (freshEvents items.deref.len.val b.value.val) :=
      .record ⟨_,by simp [deref_val]; omega,.fresh b.valueSize⟩
    simp only [finish,ite_true,paths.collect_measured_list]
    obtain ⟨s1,⟨init,active,grants⟩ | ⟨reason,denied,stop⟩⟩ :=
      fresh_column b.results width here paid items.deref.len
    case inr =>
      refine ⟨_,col,s1,.inr ⟨reason,h,?_,heapExtends_refl _,valid,stop⟩⟩
      simp [denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]
    obtain ⟨_,charge,next,attempt⟩ := b.measured_collect width active grants data ext valid small
      (by omega) (by simp) (by simp [alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.new])
      (by simp [alloc.vec.Vec.new]) second fin
    refine ⟨_,col.append charge,next,?_⟩
    rw [← List.append_assoc]
    simp only [init,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    rcases attempt with ⟨ok,post⟩ | ⟨why,part,fail,grow,wf,stop⟩
    · exact .inl ⟨by rw [ok]; simp [uncurry],post⟩
    · exact .inr ⟨why,part,by rw [fail]; simp [uncurry],grow,wf,stop⟩
  have cmp : i < items.len := by simpa [alloc.vec.Vec.len] using lt
  have more : ¬ i ≥ items.deref.len := by rw [len]; scalar_tac
  have index := List.getElem?_eq_getElem lt
  have rawIndex : items.deref.val[i.val]? = some items.val[i.val] := by rwa [deref_val]
  have sup := data.sup
  unfold gvrSup at sup
  simp only [cmp,ite_true,vec_index_ok index,bind_ok,sup,Std.bind_assoc] at run
  obtain ⟨⟨step,dest⟩,read,tail⟩ := (bind_eq_ok ..).mp run
  obtain ⟨grow,wf,sm,cells,_,raw,node,writes,cost,s1,attempt⟩ :=
    b.batch_item width here paid data ext valid small (by omega) index read
  simp only [more,ite_false,slice_index_ok rawIndex,bind_ok]
  erw [vec_index_ok node]
  simp only [bind_ok]
  rcases attempt with ⟨ok,active,granted⟩ | ⟨reason,part,fail,larger,wf',stop⟩
  case inr =>
    refine ⟨_,cost,s1,.inr ⟨reason,part,?_,larger,wf',stop⟩⟩
    rw [fail]
    simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]
  apply MeasuredResult.prepend cost grow
  rw [ok]
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases step with
  | Need p k =>
    simp [uncurry,given.split] at tail
    obtain ⟨rfl,rfl⟩ := tail
    exact ⟨[],.empty,s1,.inl ⟨by simp only [bind_ok],by simpa using active,by simpa using granted⟩⟩
  | Done extra o =>
    obtain ⟨j,inc,plus⟩ := s1_spec_exists
      (show (i + 1#usize) ⦃ z => z.val = i.val + 1 ⦄ by step*)
    simp only [uncurry,given.split,bind_ok,inc] at tail
    simp only [inc,bind_ok]
    exact b.measured_scan width active granted data
      ⟨heapExtends_trans ext grow,wf,sm,by rw [plus]; omega⟩ tail
termination_by items.val.length - i.val
decreasing_by omega

end Lemma.Ir.Execution
