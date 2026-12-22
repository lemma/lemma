module
public import Proofs.ExecutionMeasuredBatch

/-! The collecting pass preserves every operand in list order.
The ordinary return rules out a new suspension during this pass. -/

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

theorem StrictHost.measured_collect (b : StrictHost host m live)
    {state : M} {prior : List Event} {h : heap.Heap} {i : Usize}
    {reads : alloc.vec.Vec outcome.Place} {os : alloc.vec.Vec outcome.Outcome}
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (data : MeasuredBatch u start c es Φ l E e items xs bs bound)
    (ext : HeapExtends start h) (valid : WfHeap u.ctx.program.exprs.nodes.val h) (small : CellsSmall h)
    (budget : h.cells.val.length ≤ start.cells.val.length + seqCells elemCells xs +
      seqCells elemCells (xs.take i.val))
    (ix : i.val ≤ items.val.length)
    (used : reads.val.length ≤ (bs.take i.val).sum) (size : os.val.length = i.val)
    (each : ∀ o ∈ os.val, ∃ v, OutcomeRep u.ctx.program.exprs.nodes.val h o v)
    (run : given.reads_top_loop0_loop0 u.ctx.program u.ctx.annotations u.ctx.tables
      u.ctx.request.values u.ctx.request.entries u.ctx.request.first h u.memo u.known
      u.member.frame u.member.instance u.member.definition u.member.label e items reads os i =
        ok (dst,collected,values))
    (last : gvrListFin (γ := heap.Heap × Usize) dst collected values = ok (.done (result,out))) :
    MeasuredResult m live bound prior u.ctx.program.exprs.nodes.val h
      (paths.collect_measured_list_loop host u.ctx.program u.ctx.annotations u.ctx.tables u.ctx.request
        u.memo u.known u.member.frame u.member.instance u.member.definition u.member.label u.member.ty
        h items.deref state reads os i) result out := by
  unfold given.reads_top_loop0_loop0 at run
  rw [ga_loop_eq] at run
  unfold paths.collect_measured_list_loop
  rw [ga_loop_eq]
  dsimp only at run ⊢
  rw [given.reads_top_loop0_loop0.body] at run
  rw [paths.collect_measured_list_loop.body]
  have len : items.deref.len = items.len := UScalar.eq_of_val_eq (by simp [deref_val])
  by_cases lt : i.val < items.val.length
  case neg =>
    have done : ¬ i < items.len := by simpa [alloc.vec.Vec.len] using lt
    have finish : i ≥ items.deref.len := by rw [len]; scalar_tac
    simp [done] at run
    obtain ⟨rfl,rfl,rfl⟩ := run
    have total := seqCells_take_le elemCells xs i.val
    have safe := data.safe
    have limit := data.limit
    have count := data.length
    obtain ⟨_,_,cost,store,t,call⟩ := b.list_result (bound := bound) width here paid reads valid
      (by omega) each data.length (by omega) (by omega)
    refine ⟨_,.append (.strict ⟨_,by omega,_,by omega,cost⟩) (.store store),t,?_⟩
    simp only [finish,ite_true]
    rcases call with ⟨o,after,ok,direct,paid'⟩ | ⟨why,part,fail,grow,wf,stop⟩
    · rw [direct] at last
      cases Result.ok_injective last
      exact .inl ⟨by simp [ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch],paid'⟩
    · exact .inr ⟨why,part,by simp [fail,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err],grow,wf,stop⟩
  have cmp : i < items.len := by simpa [alloc.vec.Vec.len] using lt
  have more : ¬ i ≥ items.deref.len := by rw [len]; scalar_tac
  have index := List.getElem?_eq_getElem lt
  have rawIndex : items.deref.val[i.val]? = some items.val[i.val] := by rwa [deref_val]
  have sup := data.sup
  unfold gvrSup at sup
  simp only [cmp,ite_true,vec_index_ok index,bind_ok,sup,Std.bind_assoc] at run
  obtain ⟨⟨step,dest⟩,read,tail⟩ := (bind_eq_ok ..).mp run
  obtain ⟨grow,wf,sm,cells,post,raw,node,writes,cost,s1,attempt⟩ :=
    b.batch_item width here paid data ext valid small budget index read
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
  | Need => simp [uncurry,given.split] at tail
  | Done extra o =>
    obtain ⟨short,v,vo⟩ := post
    have count := data.reads
    have consumed := Lemma.Link.sum_take_le bs (i.val + 1)
    have cap := data.length
    obtain ⟨full,join,eq⟩ := s1_spec_exists (gvr_append_top reads extra (by omega))
    obtain ⟨os',push,osEq⟩ := s1_spec_exists (alloc.vec.Vec.push_spec os o (by omega))
    obtain ⟨j,inc,plus⟩ := s1_spec_exists
      (show (i + 1#usize) ⦃ z => z.val = i.val + 1 ⦄ by step*)
    simp only [uncurry,given.split,bind_ok,join,push,inc] at tail
    have few : full.val.length ≤ (bs.take j.val).sum := by rw [eq,List.length_append,plus]; omega
    obtain ⟨_,bill,s2,joined⟩ := SlotsAt.append_operands b.reads b.placeSize width active granted
      (row := reads) (sizes := extra.deref) (i := 0#usize) (dst := full) (by rwa [deref_val])
      (show full.val.length ≤ 2 * stepRoom by have := Lemma.Link.sum_take_le bs j.val; omega) bound
    have charge : SuppliedUnitCost m.bits bound _ := .record ⟨_,le_rfl,.operands bill⟩
    simp only [units.append_operands]
    rcases joined with ⟨made,live2,pass2⟩ | ⟨why,denied,stop⟩
    case inr =>
      exact ⟨_,charge,s2,.inr ⟨why,dest,by simp [denied,uncurry,WorldId.from_err],
        heapExtends_refl _,wf,stop⟩⟩
    apply MeasuredResult.prepend charge (heapExtends_refl _)
    simp only [made,bind_ok,uncurry,push,inc]
    have each' : ∀ x ∈ os'.val, ∃ v, OutcomeRep u.ctx.program.exprs.nodes.val dest x v := by
      intro x mem
      rw [osEq,List.mem_append,List.mem_singleton] at mem
      rcases mem with prev | rfl
      · obtain ⟨y,vy⟩ := each x prev
        exact ⟨y,heapExtends_outcome grow vy⟩
      · exact ⟨v,vo⟩
    exact b.measured_collect width live2 pass2 data (heapExtends_trans ext grow) wf sm
      (by rw [plus]; omega) (by omega) few (by simp [osEq,size,plus]) each' tail last
termination_by items.val.length - i.val
decreasing_by omega

end Lemma.Ir.Execution
