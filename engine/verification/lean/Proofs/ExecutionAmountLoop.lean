module
public import Proofs.ExecutionAmountSizes
public import Proofs.Steps.GivenFinal

/-! The capacity of the outcomes is paid for once. A missing path
ends the scan without starting any size lookups. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {A : AmIn}
    {fs : alloc.vec.Vec request.ReqFactor}
    {reads : alloc.vec.Vec outcome.Place} {os : alloc.vec.Vec outcome.Outcome} {i : Usize}
    {rs : List Place} {xs : List Outcome} {result : outcome.Stepped} {bound : Nat}

abbrev measuredCall (host : storage.Storage M) (A : AmIn) (fs : alloc.vec.Vec request.ReqFactor)
    (h : heap.Heap) (state : M) (reads : alloc.vec.Vec outcome.Place)
    (os : alloc.vec.Vec outcome.Outcome) (i : Usize) :=
  given.MeasuredInput.amount_loop host A.ctx.program A.ctx.annotations A.ctx.tables A.ctx.request
    A.memo A.known A.s.frame A.s.instance A.s.definition A.s.label A.s.ty h A.n fs state reads os i

theorem amountHelpers : AmHyps := ⟨helper_pathRead_proof,gvPathReadGrow_proof,gvSizePlaces_proof,
    gvSuppliedOut_proof,Helper.factorsDimNarrow_proof,Lists.gvRaise_proof,gvSizeSmall_proof⟩

theorem StrictHost.measured_loop (b : StrictHost host m live)
    {state : M} {prior : List Event} {h : heap.Heap} {i : Usize}
    {reads : alloc.vec.Vec outcome.Place} {os : alloc.vec.Vec outcome.Outcome}
    {rs : List Place} {xs : List Outcome}
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (okA : AmOk A) (stored : (A.es.map (·.place)).Nodup)
    (budget : A.ns.sum ≤ stepRoom) (limit : A.heap0.cells.val.length + A.cost ≤ bound)
    (program : planWork A.c.prog A.c.ann ≤ bound)
    (wellformed : A.Tm.WF A.c.prog A.I.definition) (data : fs.deref = A.fs)
    (atI : AmState A h reads os i.val rs xs)
    (run : amountCall A h reads os i = ok (result,out)) :
    let call := measuredCall host A fs h state reads os i
    ∃ writes, NamedAmountCost m.bits bound A.fl.length writes ∧ ∃ next,
      (call = ok (.Ok result,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, call = ok (.Err reason,partialHeap,next) ∧ HeapExtends A.heap0 partialHeap ∧
        WfHeap A.nodes partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  dsimp only
  have count : fs.val.length = A.fl.length := by
    rw [← deref_val fs,data,okA.len_eq]
  unfold measuredCall given.MeasuredInput.amount_loop
  rw [ga_loop_eq]
  dsimp only
  simp only [given.MeasuredInput.amount_loop.body]
  by_cases last : i ≥ fs.len
  · have eq : i.val = A.fl.length := by have := atI.le; scalar_tac
    have atEnd : AmState A h reads os A.fl.length rs xs := by rw [← eq]; exact atI
    have direct := amount_at_end (by rw [okA.len_eq,eq]) run
    obtain ⟨_,charge,next,attempt⟩ :=
      b.amount_sizes width here paid okA stored budget limit atEnd direct
    refine ⟨_,charge,next,?_⟩
    simp only [last,↓reduceIte,data]
    rcases attempt with ⟨done,good⟩ | ⟨reason,part,stop,ext,wf,bad⟩
    · exact .inl ⟨by rw [done]; simp only [bind_ok,uncurry],good⟩
    · exact .inr ⟨reason,part,by rw [stop]; simp only [bind_ok,uncurry],
        heapExtends_trans atI.ext ext,wf,bad⟩
  have lt : i.val < A.fl.length := by scalar_tac
  obtain ⟨f,_,kp,hf,_,lookup,known,room,_,raw,_⟩ := am_prep A okA atI lt
  obtain ⟨r,dst,direct,advance⟩ := amount_next amountHelpers okA atI lt hf run
  have small : h.cells.val.length ≤ bound := by
    have used := atI.len
    rw [A.cost_eq,AmIn.fsum] at limit
    unfold AmIn.growth at used
    omega
  obtain ⟨writes,charge,t,attempt⟩ := b.factor (reads := reads) width here paid okA program wellformed atI.ext
    atI.wf (by omega) small lookup known (by omega) direct
  rw [← data,deref_val] at hf
  simp only [last,↓reduceIte,vec_index_ok hf,bind_ok]
  rcases attempt with ⟨step,call,record,active,grants⟩ | ⟨reason,part,denied,ext,wf,bad⟩
  case inr =>
    refine ⟨_,.paths charge,t,.inr ⟨reason,part,?_,heapExtends_trans atI.ext ext,wf,bad⟩⟩
    rw [denied]
    simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]
  have next := advance step record
  rw [call]
  simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  cases step with
  | Need p k =>
    obtain ⟨rfl,rfl⟩ := next
    exact ⟨_,.paths charge,t,.inl ⟨by simp only [bind_ok],active,grants⟩⟩
  | Done full o =>
    obtain ⟨os',j,ys,zs,push,inc,plus,atJ,more⟩ := next
    obtain ⟨later,bill,u,reply⟩ := b.measured_loop width active grants okA stored budget
      limit program wellformed data atJ more
    refine ⟨_,NamedAmountCost.prepend charge bill,u,?_⟩
    simp only [push,inc,bind_ok]
    simpa only [measuredCall,given.MeasuredInput.amount_loop,given.MeasuredInput.amount_loop.body,List.append_assoc] using! reply
termination_by A.fl.length - i.val
decreasing_by omega

theorem StrictHost.measured_amount (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (okA : AmOk A) (stored : (A.es.map (·.place)).Nodup)
    (budget : A.ns.sum ≤ stepRoom) (limit : A.heap0.cells.val.length + A.cost ≤ bound)
    (program : planWork A.c.prog A.c.ann ≤ bound)
    (wellformed : A.Tm.WF A.c.prog A.I.definition) (data : fs.deref = A.fs)
    (run : given.reads_amount A.ctx A.heap0 A.memo A.known A.s A.n A.fs = ok (result,out)) :
    let call := given.MeasuredInput.amount host (measuredInput A) A.heap0 (.Amount A.n fs) state
    ∃ writes, SuppliedUnitCost m.bits bound writes ∧ ∃ next,
      (call = ok (.Ok result,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, call = ok (.Err reason,partialHeap,next) ∧ HeapExtends A.heap0 partialHeap ∧
        WfHeap A.nodes partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  dsimp only
  have count : fs.len.val = A.fl.length := by simp [← okA.len_eq A,← data,deref_val]
  have few := okA.hlen
  have first : FactorCost bound (freshEvents fs.len.val b.value.val) :=
    .read ⟨_,by omega,.fresh b.valueSize⟩
  unfold given.MeasuredInput.amount
  obtain ⟨t,⟨init,active,grants⟩ | ⟨reason,denied,stop⟩⟩ := fresh_column b.results width here paid fs.len
  · obtain ⟨events,bill,next,reply⟩ := b.measured_loop width active grants okA stored budget limit
      program wellformed data okA.initial run
    refine ⟨_,.convert ⟨_,few,NamedAmountCost.prepend first bill⟩,next,?_⟩
    simp only [init,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    simpa only [measuredInput,measuredCall,List.append_assoc] using reply
  · refine ⟨_,.convert ⟨_,few,.paths first⟩,t,.inr ⟨reason,A.heap0,?_,heapExtends_refl _,
      okA.hE.2.1.2.2.1,stop⟩⟩
    simp [denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]

end Lemma.Ir.Execution
