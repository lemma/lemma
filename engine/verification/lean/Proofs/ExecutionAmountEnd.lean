module
public import Proofs.ExecutionUnitFinish
public import Proofs.ExecutionAmountCost
public import Proofs.Steps.GivenAmountTail

/-! A supplied magnitude and the columns for its named factors
satisfy the same size and dimension obligations as a unit expression. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {A : AmIn}
    {reads : alloc.vec.Vec outcome.Place} {os : alloc.vec.Vec outcome.Outcome}
    {rs : List Place} {xs : List Outcome} {result : outcome.Stepped}
    {names : alloc.vec.Vec (Usize × Usize)} {exps : alloc.vec.Vec I64}
    {measures : alloc.vec.Vec (Usize × I64)}

def suppliedTerms (A : AmIn) (names : alloc.vec.Vec (Usize × Usize))
    (exps : alloc.vec.Vec I64) (measures : alloc.vec.Vec (Usize × I64)) : units.UnitTerms :=
  ⟨A.s.frame,some A.n,names.deref,exps.deref,measures.deref⟩

theorem StrictHost.amount_end (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (okA : AmOk A) (stored : (A.es.map (·.place)).Nodup)
    (budget : A.ns.sum ≤ stepRoom)
    (atEnd : AmState A h reads os A.fl.length rs xs)
    (pair : given.amount_columns A.fs (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) = ok (names,exps))
    (nameVals : names.val = A.fs.val.map (fun f => (f.measure,f.unit)))
    (expVals : exps.val = A.fs.val.map (fun f => f.exponent))
    (dim : given.measure_exponents A.fs = ok measures)
    (dimVals : measures.val = A.fs.val.map (fun f => (f.measure,f.exponent)))
    (ordinary : given.amount_sizes A.ctx h A.memo A.s A.n A.fs ⟨reads,os⟩ = ok (result,out)) :
    let call := units.try_finish_unit host A.ctx h A.memo (suppliedTerms A names exps measures) reads os state
    ∃ writes, UnitCost m.bits h.cells.val.length A.fl.length (stepRoom - A.fl.length) writes ∧ ∃ next,
      (call = ok (.Ok result,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, call = ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap A.nodes partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  let terms := suppliedTerms A names exps measures
  have info : UnitTermsRep A.c terms A.fl := by
    refine ⟨?_,?_,?_,okA.fits A⟩
    · simp [terms,suppliedTerms,deref_val,expVals,nameVals]
    · simpa [terms,suppliedTerms] using okA.hn
    · simp only [terms,suppliedTerms,deref_val,dimVals]
      exact ga_fd_rep okA.hF
  have namesLen : terms.names.val.length = A.fl.length := by
    simp [terms,suppliedTerms,deref_val,nameVals,okA.len_eq]
  have same : names.deref.len = A.fs.len :=
    UScalar.eq_of_val_eq (namesLen.trans (okA.len_eq A).symm)
  have room := ga_room_facts A okA
  have before : h.cells.val.length ≤ A.heap0.cells.val.length + 3 * A.fl.length := atEnd.len
  have env := ga_stepEnv_ext okA.hE atEnd.ext atEnd.wf
  have data : SizeInputs A.ctx h terms.names os.deref A.names xs := by
    refine ⟨env.2.1.2.2.2.2,?_,by rw [deref_val]; exact atEnd.os,?_,by omega⟩
    · simp only [terms,suppliedTerms,deref_val,nameVals]
      exact ga_names_rep okA.hF
    · intro j q o hq _ _
      obtain ⟨i,u,v,node,mu,uv⟩ := okA.sizeNodes A q (List.mem_of_getElem? hq)
      exact ⟨i,.sizeOf node mu uv⟩
  have aligned : xs.length = terms.names.val.length := by
    have read := atEnd.paths
    rw [ga_ks_take] at read
    rw [pathsReadW_length read,ga_ks_length,namesLen]
  have bound : reads.val.length ≤ stepRoom := by
    rw [atEnd.reads.length_eq]
    exact (Nat.le_add_right _ _).trans (atEnd.raw.trans budget)
  have direct : unitAfterInputs A.ctx h A.memo terms reads os = ok (result,out) := by
    simp only [given.amount_sizes,pair,dim,units.supplied_out,unitAfterInputs,unitStrict,unitValue,
      same,terms,suppliedTerms,Std.bind_assoc,uncurry,bind_ok] at ordinary ⊢
    exact ordinary
  have slack := okA.hlen
  have word : 4294967295 ≤ Usize.max := by scalar_tac
  obtain ⟨writes,bill,next,run⟩ := b.finish_unit (paths := stepRoom - A.fl.length) width here paid
    env ⟨env.2.2.2.2.2.1,stored⟩ (heapExtends_frame atEnd.ext okA.hS.1)
    info data aligned (by omega) (by omega) (by omega) direct
  rw [namesLen] at bill
  exact ⟨writes,bill,next,run⟩

end Lemma.Ir.Execution
