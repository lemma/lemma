module
public import Proofs.ExecutionAmountEnd
public import Proofs.ExecutionUnitColumns
public import Proofs.ExecutionFactor
public import Proofs.Steps.GivenShapeUnits

/-! The three columns for a supplied amount have the same length.
They are all built before the gather, even if a size is missing. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {A : AmIn}
    {reads : alloc.vec.Vec outcome.Place} {os : alloc.vec.Vec outcome.Outcome}
    {rs : List Place} {xs : List Outcome} {result : outcome.Stepped} {bound : Nat}

theorem StrictHost.amount_sizes (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (okA : AmOk A) (stored : (A.es.map (·.place)).Nodup)
    (budget : A.ns.sum ≤ stepRoom) (limit : A.heap0.cells.val.length + A.cost ≤ bound)
    (atEnd : AmState A h reads os A.fl.length rs xs)
    (ordinary : given.amount_sizes A.ctx h A.memo A.s A.n A.fs ⟨reads,os⟩ = ok (result,out)) :
    let call := given.MeasuredInput.sizes host (measuredInput A) h A.n A.fs ⟨reads,os⟩ state
    ∃ writes, NamedAmountCost m.bits bound A.fl.length writes ∧ ∃ next,
      (call = ok (.Ok result,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, call = ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap A.nodes partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  dsimp only
  obtain ⟨layout,fits,planner⟩ := b.dimension.planner
  obtain ⟨size,bytes,terms⟩ := planner.copies.dimensions
  have st : size.val ≤ 16 := bytes.trans_le layout.copies.dimension
  have se : (8#usize).val ≤ 16 := by decide
  have same : A.fs.len.val = A.fl.length := (Slice.len_val _).trans (okA.len_eq A)
  have short : h.cells.val.length + A.fl.length ≤ bound := by
    rw [A.cost_eq] at limit
    have := atEnd.len
    have := A.growth_len_le
    omega
  obtain ⟨⟨names,exps⟩,pair,nameVals,expVals⟩ := s1_spec_exists (ga_names A.fs)
  obtain ⟨measures,loopRun,dimVals⟩ := s1_spec_exists (gs_measure_exponents_loop A.fs
    (alloc.vec.Vec.new _) 0#usize (by simp) (by simp [alloc.vec.Vec.new]))
  have dim : given.measure_exponents A.fs = ok measures := by
    obtain ⟨v,read,vals⟩ := s1_spec_exists (gs_measure_exponents A.c.prog A.fs)
    have : v = measures := alloc.vec.Vec.ext _ _ (vals.trans dimVals.symm)
    exact this ▸ read
  unfold given.MeasuredInput.sizes
  obtain ⟨s1,⟨c1,h1,p1⟩ | ⟨reason,c1,stop⟩⟩ := fresh_column planner.operandsCopy width here paid A.fs.len
  case inr =>
    refine ⟨_,.columns .empty (.column fits.pairSize .none),s1,
      .inr ⟨reason,h,?_,heapExtends_refl _,atEnd.wf,by simpa [same] using stop⟩⟩
    simp [c1,uncurry,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]
  simp only [c1,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨s2,⟨c2,h2,p2⟩ | ⟨reason,c2,stop⟩⟩ := fresh_column b.exponents width h1 p1 A.fs.len
  case inr =>
    refine ⟨_,.columns .empty (.column fits.pairSize (.column se .none)),s2,
      .inr ⟨reason,h,?_,heapExtends_refl _,atEnd.wf,by simpa [same] using stop⟩⟩
    simp [c2,uncurry,WorldId.from_err]
  simp only [c2,uncurry,bind_ok,pair,given.try_measure_exponents,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨s3,⟨c3,h3,p3⟩ | ⟨reason,c3,stop⟩⟩ := fresh_column terms width h2 p2 A.fs.len
  have columns := UnitColumnWrites.column fits.pairSize (.column se (.column st
    (UnitColumnWrites.none (n := A.fl.length) (k := 0))))
  case inr =>
    refine ⟨_,.columns .empty (.column fits.pairSize (.column se (.column st .none))),s3,
      .inr ⟨reason,h,?_,heapExtends_refl _,atEnd.wf,by simpa [same] using stop⟩⟩
    simp [c3,uncurry,WorldId.from_err]
  obtain ⟨events,bill,next,attempt⟩ := b.amount_end width h3 p3 okA stored budget atEnd
    pair nameVals expVals dim dimVals ordinary
  refine ⟨_,.finish .empty columns ⟨_,_,short,by have := okA.hlen; omega,bill⟩,next,?_⟩
  rcases attempt with ⟨done,alive,accepted⟩ | ⟨reason,partialHeap,failed,ext,valid,stop⟩
  · exact .inl ⟨by simpa [c3,uncurry,loopRun,measuredInput,suppliedTerms] using done,
      by simpa [same] using alive,by simpa [same] using accepted⟩
  · exact .inr ⟨reason,partialHeap,by simpa [c3,uncurry,loopRun,measuredInput,suppliedTerms] using failed,
      ext,valid,by simpa [same] using stop⟩

end Lemma.Ir.Execution
