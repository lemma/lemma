module
public import Proofs.Steps.ListsCIter
public import Proofs.Steps.ListsBReads
public import Proofs.Steps.ListsStepMap

/-! The consulted list and predicate places are followed by at most
one pending element. The vector is reserved before the first push. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

abbrev directFind := plan.occurrences.Direct.Insts.Lemma_irEvalSteps_listsFindBuffer

/-- What the loop of `find` reads once it stops at the element `m`: the list, then the conditions of
the elements before `m` (`find_reads`), when their places all have outcomes (their frames are in the
heap, so the heap is unchanged). -/
theorem find_prefix_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (memo : eval.outcome.Memo) (es : List Entry)
    (place p : eval.outcome.Place) (v m cond : Usize) (Φ : Frame) (op ce : Expr) (π0 : Place)
    (x : Value) (ts : List Ir.Thunk)
    (hmemo : MemoReads nodes heap memo es) (hwf : WfHeap nodes heap) (hprog : WfExprs nodes)
    (hroom : ListRoom heap)
    (hΦ : FrameRep nodes heap place.frame.val Φ) (hop : ExprRep nodes place.expr.val op)
    (hce : ExprRep nodes cond.val ce)
    (hx : ValueRep nodes heap v.val x) (hts : x.asList? = some ts) (h30 : ts.length ≤ stepRoom)
    (hp : PlaceRep nodes heap p π0) (hm : m.val ≤ ts.length)
    (hall : ∀ j (hj : j < ts.length), j < m.val →
      Memo.ofEntries es ⟨Φ.extend op ts[j] (j + 1), ce⟩ ≠ none)
    (rv : alloc.vec.Vec eval.outcome.Place) (hrv' : rv.val = [p]) :
    eval.steps_lists.find_reads_loop heap memo place m v cond rv 0#usize ⦃ r =>
      r.1 = heap ∧
        List.Forall₂ (PlaceRep nodes heap) r.2.val (π0 :: (elementPlaces op Φ ts ce).take m.val) ⦄ := by
  unfold eval.steps_lists.find_reads_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec eval.outcome.Place × Usize) =>
      m.val - q.2.2.val)
    (inv := fun q => q.1 = heap ∧ q.2.2.val ≤ m.val ∧
      List.Forall₂ (PlaceRep nodes heap) q.2.1.val
        (π0 :: (elementPlaces op Φ ts ce).take q.2.2.val))
  · rintro ⟨hh, reads, k⟩ ⟨hh0, hkm, hreads⟩
    simp only at hh0 hkm hreads ⊢
    subst hh0
    unfold eval.steps_lists.find_reads_loop.body
    by_cases hlt : k < m
    · have hkm' : k.val < m.val := by scalar_tac
      have hk : k.val < ts.length := by omega
      simp only [hlt, ↓reduceIte]
      obtain ⟨o0, hM⟩ := Option.ne_none_iff_exists'.mp (hall k.val hk hkm')
      obtain ⟨t,h₁,i,q,h₂,pick,inc,hi,bound,added,rep,stored₂,same⟩ :=
        lb_elem_place hh memo es place v k cond Φ op ce x ts hmemo hwf hprog hroom
          hΦ hop hce hx hts h30 hk
      obtain ⟨_,eqHeap,_⟩ := same (by rw [hM]; simp)
      subst h₂
      obtain ⟨o,read,meaning⟩ := spec_imp_exists (s1_get_spec hwf hprog hmemo rep)
      rw [hM] at meaning
      cases o with
      | none => exact meaning.elim
      | some o =>
      have hcap : reads.val.length < Usize.max := by
        have h1 := hreads.length_eq
        have h2 := hroom.slack
        simp only [List.length_cons, List.length_take, lb_elementPlaces_length] at h1
        omega
      obtain ⟨reads1, hp1, hreads1⟩ := spec_imp_exists
        (alloc.vec.Vec.push_spec reads q hcap)
      simp only [pick,inc,bound,read,hp1,Std.bind_ok,uncurry,spec_ok,core.option.Option.is_none,Option.isNone,massert,Bool.false_eq_true,not_false_eq_true,↓reduceIte]
      refine ⟨⟨trivial, by omega, ?_⟩, by scalar_tac⟩
      rw [hreads1, hi, lb_elementPlaces_take_succ op Φ ts ce k.val hk, ← List.cons_append]
      exact Lemma.Ir.AbsStep.f2_append_one hreads rep
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : k.val = m.val := by
        have : ¬ k.val < m.val := by scalar_tac
        omega
      rw [this] at hreads
      exact ⟨trivial, hreads⟩
  · refine ⟨rfl, by simp, ?_⟩
    rw [hrv']
    exact .cons hp .nil

theorem find_reads_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (memo : eval.outcome.Memo) (es : List Entry)
    (place p : eval.outcome.Place) (v m cond : Usize) (Φ : Frame) (op ce : Expr) (π0 : Place)
    (x : Value) (ts : List Ir.Thunk)
    (hmemo : MemoReads nodes heap memo es) (hwf : WfHeap nodes heap) (hprog : WfExprs nodes)
    (hroom : ListRoom heap)
    (hΦ : FrameRep nodes heap place.frame.val Φ) (hop : ExprRep nodes place.expr.val op)
    (hce : ExprRep nodes cond.val ce)
    (hx : ValueRep nodes heap v.val x) (hts : x.asList? = some ts) (h30 : ts.length ≤ stepRoom)
    (hp : PlaceRep nodes heap p π0) (hm : m.val ≤ ts.length)
    (hall : ∀ j (hj : j < ts.length), j < m.val →
      Memo.ofEntries es ⟨Φ.extend op ts[j] (j + 1), ce⟩ ≠ none)
    (tail : Option eval.outcome.Place) (rs : List Place)
    (last : List.Forall₂ (PlaceRep nodes heap) tail.toList rs) :
    ∃ reads : alloc.vec.Vec eval.outcome.Place,
      eval.steps_lists.find_reads directMap.planpremisesTableBufferSelfPlaceInst
        heap memo place (p,v) m (cond,tail) () = ok (.Ok reads,heap,()) ∧
      List.Forall₂ (PlaceRep nodes heap) reads.val
        ((π0 :: (elementPlaces op Φ ts ce).take m.val) ++ rs) := by
  obtain ⟨rv,hrv,hrv'⟩ := spec_imp_exists (lb_one_read p)
  unfold eval.steps_lists.one_read eval.copies.one_place alloc.vec.Vec.with_capacity at hrv
  obtain ⟨⟨h,reads⟩,run,equal,rep⟩ := spec_imp_exists (find_prefix_spec heap memo es place p
    v m cond Φ op ce π0 x ts hmemo hwf hprog hroom hΦ hop hce hx hts h30 hp hm hall rv hrv')
  dsimp only at equal rep
  subst h
  have room := hroom.slack
  unfold eval.steps_lists.find_reads
  cases tail with
  | none =>
    cases last
    obtain ⟨count,inc,len⟩ := spec_imp_exists
      (Usize.add_spec (x := m) (y := 1#usize) (by scalar_tac))
    exact ⟨reads,by simp [inc,plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,
      uncurry,core.result.Result.Insts.CoreOpsTry.branch,hrv,run],by simpa using rep⟩
  | some q =>
    obtain ⟨count,inc,len⟩ := spec_imp_exists
      (Usize.add_spec (x := m) (y := 2#usize) (by scalar_tac))
    have cap : reads.val.length < Usize.max := by
      have len := rep.length_eq
      simp only [List.length_cons,List.length_take,lb_elementPlaces_length] at len
      omega
    obtain ⟨output,pushed,items⟩ := spec_imp_exists (alloc.vec.Vec.push_spec reads q cap)
    refine ⟨output,by simp [inc,plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,
      uncurry,core.result.Result.Insts.CoreOpsTry.branch,hrv,run,pushed],?_⟩
    rw [items]
    exact List.rel_append rep last

end Lemma.Link.Lists
