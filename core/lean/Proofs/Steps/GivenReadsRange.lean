module
public import Proofs.Steps.GivenReadsElem
public import Proofs.Steps.GivenAt
public import Proofs.Steps.GivenReadsLen

/-! Package F2-C3: the end of the reading of a range: the places of both ends, the outcome of
both ends as a strict operator, and `range_out`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

theorem gvr_elem_loop_eq (rb reads : alloc.vec.Vec eval.outcome.Place) (i : Usize) :
    eval.given.reads_elem_loop rb reads i = eval.given.instance_at_loop0_loop0 reads rb i := by
  unfold eval.given.reads_elem_loop eval.given.instance_at_loop0_loop0
    eval.given.reads_elem_loop.body eval.given.instance_at_loop0_loop0.body
  rfl

theorem gvr_top_loop_eq (reads r : alloc.vec.Vec eval.outcome.Place) (k : Usize) :
    eval.given.reads_top_loop0_loop0_loop0 reads r k = eval.given.instance_at_loop0_loop0 reads r k := by
  unfold eval.given.reads_top_loop0_loop0_loop0 eval.given.instance_at_loop0_loop0
    eval.given.reads_top_loop0_loop0_loop0.body eval.given.instance_at_loop0_loop0.body
  rfl

theorem gvr_append_elem (rb reads : alloc.vec.Vec eval.outcome.Place)
    (hroom : reads.val.length + rb.val.length ≤ Usize.max) :
    eval.given.reads_elem_loop rb reads 0#usize ⦃ out => out.val = reads.val ++ rb.val ⦄ := by
  rw [gvr_elem_loop_eq]
  have := gv_places_loop reads rb 0#usize (by simp) (by simpa using hroom)
  simpa using this

theorem gvr_append_top (reads r : alloc.vec.Vec eval.outcome.Place)
    (hroom : reads.val.length + r.val.length ≤ Usize.max) :
    eval.given.reads_top_loop0_loop0_loop0 reads r 0#usize ⦃ out => out.val = reads.val ++ r.val ⦄ := by
  rw [gvr_top_loop_eq]
  have := gv_places_loop reads r 0#usize (by simp) (by simpa using hroom)
  simpa using this


/-- The end of the reading of a range, as the Rust has it. -/
def gvrRangeFin (heap2 : eval.heap.Heap) (ra rb : alloc.vec.Vec eval.outcome.Place)
    (oa ob : eval.outcome.Outcome) : Result (eval.outcome.Stepped × eval.heap.Heap) := do
  let reads ← eval.given.reads_elem_loop rb ra 0#usize
  let os ← alloc.vec.Vec.push (alloc.vec.Vec.new eval.outcome.Outcome) oa
  let os1 ← alloc.vec.Vec.push os ob
  let s3 := alloc.vec.Vec.deref os1
  let (s4, heap3) ← eval.outcomes.strict heap2 s3
  match s4 with
  | eval.outcomes.Strict.Values vs =>
    let s5 := alloc.vec.Vec.deref vs
    let (out, heap4) ← eval.lists.range_out heap3 s5
    match out with
    | none => fail Error.panic
    | some o => ok (eval.outcome.Stepped.Done reads o, heap4)
  | eval.outcomes.Strict.Violation o => ok (eval.outcome.Stepped.Done reads o, heap3)

theorem gvr_isVal_of_mapM {os : List Outcome} {xs : List Value}
    (h : os.mapM Outcome.value? = some xs) : os.all Outcome.IsVal = true := by
  induction os generalizing xs with
  | nil => rfl
  | cons o os ih =>
    cases o with
    | val v =>
      simp only [List.mapM_cons, Outcome.value?, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some] at h
      obtain ⟨ys, hys, _⟩ := Option.bind_eq_some_iff.mp h
      simp [Outcome.IsVal, ih hys]
    | violation S hS => simp [Outcome.value?] at h

theorem gvr_range_fin (hRO : GvRangeOut) {ctx : eval.context.Ctx} {c : Ctx}
    {heap2 : eval.heap.Heap} (henv : GvPure ctx heap2 c)
    (hroom : heap2.cells.val.length + 1 < Usize.max)
    {ra rb : alloc.vec.Vec eval.outcome.Place}
    (hl : ra.val.length + rb.val.length ≤ Usize.max)
    {oa ob : eval.outcome.Outcome} {oa' ob' : Outcome}
    (hoa : OutcomeRep ctx.program.exprs.nodes.val heap2 oa oa')
    (hob : OutcomeRep ctx.program.exprs.nodes.val heap2 ob ob') :
    gvrRangeFin heap2 ra rb oa ob ⦃ r heap3 =>
      ∃ (reads : alloc.vec.Vec eval.outcome.Place) (o : eval.outcome.Outcome) (o' : Outcome),
        r = .Done reads o ∧ reads.val = ra.val ++ rb.val ∧ HeapExtends heap2 heap3 ∧
        WfHeap ctx.program.exprs.nodes.val heap3 ∧ CellsSmall heap3 ∧
        heap3.cells.val.length ≤ heap2.cells.val.length + 1 ∧
        OutcomeRep ctx.program.exprs.nodes.val heap3 o o' ∧
        strict [oa', ob'] rangeOut = some o' ⦄ := by
  unfold gvrRangeFin
  step with gvr_append_elem rb ra (by omega) as ⟨reads, hreads⟩
  step as ⟨os, hos⟩
  step as ⟨os1, hos1⟩
  have hos1' : os1.val = [oa, ob] := by rw [hos1, hos]; simp [alloc.vec.Vec.new]
  have hrep : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap2)
      (alloc.vec.Vec.deref os1).val [oa', ob'] := by
    rw [deref_val, hos1']
    exact .cons hoa (.cons hob .nil)
  obtain ⟨r, heapS, hr, hgS, hpost⟩ := s1_spec_exists_pair (s1_strict henv.2.2.1 (by omega)
    (alloc.vec.Vec.deref os1) hrep)
  simp only [hr, bind_ok, uncurry_apply_pair]
  cases r with
  | Values vs =>
    have hSeq := s1_strict_values_heap hr
    subst heapS
    obtain ⟨xs, hxs, hvs⟩ := hpost
    have hvs' : ValuesRep ctx.program.exprs.nodes.val heap2 (alloc.vec.Vec.deref vs) xs := by
      unfold ValuesRep; rw [deref_val]; exact hvs
    obtain ⟨r2, heap3, hr2, hext, hlen, hcs3, hwf3, hrep3⟩ :=
      hRO ctx heap2 c (alloc.vec.Vec.deref vs) xs henv hvs' hroom
    simp only [hr2, bind_ok, uncurry]
    have hall := gvr_isVal_of_mapM hxs
    have hstrict : strict [oa', ob'] rangeOut = Ir.rangeOut xs := by
      unfold strict
      simp [hall, hxs]
    have hsome : ∃ o', Ir.rangeOut xs = some o' := by
      cases oa' with
      | violation S hS => simp [Outcome.value?] at hxs
      | val a =>
        cases ob' with
        | violation S hS => simp [Outcome.value?] at hxs
        | val b =>
          simp [Outcome.value?] at hxs
          subst hxs
          exact ⟨_, rfl⟩
    cases r2 with
    | none =>
      obtain ⟨o', ho'⟩ := hsome
      rw [ho'] at hrep3
      simp [OptOutcomeRep] at hrep3
    | some o =>
      obtain ⟨o', ho'⟩ := hsome
      rw [ho'] at hrep3
      simp only [OptOutcomeRep] at hrep3
      simp only [spec_ok]
      exact ⟨reads, o, o', rfl, hreads, hext, hwf3, hcs3, by omega, hrep3, hstrict.trans ho'⟩
  | Violation o =>
    obtain ⟨hn, hrep2⟩ := hpost
    obtain ⟨hextS, hwfS, hlenS, hcsS⟩ := hgS
    cases ho' : Outcome.combined [oa', ob'] with
    | none => rw [ho'] at hrep2; simp [OptOutcomeRep] at hrep2
    | some o' =>
      rw [ho'] at hrep2
      simp only [OptOutcomeRep] at hrep2
      simp only [spec_ok]
      refine ⟨reads, o, o', rfl, hreads, hextS, hwfS, hcsS henv.2.2.2.2.1, hlenS, hrep2, ?_⟩
      unfold strict
      simp [hn, ho']

end Lemma.Link
