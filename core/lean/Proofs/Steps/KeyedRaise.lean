module
public import Proofs.Steps.StepRaise
public import Proofs.Steps.PureSources
public import Proofs.Steps.PureOutcomes
public import Proofs.Steps.GivenCopy
public import Proofs.Steps.KeyedParts

/-! Package K1: `source`, `raise_all` and `raise` of `core/src/eval/outcomes.rs`. The subject of a
violation is the same cell for every requirement raised in a frame, so `raise_all` of `n`
requirements adds the subject once and one source for each requirement. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Link.Lists

namespace Lemma.Proofs

open Lemma.Ir

/-- `copy_req` copies the requirement. -/
theorem kr_copy_req (r : eval.heap.Req) : eval.copies.copy_req r = ok r := by
  unfold eval.copies.copy_req
  cases r <;> simp [gv_copy_ty, gv_copy_ids', rational_clone_eq]

/-- `subject` of a subject that the heap has: the heap is unchanged. -/
theorem kr_subject_found {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {nodes : List ir.program.Node} (hp : ProgramRep ctx.program c.prog)
    (hnodes : nodes = ctx.program.exprs.nodes.val)
    (hwf : WfHeap nodes heap.cells.val) (hwe : WfExprs nodes)
    (hroom : heap.cells.val.length + 1 ≤ Usize.max) {frame : Usize} {Φ : Frame}
    (hfr : FrameRep nodes heap.cells.val frame.val Φ)
    (hs0 : ∃ s0, SubjectRep nodes heap.cells.val s0 (c.subject Φ)) :
    eval.outcomes.subject ctx heap frame ⦃ s heap' =>
      heap' = heap ∧ SubjectRep nodes heap.cells.val s.val (c.subject Φ) ⦄ := by
  obtain ⟨s, heap1, hs, cell, hint, -, hsr⟩ :=
    s1_spec_exists_pair (s1_subject hp hnodes hwf hwe hroom hfr)
  rw [hs]
  obtain ⟨s0, hs0⟩ := hs0
  obtain ⟨hext, hwf1, hget, hlen, hmem, hcases, hfound⟩ := hint
  have hss : s.val = s0 :=
    hwf1.2.2.2.2.2.2.2.1 _ _ _ hsr (subjectMono hext hs0)
  have hs0lt : s0 < heap.cells.val.length := by
    cases hs0 with
    | mk h _ _ _ => exact (List.getElem?_eq_some_iff.mp h).1
  have hcell : heap.cells.val[s0]? = some cell := by
    have h1 : heap1.cells.val[s0]? = some cell := by rw [← hss]; exact hget
    rcases hcases with h | h
    · rw [h] at h1; exact h1
    · rw [h, List.getElem?_append_left hs0lt] at h1; exact h1
  have hh : heap1 = heap := hfound ⟨s0, hcell⟩
  subst hh
  simp only [spec_ok, uncurry']
  exact ⟨trivial, hsr⟩

/-- A source cell that follows the subject; a source that the heap has is found. -/
theorem kr_intern_source {nodes : List ir.program.Node}
    {heap1 : eval.heap.Heap} {c : Ctx} {Φ : Frame} (hwf1 : WfHeap nodes heap1.cells.val)
    (hwe : WfExprs nodes) (hsm1 : CellsSmall heap1)
    (hroom : heap1.cells.val.length + 1 ≤ Usize.max) {s : Usize} {req : eval.heap.Req}
    {rr : Requirement} (hsr : SubjectRep nodes heap1.cells.val s.val (c.subject Φ))
    (hreq : ReqRep nodes heap1.cells.val req rr) :
    ∃ id heap2, eval.heap.Heap.intern heap1 (.Source s req) = ok (id, heap2) ∧
      HeapExtends heap1 heap2 ∧ WfHeap nodes heap2.cells.val ∧
      heap2.cells.val.length ≤ heap1.cells.val.length + 1 ∧ CellsSmall heap2 ∧
      SourceRep nodes heap2.cells.val id.val ⟨c.subject Φ, rr⟩ ∧
      ((∃ i, SourceRep nodes heap1.cells.val i ⟨c.subject Φ, rr⟩) → heap2 = heap1) := by
  obtain ⟨id, heap2, hi, hint2⟩ := s1_intern hwf1 hwe (.Source s req)
    (by
      intro x hx
      simp only [cellParts, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Lists.subject_lt hsr
      · exact s1_reqParts_lt hreq x hx)
    (s1_req_valid hreq s) (by simp [CellInRange]) hroom
  have hsrc : SourceRep nodes heap2.cells.val id.val ⟨c.subject Φ, rr⟩ :=
    .mk hint2.2.2.1 (Lists.subjectMono hint2.1 hsr) (Lists.reqMono hint2.1 hreq)
  refine ⟨id, heap2, hi, hint2.1, hint2.2.1, hint2.2.2.2.1,
    s1_small_of_interned hsm1 hint2 (by simp [S1CellSmall]), hsrc, ?_⟩
  rintro ⟨i, hiS⟩
  have hilt : i < heap1.cells.val.length := by
    cases hiS with
    | mk h _ _ => exact (List.getElem?_eq_some_iff.mp h).1
  have hid : id.val = i :=
    s1_wf_source_inj hint2.2.1 _ _ _ hsrc (Lists.sourceMono hint2.1 hiS)
  have h1 : heap2.cells.val[i]? = some (eval.heap.Cell.Source s req) := by
    rw [← hid]; exact hint2.2.2.1
  have hcell : heap1.cells.val[i]? = some (eval.heap.Cell.Source s req) := by
    rcases hint2.2.2.2.2.2.1 with h | h
    · rw [h] at h1; exact h1
    · rw [h, List.getElem?_append_left hilt] at h1; exact h1
  exact hint2.2.2.2.2.2.2 ⟨i, hcell⟩

/-- `source`: the source of a requirement raised in a frame: at most two new cells (the subject
and the source), one when the heap has the subject, none when it has the source. -/
theorem kr_source_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {nodes : List ir.program.Node} (hp : ProgramRep ctx.program c.prog)
    (hnodes : nodes = ctx.program.exprs.nodes.val) {Φ : Frame}
    (hwf : WfHeap nodes heap.cells.val) (hwe : WfExprs nodes)
    (hroom1 : heap.cells.val.length + 1 ≤ Usize.max)
    (hroom2 : (¬ ∃ i, ∃ rr' : Requirement, SourceRep nodes heap.cells.val i ⟨c.subject Φ, rr'⟩) →
      heap.cells.val.length + 2 ≤ Usize.max)
    (hsm : CellsSmall heap) {frame : Usize}
    (hfr : FrameRep nodes heap.cells.val frame.val Φ) {req : eval.heap.Req}
    {rr : Requirement} (hreq : ReqRep nodes heap.cells.val req rr) :
    eval.outcomes.source ctx heap frame req ⦃ id heap' =>
      HeapExtends heap heap' ∧ WfHeap nodes heap'.cells.val ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 2 ∧ CellsSmall heap' ∧
      SourceRep nodes heap'.cells.val id.val ⟨c.subject Φ, rr⟩ ∧
      ((∃ s0, SubjectRep nodes heap.cells.val s0 (c.subject Φ)) →
        heap'.cells.val.length ≤ heap.cells.val.length + 1) ∧
      ((∃ i, SourceRep nodes heap.cells.val i ⟨c.subject Φ, rr⟩) →
        heap'.cells.val.length ≤ heap.cells.val.length) ⦄ := by
  unfold eval.outcomes.source
  by_cases hs0 : ∃ s0, SubjectRep nodes heap.cells.val s0 (c.subject Φ)
  · obtain ⟨s, heap1, hs, hh, hsr⟩ := s1_spec_exists_pair
      (kr_subject_found hp hnodes hwf hwe hroom1 hfr hs0)
    rw [hs]
    simp only [bind_ok]
    subst hh
    obtain ⟨id, heap2, hi, hext, hwf2, hl, hsm2, hsrc, hfd⟩ :=
      kr_intern_source (c := c) (Φ := Φ) hwf hwe hsm hroom1 hsr hreq
    show eval.heap.Heap.intern _ (eval.heap.Cell.Source s req) ⦃ _ _ => _ ⦄
    rw [hi]
    simp only [spec_ok]
    refine ⟨hext, hwf2, ?_, hsm2, hsrc, fun _ => hl, fun h => ?_⟩
    · omega
    · rw [hfd h]
  · have hroom := hroom2 (by
      rintro ⟨i, rr', hi⟩
      cases hi with
      | mk _ hs _ => exact hs0 ⟨_, hs⟩)
    obtain ⟨s, heap1, hs, cell, hint, hsmall, hsr⟩ :=
      s1_spec_exists_pair (s1_subject hp hnodes hwf hwe hroom1 hfr)
    rw [hs]
    simp only [bind_ok]
    have hwf1 := hint.2.1
    have hext := hint.1
    have hsm1 := s1_small_of_interned hsm hint hsmall
    have hl1 := hint.2.2.2.1
    obtain ⟨id, heap2, hi, hext2, hwf2, hl2, hsm2, hsrc, -⟩ :=
      kr_intern_source (c := c) (Φ := Φ) hwf1 hwe hsm1 (by omega) hsr
        (Lists.reqMono hext hreq)
    show eval.heap.Heap.intern _ (eval.heap.Cell.Source s req) ⦃ _ _ => _ ⦄
    rw [hi]
    simp only [spec_ok]
    refine ⟨hext.trans hext2, hwf2, by omega, hsm2, hsrc, fun h => absurd h hs0, fun h => ?_⟩
    obtain ⟨i, hiS⟩ := h
    cases hiS with
    | mk _ hs' _ => exact absurd ⟨_, hs'⟩ hs0

end Lemma.Proofs
