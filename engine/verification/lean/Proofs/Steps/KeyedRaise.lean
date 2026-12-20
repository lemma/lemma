module
public import Proofs.Steps.StepRaise
public import Proofs.Steps.PureSources
public import Proofs.Steps.PureOutcomes
public import Proofs.Steps.GivenCopy
public import Proofs.Steps.KeyedParts

/-! `source`, `raise_all` and `raise` of `engine/src/core/eval/outcomes.rs`. The subject of a
violation is the same cell for every requirement raised in a frame, so `raise_all` of `n`
requirements adds the subject once and one source for each requirement. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Link.Lists Lemma.Link.HeapSpec

namespace Lemma.Proofs

open Lemma.Ir

/-- `copy_req` copies the requirement. -/
theorem kr_copy_req (r : eval.heap.Requirement) : eval.copies.copy_req r = ok r := by
  unfold eval.copies.copy_req
  cases r <;> simp [copy_ty_ok, copy_ids_ok, rational_clone_eq]

/-- A cell interned at an id that the heap had before: the heap is unchanged. -/
theorem kr_interned_old {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {d : eval.heap.Draft} {id : Usize} (hwf : WfHeap nodes heap)
    (hint : S1Interned nodes heap d id heap') (hi : id.val < heap.cells.val.length) :
    heap' = heap := by
  obtain ⟨hext, -, ⟨cell, hget, hview⟩, -, hcases, hfound⟩ := hint
  have hcell : heap.cells.val[id.val]? = some cell := by
    rcases hcases with h | ⟨c', h, -⟩
    · rw [h] at hget; exact hget
    · rw [h, List.getElem?_append_left hi] at hget; exact hget
  obtain ⟨d', hd'⟩ := IndexAgrees.view hwf.2.2.2.2.2.2.2.2.2.2.2.2.1 hcell
  have he := HeapSpec.view_extend hext hd'
  rw [hview, ok.injEq] at he
  subst he
  exact hfound ⟨id.val, cell, hcell, hd'⟩

/-- `subject` of a subject that the heap has: the heap is unchanged. -/
theorem kr_subject_found {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {nodes : List ir.program.Node} (hp : ProgramRep ctx.program c.prog)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hnodes : nodes = ctx.program.exprs.nodes.val)
    (hwf : WfHeap nodes heap) (hwe : WfExprs nodes)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) {frame : Usize} {Φ : Frame}
    (hfr : FrameRep nodes heap frame.val Φ)
    (hs0 : ∃ s0, SubjectRep nodes heap s0 (c.subject Φ)) :
    eval.outcomes.subject ctx heap frame ⦃ s heap' =>
      heap' = heap ∧ SubjectRep nodes heap s.val (c.subject Φ) ⦄ := by
  obtain ⟨s, heap1, hs, d, hint, -, hsr⟩ :=
    s1_spec_exists_pair (s1_subject hp hT hnodes hwf hwe hroom hfr)
  rw [hs]
  obtain ⟨s0, hs0⟩ := hs0
  have hss : s.val = s0 :=
    hint.2.1.2.2.2.2.2.2.2.1 _ _ _ hsr (Lemma.Link.HeapSpec.heapExtends_subject hint.1 hs0)
  have hh : heap1 = heap :=
    kr_interned_old hwf hint (by rw [hss]; exact Lemma.Link.SubjectRep.lt hs0)
  subst hh
  simp only [spec_ok, uncurry']
  exact ⟨trivial, hsr⟩

/-- The source of a requirement whose subject is a cell: its draft, and the source cell that
follows the subject; a source that the heap has is found. -/
theorem kr_intern_source {nodes : List ir.program.Node}
    {heap1 : eval.heap.Heap} {c : Ctx} {Φ : Frame} (hwf1 : WfHeap nodes heap1)
    (hsm1 : CellsSmall heap1)
    (hroom : heap1.cells.val.length + 2 ≤ Usize.max) {s : Usize} {req : eval.heap.Requirement}
    {rr : Requirement} (hsr : SubjectRep nodes heap1 s.val (c.subject Φ))
    (hreq : Lists.RequirementRep nodes heap1 req rr) (hrs : ReqSmall rr) :
    ∃ rd id heap2, eval.heap.req_draft req = ok rd ∧
      eval.heap.Heap.intern heap1 (.Source s rd) = ok (id, heap2) ∧
      HeapExtends heap1 heap2 ∧ WfHeap nodes heap2 ∧
      heap2.cells.val.length ≤ heap1.cells.val.length + 1 ∧ CellsSmall heap2 ∧
      SourceRep nodes heap2 id.val ⟨c.subject Φ, rr⟩ ∧
      ((∃ i, SourceRep nodes heap1 i ⟨c.subject Φ, rr⟩) → heap2 = heap1) := by
  obtain ⟨rd, hrd, -, hrdp, hrdv, hrdk⟩ := s1_req_draft hreq
  obtain ⟨id, heap2, hi, hint2⟩ := s1_intern hwf1 (.Source s rd) (fun h => False.elim h)
    (by
      intro x hx
      simp only [draftParts, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Lemma.Link.SubjectRep.lt hsr
      · exact hrdp x hx)
    (hrdv s) trivial (hrdk s) hroom
  obtain ⟨cl, hc, hcv⟩ := hint2.2.2.1
  obtain ⟨rd2, hrd2, hrdr2, -⟩ := s1_req_draft (s1_requirementMono hint2.1 hreq)
  simp only [hrd, ok.injEq] at hrd2
  subst hrd2
  have hsrc : SourceRep nodes heap2 id.val ⟨c.subject Φ, rr⟩ :=
    (sourceRep_iff_view hc hcv).mpr ⟨Lemma.Link.HeapSpec.heapExtends_subject hint2.1 hsr, hrdr2⟩
  refine ⟨rd, id, heap2, hrd, hi, hint2.1, hint2.2.1, hint2.2.2.2.1,
    s1_small_of_interned hsm1 hint2 (s1_req_draft_small hrdr2 hrs), hsrc, ?_⟩
  rintro ⟨i, hiS⟩
  have hilt : i < heap1.cells.val.length := by
    cases hiS with
    | mk h _ _ => exact (List.getElem?_eq_some_iff.mp h).1
  have hid : id.val = i :=
    hint2.2.1.2.2.2.2.2.2.2.2.1 _ _ _ hsrc (Lemma.Link.HeapSpec.heapExtends_source hint2.1 hiS)
  exact kr_interned_old hwf1 hint2 (by rw [hid]; exact hilt)

/-- `source`: the source of a requirement raised in a frame: at most two new cells (the subject
and the source), one when the heap has the subject, none when it has the source. -/
theorem kr_source_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {nodes : List ir.program.Node} (hp : ProgramRep ctx.program c.prog)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hnodes : nodes = ctx.program.exprs.nodes.val) {Φ : Frame}
    (hwf : WfHeap nodes heap) (hwe : WfExprs nodes)
    (hroom1 : heap.cells.val.length + 2 ≤ Usize.max)
    (hroom2 : (¬ ∃ i, ∃ rr' : Requirement, SourceRep nodes heap i ⟨c.subject Φ, rr'⟩) →
      heap.cells.val.length + 3 ≤ Usize.max)
    (hsm : CellsSmall heap) {frame : Usize}
    (hfr : FrameRep nodes heap frame.val Φ) {req : eval.heap.Requirement}
    {rr : Requirement} (hreq : Lists.RequirementRep nodes heap req rr) (hrs : ReqSmall rr) :
    eval.outcomes.source ctx heap frame req ⦃ id heap' =>
      HeapExtends heap heap' ∧ WfHeap nodes heap' ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 2 ∧ CellsSmall heap' ∧
      SourceRep nodes heap' id.val ⟨c.subject Φ, rr⟩ ∧
      ((∃ s0, SubjectRep nodes heap s0 (c.subject Φ)) →
        heap'.cells.val.length ≤ heap.cells.val.length + 1) ∧
      ((∃ i, SourceRep nodes heap i ⟨c.subject Φ, rr⟩) →
        heap'.cells.val.length ≤ heap.cells.val.length) ⦄ := by
  unfold eval.outcomes.source
  by_cases hs0 : ∃ s0, SubjectRep nodes heap s0 (c.subject Φ)
  · obtain ⟨s, heap1, hs, hh, hsr⟩ := s1_spec_exists_pair
      (kr_subject_found hp hT hnodes hwf hwe hroom1 hfr hs0)
    rw [hs]
    simp only [bind_ok]
    subst hh
    obtain ⟨rd, id, heap2, hrd, hi, hext, hwf2, hl, hsm2, hsrc, hfd⟩ :=
      kr_intern_source (c := c) (Φ := Φ) hwf hsm hroom1 hsr hreq hrs
    simp only [hrd, bind_ok]
    show eval.heap.Heap.intern _ (eval.heap.Draft.Source s rd) ⦃ _ _ => _ ⦄
    rw [hi]
    simp only [spec_ok, uncurry']
    refine ⟨hext, hwf2, ?_, hsm2, hsrc, fun _ => hl, fun h => ?_⟩
    · omega
    · rw [hfd h]
  · have hroom := hroom2 (by
      rintro ⟨i, rr', hi⟩
      cases hi with
      | mk _ hs _ => exact hs0 ⟨_, hs⟩)
    obtain ⟨s, heap1, hs, d, hint, hsmall, hsr⟩ :=
      s1_spec_exists_pair (s1_subject hp hT hnodes hwf hwe hroom1 hfr)
    rw [hs]
    simp only [bind_ok]
    have hext := hint.1
    have hsm1 := s1_small_of_interned hsm hint hsmall
    have hl1 := hint.2.2.2.1
    obtain ⟨rd, id, heap2, hrd, hi, hext2, hwf2, hl2, hsm2, hsrc, -⟩ :=
      kr_intern_source (c := c) (Φ := Φ) hint.2.1 hsm1 (by omega) hsr
        (s1_requirementMono hext hreq) hrs
    simp only [hrd, bind_ok]
    show eval.heap.Heap.intern _ (eval.heap.Draft.Source s rd) ⦃ _ _ => _ ⦄
    rw [hi]
    simp only [spec_ok, uncurry']
    refine ⟨HeapSpec.heapExtends_trans hext hext2, hwf2, by omega, hsm2, hsrc,
      fun h => absurd h hs0, fun h => ?_⟩
    obtain ⟨i, hiS⟩ := h
    cases hiS with
    | mk _ hs' _ => exact absurd ⟨_, hs'⟩ hs0

end Lemma.Proofs
