module
public import Proofs.Steps.StepRaise
public import Proofs.Steps.PureSources
public import Proofs.Steps.PureOutcomes
public import Proofs.Steps.GivenCopy
public import Proofs.Steps.KeyedParts

/-! A diagnostic for a repeated key reuses the original source cell. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Link.Lists Lemma.Link.HeapSpec

namespace Lemma.Proofs

open Lemma.Ir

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


end Lemma.Proofs
