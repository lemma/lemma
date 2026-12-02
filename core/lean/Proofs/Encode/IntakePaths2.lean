module
public import Proofs.Encode.IntakePaths
public import Proofs.Heap.Intern
public import Proofs.Heap.Parts

/-! `path_push` and `path_of_prefix`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.Encode

open Lemma.Ir

open Classical in
/-- `path_push`: the key with one more part, interned. -/
theorem path_push_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (hw : WfHeap nodes heap.cells.val) (hwe : WfExprs nodes) (p : Usize) (s : eval.heap.Seg)
    (kp : Key) (g : Segment) (hp : PathRep heap.cells.val p.val kp) (hs : SegRep s g)
    (hlen : heap.cells.val.length < Usize.max) :
    eval.cells.path_push heap p s ⦃ r => HeapExtends heap r.2 ∧ WfHeap nodes r.2.cells.val ∧
      PathRep r.2.cells.val r.1.val (kp ++ [g]) ∧
      r.2.cells.val.length ≤ heap.cells.val.length + 1 ⦄ := by
  unfold eval.cells.path_push
  have hplt := pathRep_lt hp
  obtain ⟨id, heap', hint, hext, _, _, hwf', hreps⟩ := heap_intern_spec heap
    (eval.heap.Cell.PathPush p s) hw hwe (by simpa [cellParts] using hplt) (by simp [CellValid])
    (by simp [CellInRange]) hlen
  have hva := hw.2.2.2.2.2.2.2.2.2.1
  have hP : ∀ c ∈ heap.cells.val, eval.heap.same_cell c (eval.heap.Cell.PathPush p s) =
      ok (decide (c = eval.heap.Cell.PathPush p s)) := by
    intro c hc
    have := same_cell_spec c (eval.heap.Cell.PathPush p s)
      (hva _ _ (List.mem_iff_getElem?.mp hc).choose_spec) (by simp [CellValid])
    obtain ⟨b, hb, hq⟩ := spec_imp_exists this
    rw [hb]
    congr 1
    cases b <;> simp_all
  have hg := given_intern heap (eval.heap.Cell.PathPush p s) (fun c => decide (c = _)) hP hlen
  rw [hint] at hg ⊢
  simp only [spec_ok] at hg ⊢
  refine ⟨hext, hwf', ?_, ?_⟩
  · apply hreps.1
    refine PathRep.push (p := p) (s := s) (by simp) ?_ hs
    exact pathRep_mono (CellsMono.of_prefix (List.prefix_append _ _)) hp
  · rcases hg with ⟨_, rfl⟩ | ⟨_, _, hc⟩
    · omega
    · rw [hc]; simp

theorem path_of_prefix_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (hw : WfHeap nodes heap.cells.val) (hwe : WfExprs nodes) (segs : Slice eval.heap.Seg)
    (k : Key) (hs : List.Forall₂ SegRep segs.val k) (count : Usize)
    (hc : count.val ≤ segs.val.length)
    (hroom : heap.cells.val.length + count.val < Usize.max) :
    eval.cells.path_of_prefix heap segs count ⦃ r => HeapExtends heap r.2 ∧
      WfHeap nodes r.2.cells.val ∧ PathRep r.2.cells.val r.1.val (k.take count.val) ∧
      r.2.cells.val.length ≤ heap.cells.val.length + count.val ⦄ := by
  unfold eval.cells.path_of_prefix eval.cells.path_of_prefix_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × Usize × Usize) => count.val - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ count.val ∧ HeapExtends heap q.1 ∧ WfHeap nodes q.1.cells.val ∧
      PathRep q.1.cells.val q.2.1.val (k.take q.2.2.val) ∧
      q.1.cells.val.length ≤ heap.cells.val.length + q.2.2.val)
  · rintro ⟨h1, p1, i⟩ ⟨hi, hext, hw1, hp1, hl1⟩
    simp only at hi hext hw1 hp1 hl1 ⊢
    unfold eval.cells.path_of_prefix_loop.body
    by_cases hlt : i < count
    · have hlt' : i.val < count.val := by simpa using hlt
      simp only [hlt, ↓reduceIte]
      have hil : i.val < segs.val.length := by omega
      step as ⟨sg, hsg⟩
      have hseg := forall₂_getElem?' hs i.val
      have hik : i.val < k.length := by have := hs.length_eq; omega
      have hkl : k[i.val]? = some (k[i.val]'hik) := List.getElem?_eq_getElem hik
      have hsl : segs.val[i.val]? = some sg := by rw [List.getElem?_eq_getElem hil, hsg]
      rw [hsl, hkl] at hseg
      refine spec_bind (path_push_spec h1 hw1 hwe p1 sg (k.take i.val) _ hp1 hseg (by omega)) ?_
      rintro ⟨p2, h2⟩ ⟨hext2, hw2, hp2, hl2⟩
      step as ⟨i1, hi1⟩
      dsimp only at hext2 hw2 hp2 hl2
      refine ⟨by omega, List.IsPrefix.trans hext hext2, hw2, ?_, by omega, by omega⟩
      rw [hi1, List.take_add_one, List.getElem?_eq_getElem hik]
      simpa using hp2
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = count.val := by
        have : ¬ i.val < count.val := by simpa using hlt
        omega
      rw [this] at hp1 hl1
      exact ⟨hext, hw1, hp1, hl1⟩
  · exact ⟨by simp, List.prefix_refl _, hw, by simpa using PathRep.nil hw.1, by simp⟩

end Lemma.Link.Encode
