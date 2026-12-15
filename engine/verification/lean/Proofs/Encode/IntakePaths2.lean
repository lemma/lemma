module
public import Proofs.Encode.IntakePaths
public import Proofs.Heap.Intern
public import Proofs.Heap.Parts

/-! `path_push` and `path_of_prefix`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.Encode

open Lemma.Ir

/-- `path_push`: the key with one more part, interned. -/
theorem path_push_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (hw : WfHeap nodes heap) (hwe : WfExprs nodes) (p : Usize) (s : eval.heap.Seg)
    (kp : Key) (g : Segment) (hp : PathRep heap p.val kp) (hs : SegRep s g)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) :
    eval.cells.path_push heap p s ⦃ r => HeapExtends heap r.2 ∧ WfHeap nodes r.2 ∧
      PathRep r.2 r.1.val (kp ++ [g]) ∧
      r.2.cells.val.length ≤ heap.cells.val.length + 1 ⦄ := by
  unfold eval.cells.path_push
  have hplt := pathRep_lt hp
  obtain ⟨id, heap', hint, hext, hwf', hlen, ⟨c, hc, hv⟩, -, -⟩ := heap_intern_spec heap
    (eval.heap.Draft.PathPush p s) hw (fun _ => hwe) hroom trivial (by simpa [draftParts] using hplt) trivial
    trivial
  rw [hint, spec_ok]
  exact ⟨hext, hwf', (pathRep_iff_view hc hv).mpr ⟨kp, g, rfl, heapExtends_path hext hp, hs⟩,
    hlen⟩

theorem path_of_prefix_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (hw : WfHeap nodes heap) (hwe : WfExprs nodes) (segs : Slice eval.heap.Seg)
    (k : Key) (hs : List.Forall₂ SegRep segs.val k) (count : Usize)
    (hc : count.val ≤ segs.val.length)
    (hroom : heap.cells.val.length + count.val < Usize.max) :
    eval.cells.path_of_prefix heap segs count ⦃ r => HeapExtends heap r.2 ∧
      WfHeap nodes r.2 ∧ PathRep r.2 r.1.val (k.take count.val) ∧
      r.2.cells.val.length ≤ heap.cells.val.length + count.val ⦄ := by
  unfold eval.cells.path_of_prefix eval.cells.path_of_prefix_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × Usize × Usize) => count.val - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ count.val ∧ HeapExtends heap q.1 ∧ WfHeap nodes q.1 ∧
      PathRep q.1 q.2.1.val (k.take q.2.2.val) ∧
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
      refine ⟨by omega, heapExtends_trans hext hext2, hw2, ?_, by omega, by omega⟩
      rw [hi1, List.take_add_one, List.getElem?_eq_getElem hik]
      simpa using hp2
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = count.val := by
        have : ¬ i.val < count.val := by simpa using hlt
        omega
      rw [this] at hp1 hl1
      exact ⟨hext, hw1, hp1, hl1⟩
  · exact ⟨by simp, heapExtends_refl heap, hw, by simpa using PathRep.nil hw.1, by simp⟩

end Lemma.Link.Encode
