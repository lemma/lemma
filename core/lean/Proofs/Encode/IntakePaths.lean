module
public import Proofs.Encode.IntakeCtx

/-! `path_segments` and `path_of_prefix` (`core/src/eval/cells.rs`) against `PathRep`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-- The cell `i` of a well formed heap that stands for the empty key is the cell 0. -/
theorem pathRep_nil_zero {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (hw : WfHeap nodes cells) {i : Nat} (h : PathRep cells i []) : i = 0 := by
  have h0 : PathRep cells 0 [] := PathRep.nil hw.1
  exact hw.2.2.1 i 0 [] h h0

theorem pathRep_zero {cells : List eval.heap.Cell} (h0 : cells[0]? = some .PathEnd) {k : Key}
    (h : PathRep cells 0 k) : k = [] := by
  cases h with
  | nil _ => rfl
  | push hc _ _ => rw [h0] at hc; cases hc

theorem path_loop1_spec (back forward : alloc.vec.Vec eval.heap.Seg) (i : Usize)
    (hi : i.val ≤ back.val.length) (hf : forward.val = (back.val.drop i.val).reverse)
    (hb : back.val.length < Usize.max) :
    eval.cells.path_segments_loop1 back forward i ⦃ r => r.val = back.val.reverse ⦄ := by
  unfold eval.cells.path_segments_loop1
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.heap.Seg × Usize) => q.2.val)
    (inv := fun q => q.2.val ≤ back.val.length ∧ q.1.val = (back.val.drop q.2.val).reverse)
  · rintro ⟨fw, j⟩ ⟨hj, hfw⟩
    simp only at hj hfw ⊢
    unfold eval.cells.path_segments_loop1.body
    by_cases hc : j > 0#usize
    · have hj0 : 0 < j.val := by simpa using hc
      simp only [hc, ↓reduceIte]
      step as ⟨j1, hj1⟩
      step as ⟨s, hs⟩
      have hl : fw.val.length < Usize.max := by
        rw [hfw]; simp; omega
      step as ⟨fw1, hfw1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hfw1, hfw, hj1, hs]
      have : back.val.drop (j.val - 1) = back.val[j.val - 1] :: back.val.drop j.val := by
        rw [List.drop_eq_getElem_cons (by omega)]
        have : j.val - 1 + 1 = j.val := by omega
        rw [this]
      rw [this]; simp [hj1]
    · simp only [hc, ↓reduceIte, spec_ok]
      have : j.val = 0 := by scalar_tac
      rw [hfw, this]; simp
  · exact ⟨hi, hf⟩

theorem pathRep_lt {cells : List eval.heap.Cell} {i : Nat} {k : Key} (h : PathRep cells i k) :
    i < cells.length := by
  cases h with
  | nil hn => exact (List.getElem?_eq_some_iff.mp hn).1
  | push hn _ _ => exact (List.getElem?_eq_some_iff.mp hn).1

theorem path_loop0_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (hw : WfHeap nodes heap.cells.val) (path : Usize) (k : Key)
    (hp : PathRep heap.cells.val path.val k) :
    eval.cells.path_segments_loop0 heap (alloc.vec.Vec.new eval.heap.Seg) path ⦃ r =>
      List.Forall₂ SegRep r.val.reverse k ∧ r.val.length ≤ path.val ⦄ := by
  unfold eval.cells.path_segments_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.heap.Seg × Usize) => q.2.val)
    (inv := fun q => ∃ kc suffix, PathRep heap.cells.val q.2.val kc ∧ k = kc ++ suffix ∧
      List.Forall₂ SegRep q.1.val.reverse suffix ∧ q.1.val.length + q.2.val ≤ path.val)
  · rintro ⟨bk, cur⟩ ⟨kc, suffix, hkc, hk, hsuf, hlen⟩
    simp only at hkc hk hsuf hlen ⊢
    unfold eval.cells.path_segments_loop0.body
    by_cases hc : cur != 0#usize
    · simp only [hc, ↓reduceIte]
      have hne : cur.val ≠ 0 := by
        intro h0; apply (by simpa using hc : cur ≠ 0#usize); exact UScalar.eq_of_val_eq (by simpa using h0)
      cases hkc with
      | nil hn => exact absurd (pathRep_nil_zero hw (PathRep.nil hn)) hne
      | @push i p s kp g hcell hpp hs =>
        have hlt : cur.val < heap.cells.val.length := (List.getElem?_eq_some_iff.mp hcell).1
        step as ⟨c, hcv⟩
        have hc' : c = eval.heap.Cell.PathPush p s := by
          rw [List.getElem?_eq_getElem hlt] at hcell
          rw [hcv]; exact Option.some.inj hcell
        subst hc'
        simp only []
        have hbl : bk.val.length < Usize.max := by
          have := heap.cells.property
          have := pathRep_lt hp
          omega
        step as ⟨b1, hb1⟩
        have hpl : p.val < cur.val := hw.2.1 cur.val _ hcell p.val (by simp [cellParts])
        refine ⟨⟨kp, g :: suffix, hpp, ?_, ?_, ?_⟩, hpl⟩
        · simp [hk]
        · rw [hb1]; simp; exact ⟨hs, hsuf⟩
        · rw [hb1]; simp; omega
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, spec_ok]
      have h0 : cur.val = 0 := by simpa using hc
      rw [h0] at hkc
      have := pathRep_zero hw.1 hkc
      subst this
      simp only [List.nil_append] at hk
      subst hk
      exact ⟨hsuf, by omega⟩
  · exact ⟨k, [], hp, by simp, by simp, by simp⟩

theorem path_segments_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (hw : WfHeap nodes heap.cells.val) (path : Usize) (k : Key)
    (hp : PathRep heap.cells.val path.val k) :
    eval.cells.path_segments heap path ⦃ r => List.Forall₂ SegRep r.val k ∧
      r.val.length ≤ path.val ⦄ := by
  unfold eval.cells.path_segments
  refine spec_bind (path_loop0_spec heap hw path k hp) ?_
  intro back ⟨hb, hl⟩
  have hlt := pathRep_lt hp
  have hbl : back.val.length < Usize.max := by
    have := heap.cells.property; omega
  have h1 := path_loop1_spec back (alloc.vec.Vec.new eval.heap.Seg) (alloc.vec.Vec.len back)
    (by simp [alloc.vec.Vec.len]) (by simp [alloc.vec.Vec.new, alloc.vec.Vec.len]) hbl
  refine spec_mono h1 ?_
  intro r hr
  rw [hr]
  exact ⟨hb, by simpa using hl⟩

end Lemma.Link.Encode
