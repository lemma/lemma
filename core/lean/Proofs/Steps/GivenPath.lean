module
public import Proofs.Steps.GivenAt

/-! Package S2: `path_segments`, the parts of the key of a path. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The cell 0 is the empty key and no other. -/
theorem gv_path_zero {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (hw : WfHeap nodes cells) {i : Nat} {k : Key} (h : PathRep cells i k) (hi : i = 0) : k = [] := by
  subst hi
  cases h with
  | nil _ => rfl
  | push hc _ _ => rw [hw.1] at hc; simp at hc

theorem gv_path_nonzero {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (hw : WfHeap nodes cells) {i : Nat} {k : Key} (h : PathRep cells i k) (hi : i ≠ 0) :
    ∃ (p : Usize) (s : eval.heap.Seg) (k' : Key) (g : Segment),
      cells[i]? = some (.PathPush p s) ∧ PathRep cells p.val k' ∧ SegRep s g ∧ k = k' ++ [g] := by
  cases h with
  | nil hc =>
    exfalso
    exact hi (hw.2.2.1 _ _ _ (.nil hc) (.nil hw.1))
  | @push i p s k' g hc hp hs => exact ⟨p, s, k', g, hc, hp, hs, rfl⟩

theorem gv_segments_loop0 {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (hw : WfHeap nodes heap.cells.val) (k : Key) (q : Usize)
    (back : alloc.vec.Vec eval.heap.Seg) (current : Usize) (kc gs : Key)
    (hc : PathRep heap.cells.val current.val kc) (hk : k = kc ++ gs)
    (hb : List.Forall₂ SegRep back.val.reverse gs) (hbound : back.val.length + current.val ≤ q.val)
    (hq : q.val < heap.cells.val.length) :
    eval.cells.path_segments_loop0 heap back current ⦃ r => List.Forall₂ SegRep r.val.reverse k ⦄ := by
  unfold eval.cells.path_segments_loop0 eval.cells.path_segments_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (st : alloc.vec.Vec eval.heap.Seg × Usize) => st.2.val)
    (inv := fun st => ∃ kc gs, PathRep heap.cells.val st.2.val kc ∧ k = kc ++ gs ∧
      List.Forall₂ SegRep st.1.val.reverse gs ∧ st.1.val.length + st.2.val ≤ q.val)
  · rintro ⟨bk, cur⟩ ⟨kc, gs, hc, hk, hb, hbound⟩
    simp only at hc hb hbound ⊢
    by_cases h0 : cur = 0#usize
    · subst h0
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, spec_ok]
      have := gv_path_zero hw hc rfl
      subst this
      simpa [hk] using hb
    · have hne : ¬ cur = 0#usize := h0
      have hbne : (cur != 0#usize) = true := by simp [hne]
      simp only [hbne, ↓reduceIte]
      have hcur : cur.val ≠ 0 := by intro h; exact h0 (UScalar.eq_of_val_eq h)
      obtain ⟨p, s, k', g, hcell, hp, hs, hkc⟩ := gv_path_nonzero hw hc hcur
      rw [gv_index_ok hcell]
      simp only [bind_ok]
      have hbelow := hw.2.1 _ _ hcell p.val (by simp [cellParts])
      have hpush : bk.val.length < Usize.max := by
        have := hq
        have := heap.cells.property
        omega
      step as ⟨back1, hback1⟩
      refine ⟨⟨k', g :: gs, hp, ?_, ?_, ?_⟩, by omega⟩
      · rw [hk, hkc]; simp
      · rw [hback1]; simpa using List.Forall₂.cons hs hb
      · rw [hback1]; simp; omega
  · exact ⟨kc, gs, hc, hk, hb, hbound⟩

theorem gv_segments_loop1 (back forward : alloc.vec.Vec eval.heap.Seg) (i : Usize)
    (hi : i.val ≤ back.val.length) (hf : forward.val = (back.val.drop i.val).reverse) :
    eval.cells.path_segments_loop1 back forward i ⦃ r => r.val = back.val.reverse ⦄ := by
  unfold eval.cells.path_segments_loop1 eval.cells.path_segments_loop1.body
  apply loop.spec_decr_nat
    (measure := fun (st : alloc.vec.Vec eval.heap.Seg × Usize) => st.2.val)
    (inv := fun st => st.2.val ≤ back.val.length ∧ st.1.val = (back.val.drop st.2.val).reverse)
  · rintro ⟨fw, j⟩ ⟨hj, hfw⟩
    simp only at hj hfw ⊢
    by_cases h0 : j.val = 0
    · have : ¬ j > 0#usize := by
        intro h; have := h; scalar_tac
      simp only [this, ↓reduceIte, spec_ok]
      rw [hfw, h0]; simp
    · have hgt : j > 0#usize := by scalar_tac
      simp only [hgt, ↓reduceIte]
      step as ⟨j1, hj1⟩
      have hlt : j1.val < back.val.length := by omega
      have hx : back.val[j1.val]? = some back.val[j1.val] := List.getElem?_eq_getElem hlt
      have hxx : back.index_usize j1 = ok back.val[j1.val] := by
        simp [alloc.vec.Vec.index_usize, hx]
      rw [hxx]
      simp only [bind_ok]
      have hpush : fw.val.length < Usize.max := by
        have := back.property
        rw [hfw]; simp; omega
      step as ⟨fw1, hfw1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hfw1, hfw]
      have hd := List.drop_eq_getElem_cons hlt
      rw [show j1.val + 1 = j.val by omega] at hd
      rw [hd]; simp
  · exact ⟨hi, hf⟩

/-- `path_segments`: the parts of the key of a path. -/
theorem gvPathSegments_proof : GvPathSegments := by
  intro nodes heap q k hw hq
  unfold eval.cells.path_segments
  have hqlt := Lists.path_lt hq
  have h0 := gv_segments_loop0 heap hw k q (alloc.vec.Vec.new eval.heap.Seg) q k [] hq (by simp)
    (by simp [alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.new]) hqlt
  step with h0 as ⟨back, hback⟩
  have h1 := gv_segments_loop1 back (alloc.vec.Vec.new eval.heap.Seg) (alloc.vec.Vec.len back)
    (by simp [alloc.vec.Vec.len]) (by simp [alloc.vec.Vec.len, alloc.vec.Vec.new])
  step with h1 as ⟨fw, hfw⟩
  rw [hfw]
  exact hback

end Lemma.Link
