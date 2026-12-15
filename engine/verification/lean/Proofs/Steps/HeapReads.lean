module
public import Specification.Link.Steps

/-! The readers of the arrays of the heap (`engine/src/core/eval/heap.rs`): `range_of` gives the elements
of a range (`spanOf`), and `Heap::rational` gives the representation of a number of a cell
(`NumberRep`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- `range_of`: the elements of a range that lies within a chunk. -/
theorem range_of_spec {α : Type} (chunks : Slice (alloc.vec.Vec α)) (s : eval.heap.Span)
    (h : SpanIn chunks.val s) :
    eval.heap.range_of chunks s ⦃ r => r.val = spanOf chunks.val s ⦄ := by
  obtain ⟨c, hc, hle⟩ := h
  have hi : s.chunk.val < chunks.val.length := (List.getElem?_eq_some_iff.mp hc).1
  have hcv : chunks.val[s.chunk.val] = c := (List.getElem?_eq_some_iff.mp hc).2
  have hmax : c.val.length ≤ Usize.max := c.property
  unfold eval.heap.range_of
  step as ⟨v, hv⟩
  have hvc : v = c := by rw [← hcv]; exact hv
  subst hvc
  step as ⟨e, he⟩
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeUsizeSlice.index]
  have hsv : v.slice.val = v.val := rfl
  have hcond : s.start ≤ e ∧ e ≤ (alloc.vec.Vec.slice v).length := by
    constructor
    · scalar_tac
    · show e.val ≤ v.slice.val.length
      rw [hsv]
      omega
  simp only [hcond, and_self, ↓reduceIte]
  simp only [spec_ok, Slice.from_val, spanOf, hc, List.slice, he, hsv]
  congr 1
  omega

/-- `range_of` on the chunks of an array of the heap. -/
theorem range_of_deref_spec {α : Type} (v : alloc.vec.Vec (alloc.vec.Vec α)) (s : eval.heap.Span)
    (h : SpanIn v.val s) :
    eval.heap.range_of (alloc.vec.Vec.deref v) s ⦃ r => r.val = spanOf v.val s ⦄ := by
  have hv : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  have := range_of_spec (alloc.vec.Vec.deref v) s (hv ▸ h)
  rw [hv] at this
  exact this

/-- The limbs of a large number, read one by one: the first `n` go to the numerator, the others to
the denominator. -/
theorem rational_loop_spec (n : Usize) (w : Slice U32) (num den : alloc.vec.Vec U32) (i : Usize)
    (hi : i.val ≤ w.val.length)
    (hnum : num.val = w.val.take (min i.val n.val))
    (hden : den.val = (w.val.take i.val).drop n.val) :
    eval.heap.Heap.rational_loop n w num den i ⦃ r =>
      r.1.val = w.val.take n.val ∧ r.2.val = w.val.drop n.val ⦄ := by
  unfold eval.heap.Heap.rational_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec U32 × alloc.vec.Vec U32 × Usize) => w.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ w.val.length ∧ q.1.val = w.val.take (min q.2.2.val n.val) ∧
      q.2.1.val = (w.val.take q.2.2.val).drop n.val)
  · rintro ⟨nu, de, j⟩ ⟨hj, hnu, hde⟩
    simp only at hj hnu hde ⊢
    unfold eval.heap.Heap.rational_loop.body
    have hwm : w.val.length ≤ Usize.max := w.property
    by_cases hlt : j < Slice.len w
    · simp only [hlt, ↓reduceIte]
      have hj' : j.val < w.val.length := by scalar_tac
      have hta : w.val.take (j.val + 1) = w.val.take j.val ++ [w.val[j.val]] := by
        rw [List.take_add_one]; simp [hj']
      by_cases hn : j < n
      · simp only [hn, ↓reduceIte]
        have hn' : j.val < n.val := by scalar_tac
        step as ⟨x, hx⟩
        have hnul : nu.val.length < Usize.max := by
          rw [hnu, List.length_take]; omega
        step with alloc.vec.Vec.push_spec nu x hnul as ⟨nu', hnu'⟩
        step as ⟨j', hj''⟩
        refine ⟨by omega, ?_, ?_, by omega⟩
        · rw [hnu', hnu, hj'', show min j.val n.val = j.val by omega,
            show min (j.val + 1) n.val = j.val + 1 by omega, hta, hx]
        · rw [hde, hj'', hta, List.drop_append, List.drop_eq_nil_of_le (by simp; omega)]
          simp
          omega
      · simp only [hn, ↓reduceIte]
        have hn' : n.val ≤ j.val := by scalar_tac
        step as ⟨x, hx⟩
        have hdel : de.val.length < Usize.max := by
          rw [hde, List.length_drop, List.length_take]; omega
        step with alloc.vec.Vec.push_spec de x hdel as ⟨de', hde'⟩
        step as ⟨j', hj''⟩
        refine ⟨by omega, ?_, ?_, by omega⟩
        · rw [hnu, hj'', show min j.val n.val = n.val by omega,
            show min (j.val + 1) n.val = n.val by omega]
        · rw [hde', hde, hj'', hta, List.drop_append_of_le_length (by simp; omega), hx]
    · simp only [hlt, ↓reduceIte]
      have hj' : j.val = w.val.length := by scalar_tac
      simp only [spec_ok]
      rw [hj'] at hnu hde
      rw [List.take_of_length_le (by omega)] at hde
      refine ⟨?_, hde⟩
      rw [hnu]
      rcases Nat.le_total n.val w.val.length with h | h
      · rw [Nat.min_eq_right h]
      · rw [Nat.min_eq_left h, List.take_of_length_le (by omega), List.take_of_length_le h]
  · exact ⟨hi, hnum, hden⟩

/-- `Heap::rational`: the representation that the number of a cell stands for. -/
theorem rational_spec (heap : eval.heap.Heap) {x : eval.heap.Number}
    {r : math.rationals.Rational} (h : NumberRep heap x r) :
    eval.heap.Heap.rational heap x ⦃ q => q = r ⦄ := by
  cases x with
  | Small s =>
    simp only [NumberRep] at h
    subst h
    simp [eval.heap.Heap.rational]
  | Large neg s n =>
    obtain ⟨p, rfl, hneg, hs, hn, hnum, hden⟩ := h
    unfold eval.heap.Heap.rational
    step with range_of_deref_spec heap.words s hs as ⟨w, hw⟩
    step with rational_loop_spec n w (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) 0#usize
      (by simp) (by simp [alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.new]) as ⟨n1, d1, hn1, hd1⟩
    obtain ⟨a, ⟨na⟩, ⟨da⟩⟩ := p
    simp only at hneg hnum hden ⊢
    subst hneg
    rw [(alloc.vec.Vec.eq_iff n1 na).mpr (by rw [hn1, hnum, hw]),
      (alloc.vec.Vec.eq_iff d1 da).mpr (by rw [hd1, hden, hw])]

/-- `Heap::words_of`: the words of a range that lies within a chunk. -/
theorem words_of_spec (heap : eval.heap.Heap) (s : eval.heap.Span) (h : SpanIn heap.words.val s) :
    eval.heap.Heap.words_of heap s ⦃ r => r.val = spanOf heap.words.val s ⦄ := by
  unfold eval.heap.Heap.words_of
  exact range_of_deref_spec heap.words s h

/-- `Heap::ids_of`: the ids of a range that lies within a chunk. -/
theorem ids_of_spec (heap : eval.heap.Heap) (s : eval.heap.Span) (h : SpanIn heap.ids.val s) :
    eval.heap.Heap.ids_of heap s ⦃ r => r.val = spanOf heap.ids.val s ⦄ := by
  unfold eval.heap.Heap.ids_of
  exact range_of_deref_spec heap.ids s h

/-- `Heap::rows_of`: the rows of a range that lies within a chunk. -/
theorem rows_of_spec (heap : eval.heap.Heap) (s : eval.heap.Span) (h : SpanIn heap.rows.val s) :
    eval.heap.Heap.rows_of heap s ⦃ r => r.val = spanOf heap.rows.val s ⦄ := by
  unfold eval.heap.Heap.rows_of
  exact range_of_deref_spec heap.rows s h

/-- `Heap::args_of`: the arguments of a range that lies within a chunk. -/
theorem args_of_spec (heap : eval.heap.Heap) (s : eval.heap.Span) (h : SpanIn heap.args.val s) :
    eval.heap.Heap.args_of heap s ⦃ r => r.val = spanOf heap.args.val s ⦄ := by
  unfold eval.heap.Heap.args_of
  exact range_of_deref_spec heap.args s h

end Lemma.Link
