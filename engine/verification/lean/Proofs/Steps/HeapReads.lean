module
public import Specification.Link.Steps
public import Proofs.Math.NaturalsMachine
public import Proofs.Math.RationalsMake
public import Proofs.Heap.Draft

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

open HeapSpec Lemma.Ir.Execution

theorem read_draft {heap : eval.heap.Heap} {x : eval.heap.Number}
    {r : math.rationals.Rational} (h : NumberRep heap x r) :
    eval.heap.number_view heap x = ok (numDraft r) :=
  (number_view_eq_ok_iff ..).mpr ((numberRep_iff ..).mp h)

/-- The two large magnitudes are read in storage order, with a separate
decision for each allocation. Small values require neither copy. -/
theorem rational_read (heap : eval.heap.Heap) {x : eval.heap.Number}
    {r : math.rationals.Rational} (h : NumberRep heap x r) :
    LimbResult (fun slot s => eval.heap.Heap.try_rational slot heap x s) r (rationalWrites r) := by
  have view := read_draft h
  cases r with
  | Small s =>
    intro M trace slot state prior fresh live
    simp [eval.heap.Heap.try_rational,view,numDraft,rationalWrites]
    exact CopyTrace.done _ live
  | Large p =>
    intro M trace slot state prior fresh live
    rw [rationalWrites,Execution.magnitudeCopy,← List.append_assoc]
    simp only [eval.heap.Heap.try_rational,view,numDraft,bind_ok]
    apply (copy_checked p.numerator fresh live).thenCall
    · intro t call here
      simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      apply (copy_checked p.denominator fresh here).map
      · intro u success
        simp only [success,bind_ok,uncurry]
      · intro u reason failure
        simp [failure,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · intro t reason failure
      simp [failure,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

theorem rational_checked (heap : eval.heap.Heap) {x : eval.heap.Number}
    {r : math.rationals.Rational} (h : NumberRep heap x r) (valid : Rational.Valid r) :
    ∃ events, ArithmeticCall (fun slot s => eval.heap.Heap.try_rational slot heap x s) r events := by
  exact ⟨_,wider_limbs (by decide) (rational_writes valid).1, rational_read heap h⟩

/-- Every stored number, including a number not used as a comparison operand,
can be read in its original representation. -/
theorem rational_spec (heap : eval.heap.Heap) {x : eval.heap.Number}
    {r : math.rationals.Rational} (h : NumberRep heap x r) :
    eval.heap.Heap.rational heap x ⦃ q => q = r ⦄ := by
  have view := read_draft h
  cases r with
  | Small s =>
    simp [eval.heap.Heap.rational,eval.heap.Heap.try_rational,view,numDraft]
  | Large p =>
    have a := LimbCall.direct (copy_checked p.numerator)
    have b := LimbCall.direct (copy_checked p.denominator)
    simp [eval.heap.Heap.rational,eval.heap.Heap.try_rational,view,numDraft,a,b,
      core.result.Result.Insts.CoreOpsTry.branch,uncurry]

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

end Lemma.Link
