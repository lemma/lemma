module
public import Proofs.Steps.ListsFrame
public import Proofs.Steps.SimpleBase
public import Proofs.Steps.HeapReads

/-! Package S3: the small functions of `engine/src/core/eval/cells.rs` and `copies.rs` that the list rules
use: `copy_ids`, `copy_dimension`, `zero_of`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.Lists

open Lemma.Ir


theorem copy_ids_spec (a : Slice Usize) :
    eval.copies.copy_ids a ⦃ r => r.val = a.val ⦄ := by
  unfold eval.copies.copy_ids
  exact s1_copy_ids_loop a (alloc.vec.Vec.new Usize) 0#usize (by simp) (by simp)

theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {l : List α} {t : List β} {a : α} {b : β}
    (h : List.Forall₂ R l t) (hab : R a b) : List.Forall₂ R (l ++ [a]) (t ++ [b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons hr _ ih => exact .cons hr ih

theorem copy_dimension_loop_spec (d : Slice (Usize × I64))
    (copy : alloc.vec.Vec (Usize × I64)) (i : Usize)
    (hi : i.val ≤ d.val.length) (h : copy.val = d.val.take i.val) :
    eval.copies.copy_dimension_loop d copy i ⦃ r => r.val = d.val ⦄ := by
  unfold eval.copies.copy_dimension_loop eval.copies.copy_dimension_loop.body
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec (Usize × I64) × Usize) => d.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ d.val.length ∧ q.1.val = d.val.take q.2.val)
  · rintro ⟨c, j⟩ ⟨hj, hc⟩
    simp only at hj hc ⊢
    split_ifs with hlt
    · have hlt' : j.val < d.val.length := by
        have := Slice.len_val d
        scalar_tac
      step as ⟨x, hx⟩
      step as ⟨c', hc'⟩
      step as ⟨j', hj'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hc', hc, hj']
      rw [List.take_add_one, List.getElem?_eq_getElem hlt', hx]
      simp
    · simp only [spec_ok]
      have : j.val = d.val.length := by
        have := Slice.len_val d
        scalar_tac
      rw [hc, this]; simp
  · exact ⟨hi, h⟩

theorem copy_dimension_spec (d : Slice (Usize × I64)) :
    eval.copies.copy_dimension d ⦃ r => r.val = d.val ⦄ := by
  unfold eval.copies.copy_dimension
  exact copy_dimension_loop_spec d _ 0#usize (by simp) (by simp)

theorem zero_of_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap) (ty : ir.syntax.Elem)
    (T : Elem) (hwf : WfHeap nodes heap) (hlen : heap.cells.val.length + 2 ≤ Usize.max)
    (hT : ElemRep ty T) :
    eval.lists.zero_of heap ty ⦃ r => Grew nodes heap r.2 1 ∧
      match r.1, zeroOf T with
      | none, none => True
      | some v, some x => ValueRep nodes r.2 v.val x
      | _, _ => False ⦄ := by
  obtain ⟨z, hz, hzv, hzq⟩ := rationals_zero_ok
  have hg0 : Grew nodes heap heap 1 := (Grew.refl hwf).mono (by omega)
  cases ty <;> cases T <;> simp only [ElemRep] at hT
  case Boolean.boolean =>
    simp only [eval.lists.zero_of, spec_ok]; exact ⟨hg0, by simp [zeroOf]⟩
  case Text.text =>
    simp only [eval.lists.zero_of, spec_ok]; exact ⟨hg0, by simp [zeroOf]⟩
  case Range.range =>
    simp only [eval.lists.zero_of, spec_ok]; exact ⟨hg0, by simp [zeroOf]⟩
  case Inst.inst =>
    simp only [eval.lists.zero_of, spec_ok]; exact ⟨hg0, by simp [zeroOf]⟩
  case Row.row =>
    simp only [eval.lists.zero_of, spec_ok]; exact ⟨hg0, by simp [zeroOf]⟩
  case Number.number =>
    have hn := value_num_spec heap z 0 hwf hlen hzv hzq
    unfold eval.cells.value_num at hn
    rw [number_draft_eq, Std.bind_ok] at hn
    simp only [eval.lists.zero_of, hz, Std.bind_ok, number_draft_eq]
    step with hn as ⟨i, h1, hg, hv⟩
    exact ⟨hg, by simpa [zeroOf] using hv⟩
  case Measure.measure m n =>
    cases m <;> cases n <;> simp only [MeasRep] at hT
    case Ratio.ratio =>
      have hn := amount_spec heap z .Ratio 0 .ratio hwf hlen hzv hzq trivial
      simp only [eval.lists.zero_of, hz, Std.bind_ok, number_draft_eq]
      step with hn as ⟨i, h1, hg, hv⟩
      exact ⟨hg, by simpa [zeroOf] using hv⟩
    case Dimension.dimension v d =>
      simp only [eval.lists.zero_of, hz, Std.bind_ok, number_draft_eq]
      have hn := amount_spec heap z (.Dimension (alloc.vec.Vec.deref v)) 0 (.dimension d) hwf hlen
        hzv hzq (by
          simp only [MeasDraftRep, DimRep] at hT ⊢
          rw [deref_val]; exact hT)
      step with hn as ⟨i, h1, hg, hv⟩
      exact ⟨hg, by simpa [zeroOf] using hv⟩


end Lemma.Link.Lists
