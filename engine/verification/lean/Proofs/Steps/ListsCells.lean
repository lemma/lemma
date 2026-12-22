module
public import Proofs.Steps.ListsFrame
public import Specification.Link.Steps
public import Proofs.Math.Link
public import Proofs.Steps.HeapReads
public import Proofs.CommonRust
public import Proofs.Steps.KeyedBasics

/-! The small functions of `engine/src/core/eval/cells.rs` and `copies.rs` that the list rules
use: `copy_ids`, `copy_dimension`, `zero_of`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.Lists

open Lemma.Ir


theorem copy_dimension_spec (d : Slice (Usize × I64)) :
    eval.copies.copy_dimension d ⦃ r => r.val = d.val ⦄ := by
  unfold eval.copies.copy_dimension
  exact Lemma.Link.HeapSpec.copy_dimension_loop_spec d _ 0#usize (by simp) (by simp)

theorem zero_of_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap) (ty : ir.syntax.Elem)
    (T : Elem) (hwf : WfHeap nodes heap) (hlen : heap.cells.val.length + 2 ≤ Usize.max)
    (hT : ElemRep ty T) :
    eval.lists.zero_of plan.occurrences.Direct.Insts.Lemma_irEvalCellsOperandBuffer
      heap ty () ⦃ r => ∃ o, r.1 = .Ok o ∧ Grew nodes heap r.2.1 1 ∧
      match o, zeroOf T with
      | none, none => True
      | some v, some x => ValueRep nodes r.2.1 v.val x
      | _, _ => False ⦄ := by
  obtain ⟨z, hz, hzv, hzq⟩ := rationals_zero_ok
  have hg0 : Grew nodes heap heap 1 := (Grew.refl hwf).mono (by omega)
  cases ty <;> cases T <;> simp only [ElemRep] at hT
  case Boolean.boolean =>
    simp only [eval.lists.zero_of, spec_ok]; exact ⟨_,rfl,hg0,by simp [zeroOf]⟩
  case Text.text =>
    simp only [eval.lists.zero_of, spec_ok]; exact ⟨_,rfl,hg0,by simp [zeroOf]⟩
  case Range.range =>
    simp only [eval.lists.zero_of, spec_ok]; exact ⟨_,rfl,hg0,by simp [zeroOf]⟩
  case Inst.inst =>
    simp only [eval.lists.zero_of, spec_ok]; exact ⟨_,rfl,hg0,by simp [zeroOf]⟩
  case Row.row =>
    simp only [eval.lists.zero_of, spec_ok]; exact ⟨_,rfl,hg0,by simp [zeroOf]⟩
  case Number.number =>
    have hn := value_num_spec heap z 0 hwf hlen hzv hzq
    unfold eval.cells.value_num at hn
    rw [number_draft_eq, Std.bind_ok] at hn
    simp only [eval.lists.zero_of, hz, Std.bind_ok, number_draft_eq,
        plan.occurrences.Direct.Insts.Lemma_irEvalCellsOperandBuffer.number,
        Std.bind_assoc,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    step with hn as ⟨i, hg, hv⟩
    exact ⟨_,rfl,hg,by simpa [zeroOf] using hv⟩
  case Measure.measure m n =>
    cases m <;> cases n <;> simp only [MeasRep] at hT
    case Ratio.ratio =>
      have hn := amount_spec heap z .Ratio 0 .ratio hwf hlen hzv hzq trivial
      simp only [eval.lists.zero_of, hz, Std.bind_ok, number_draft_eq,
        plan.occurrences.Direct.Insts.Lemma_irEvalUnitsAmountBuffer.amount,
        Std.bind_assoc,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      step with hn as ⟨i, hg, hv⟩
      exact ⟨_,rfl,hg,by simpa [zeroOf] using hv⟩
    case Dimension.dimension v d =>
      simp only [eval.lists.zero_of, hz, Std.bind_ok, number_draft_eq,
        plan.occurrences.Direct.Insts.Lemma_irEvalUnitsAmountBuffer.amount,
        Std.bind_assoc,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      have hn := amount_spec heap z (.Dimension (alloc.vec.Vec.deref v)) 0 (.dimension d) hwf hlen
        hzv hzq (by
          simp only [MeasDraftRep, DimRep] at hT ⊢
          rw [deref_val]; exact hT)
      step with hn as ⟨i, hg, hv⟩
      exact ⟨_,rfl,hg,by simpa [zeroOf] using hv⟩


end Lemma.Link.Lists
