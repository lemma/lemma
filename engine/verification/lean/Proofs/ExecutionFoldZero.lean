module
public import Proofs.ExecutionFoldFinish

/-! Initialising a sum reserves only the representation of zero for
its result type. A failed initialisation leaves the heap intact. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution
open Lemma.eval PlanRoom Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {nodes : List ir.program.Node}
    {ty : ir.syntax.Elem} {T : Elem} {id : Usize}

theorem StrictHost.fold_zero (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (valid : WfHeap nodes h) (room : h.cells.val.length + 2 ≤ Usize.max)
    (rep : ElemRep ty T)
    (ordinary : lists.zero_of plan.occurrences.Direct.Insts.Lemma_irEvalCellsOperandBuffer
      h ty () = ok (.Ok (some id),out,())) :
    ∃ writes, ArithmeticValue h.cells.val.length writes ∧ ∃ next,
      (lists.zero_of (cells.OperandBuffer.Blanket host) h ty state =
        ok (.Ok (some id),out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, lists.zero_of (cells.OperandBuffer.Blanket host) h ty state =
        ok (.Err reason,h,next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨z,hz,good,_⟩ := rationals_zero_ok
  cases ty <;> cases T <;> simp only [ElemRep] at rep
  case Measure.measure measure dim =>
    cases measure <;> cases dim <;> simp only [MeasRep] at rep
    case Dimension.dimension v d =>
      have bound := dimListRep_length rep
      simp only [lists.zero_of,hz,bind_ok,number_draft_eq,
        plan.occurrences.Direct.Insts.Lemma_irEvalUnitsAmountBuffer.amount,
        Std.bind_assoc,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at ordinary
      obtain ⟨⟨j,h1⟩,intern,eq⟩ := (bind_eq_ok ..).mp ordinary
      cases ok_injective eq
      obtain ⟨_,cost,next,call⟩ := b.converted_value width here paid valid room good
        (alloc.vec.Vec.deref v) (.inr rfl) intern
      refine ⟨_,cost.elim (fun h => .inr ⟨_,by simpa [deref_val] using bound,h⟩) Or.inl,next,?_⟩
      rcases call with ⟨saved,rest⟩ | ⟨reason,halt,stop⟩
      · exact .inl ⟨by simp [lists.zero_of,hz,units.AmountBuffer.Blanket.amount,saved,
          uncurry,core.result.Result.Insts.CoreOpsTry.branch],rest⟩
      · exact .inr ⟨reason,by simp [lists.zero_of,hz,units.AmountBuffer.Blanket.amount,halt,
          uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.convert.FromSame.from,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],stop⟩
    case Ratio.ratio =>
      simp only [lists.zero_of,hz,bind_ok,number_draft_eq,
        plan.occurrences.Direct.Insts.Lemma_irEvalUnitsAmountBuffer.amount,
        Std.bind_assoc,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at ordinary
      obtain ⟨⟨j,h1⟩,intern,eq⟩ := (bind_eq_ok ..).mp ordinary
      cases ok_injective eq
      obtain ⟨_,cost,next,call⟩ := b.ratio_amount width here paid valid room le_rfl good intern
      refine ⟨_,.inl cost,next,?_⟩
      rcases call with ⟨saved,rest⟩ | ⟨reason,halt,stop⟩
      · exact .inl ⟨by simp [lists.zero_of,hz,units.AmountBuffer.Blanket.amount,saved,
          uncurry,core.result.Result.Insts.CoreOpsTry.branch],rest⟩
      · exact .inr ⟨reason,by simp [lists.zero_of,hz,units.AmountBuffer.Blanket.amount,halt,
          uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.convert.FromSame.from,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],stop⟩
  case Number.number =>
    simp only [lists.zero_of,hz,bind_ok,number_draft_eq,
      plan.occurrences.Direct.Insts.Lemma_irEvalCellsOperandBuffer.number,
      Std.bind_assoc,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at ordinary
    obtain ⟨⟨j,h1⟩,intern,eq⟩ := (bind_eq_ok ..).mp ordinary
    cases ok_injective eq
    obtain ⟨_,cost,next,call⟩ := b.number width here paid valid room le_rfl good intern
    refine ⟨_,.inl cost,next,?_⟩
    rcases call with ⟨saved,rest⟩ | ⟨reason,halt,stop⟩
    · exact .inl ⟨by simp [lists.zero_of,hz,cells.OperandBuffer.Blanket.number,saved,
        uncurry,core.result.Result.Insts.CoreOpsTry.branch],rest⟩
    · exact .inr ⟨reason,by simp [lists.zero_of,hz,cells.OperandBuffer.Blanket.number,halt,
        uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],stop⟩
  all_goals cases ok_injective ordinary

end Lemma.Ir.Execution
