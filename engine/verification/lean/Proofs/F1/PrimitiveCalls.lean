module
public import Proofs.Primitives.Dimensions
public import Proofs.Steps.KeyedBasics
public import Proofs.Heap.Bind

/-! The direct evaluator uses the same storage operations as the host
interface. Discharging the direct requests exposes the individual
heap writes and the order in which the operands are read. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link

open eval

theorem primitive_value (h : heap.Heap) (v : primitives.Operand) :
    cells.value_of_operand h v = (do
      match v.sc with
      | .Bool b => cells.value_bool h b
      | .Num q =>
        let empty ← alloc.vec.Vec.is_empty v.dimension
        if empty then cells.value_num h q
        else
          let d ← heap.number_draft q
          h.intern (.Amount d (.Dimension v.dimension.deref))
      | .Ratio q =>
        let d ← heap.number_draft q
        h.intern (.Amount d .Ratio)
      | .Text t => h.intern (.Text t.deref)) := by
  cases sc : v.sc <;> simp [cells.value_of_operand,cells.try_value_of_operand,sc,
    plan.occurrences.Direct.Insts.Lemma_irEvalCellsOperandBuffer.boolean,
    plan.occurrences.Direct.Insts.Lemma_irEvalCellsOperandBuffer.number,
    plan.occurrences.Direct.Insts.Lemma_irEvalCellsOperandBuffer.text,
    plan.occurrences.Direct.Insts.Lemma_irEvalUnitsAmountBuffer.amount,
    cells.value_num,Std.bind_assoc,uncurry,plan.types.copied]
  congr 1
  funext t
  cases t <;> simp [Std.bind_assoc,uncurry]

theorem primitive_requirement (h : heap.Heap) (op : ir.syntax.Op) (vs : Slice Usize)
    (cause : primitives.Cause) :
    outcomes.cause_requirement h op vs cause = (do
      match cause with
      | .BeyondExact => ok (.WithinExactLimit op,h)
      | .DivisionByZero => ok (.DivisorNotZero,h)
      | .StepNotPositive operand =>
        let (id,t) ← cells.value_of_operand h operand
        ok (.StepPositive id,t)
      | .OutsideDomain =>
        let xs ← copies.copy_ids vs
        ok (.InsideDomain op xs,h)
      | .PrecisionNotEnough =>
        let xs ← copies.copy_ids vs
        ok (.PrecisionEnough op xs,h)) := by
  obtain ⟨ids,read,content⟩ := spec_imp_exists (kd_copy_ids_spec vs)
  obtain ⟨r,length,call⟩ := fresh_slice_checked core.marker.CopyUsize vs
  have copy := CopyTrace.direct_ok (call (prior := []) (state := ()) (CopyTrace.direct_fresh _ 8) trivial)
  have same : r = ids := by apply alloc.vec.Vec.ext; exact length.trans content.symm
  subst r
  cases cause <;> simp [outcomes.cause_requirement,outcomes.try_cause_requirement,read,copy,
    cells.value_of_operand,Std.bind_assoc,uncurry,plan.types.copied,core.result.Result.Insts.CoreOpsTry.branch]
  congr 1
  funext t
  obtain ⟨r,h',⟨⟩⟩ := t
  cases r <;> simp [uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

theorem primitive_call (h : heap.Heap) (op : ir.syntax.Op) (vs : Slice Usize) :
    outcomes.apply_primitive h op vs = (do
      let a ← outcomes.applied_to h op vs
      match a with
      | .Done x =>
        let (id,t) ← cells.value_of_operand h x
        ok (.Value id,t)
      | .Fault c =>
        let (req,t) ← outcomes.cause_requirement h op vs c
        ok (.Fails req,t)
      | .Undefined => ok (.Undefined,h)) := by
  simp only [outcomes.apply_primitive,outcomes.try_apply_primitive,outcomes.applied_to,
    Std.bind_assoc,uncurry]
  congr 1
  funext t
  obtain ⟨r,⟨⟩⟩ := t
  cases r with
  | Err => simp [plan.types.copied,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  | Ok a =>
    cases a <;> simp [cells.value_of_operand,outcomes.cause_requirement,Std.bind_assoc,uncurry,
      plan.types.copied,core.result.Result.Insts.CoreOpsTry.branch]
    all_goals
      congr 1
      funext t
      obtain ⟨r,h',⟨⟩⟩ := t
      cases r <;> simp [uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

end Lemma.Link
