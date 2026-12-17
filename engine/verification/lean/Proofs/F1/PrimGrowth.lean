module
public import Proofs.F1.PrimOut

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link

open Lemma.Ir Lemma.Link.F1
open Lemma.Link.RoomLedger (SObj ObjRep)

theorem grow_spec_and {α : Type} {x : Result α} {P Q : α → Prop} (hP : x ⦃ P ⦄) (hQ : x ⦃ Q ⦄) :
    x ⦃ r => P r ∧ Q r ⦄ := by
  obtain ⟨v, hv, hp⟩ := s1_spec_exists hP
  rw [hv, spec_ok] at hQ
  rw [hv, spec_ok]
  exact ⟨hp, hQ⟩

theorem value_of_operand_grow {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hlen : heap.cells.val.length + 8 ≤ Usize.max)
    {o : primitives.Operand} (hok : primitives.Operand.Ok o)
    (hk : ∀ p ∈ o.dimension.val, p.1.val < nameLimit) :
    eval.cells.value_of_operand heap o ⦃ r => ∀ S : List SObj,
      (∀ x ∈ operandObjs o.toValue, x ∈ S) → Grow nodes S 0 heap r.2 ⦄ :=
  spec_mono (value_of_operand_accounted hwf hlen hok hk) fun _ r => r.2.2

/-- **`cause_requirement` interns what the requirement interns** (`reqInterns`): the value of the
step of `StepNotPositive`, nothing for any other cause. -/
theorem cause_requirement_grow {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap)
    (hlen : heap.cells.val.length + 8 ≤ Usize.max) (op : ir.syntax.Op) (vs : Slice Usize)
    (xs : List Value) (cause : primitives.Cause)
    (cause' : Cause) (hrep : cause.Rep cause')
    (result : Op.apply δRust op.toIr xs = some (.error cause'))
    (hk : ∀ o, cause = .StepNotPositive o → ∀ p ∈ o.dimension.val, p.1.val < nameLimit) :
    eval.outcomes.cause_requirement heap op vs cause ⦃ r => ∀ S : List SObj,
      (∀ x ∈ reqInterns (cause'.requirement (opIr op) xs), x ∈ S) → Grow nodes S 0 heap r.2 ⦄ := by
  unfold eval.outcomes.cause_requirement
  cases cause with
  | BeyondExact =>
    simp only [spec_ok]
    exact fun S _ => grow_refl _ _ _
  | DivisionByZero =>
    simp only [spec_ok]
    exact fun S _ => grow_refl _ _ _
  | StepNotPositive o =>
    cases cause' with
    | stepNotPositive v =>
      obtain ⟨hv, rfl⟩ := hrep
      have hkeys := hk o rfl
      step with value_of_operand_grow hwf hlen hv.1 hkeys as ⟨i, heap1, hg⟩
      intro S hS
      have cost := step_operand_cost result
      have one : operandObjs o.toValue = [.val o.toValue] := by
        generalize o.toValue = v at cost ⊢
        cases v <;> try rfl
        rename_i a d
        cases a <;> simp [operandCells] at cost
      exact hg S (by rw [one]; exact hS)
    | _ => exact hrep.elim
  | OutsideDomain =>
    step with Lists.copy_ids_spec vs as ⟨v, hv⟩
    exact fun S _ => grow_refl _ _ _
  | PrecisionNotEnough =>
    step with Lists.copy_ids_spec vs as ⟨v, hv⟩
    exact fun S _ => grow_refl _ _ _

/-- The objects that applying a primitive interns: the value of the result, or what the
requirement of the fault interns. -/
def primInterns (op : Op) (xs : List Value) : Option Res → List SObj
  | some (.ok v) => operandObjs v
  | some (.error cause) => reqInterns (cause.requirement op xs)
  | none => []

/-- **`apply_primitive` interns the objects of `primInterns` and nothing else.** -/
theorem apply_primitive_grow {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap)
    (hlen : heap.cells.val.length + 8 ≤ Usize.max)
    (op : ir.syntax.Op) (vs : Slice Usize) (xs : List Value)
    (h2 : ∀ x ∈ xs, DimensionRoom x)
    (hvs : ValuesRep nodes heap vs xs) (hsm : CellsSmall heap) (hxb : ∀ x ∈ xs, x.DimBounded)
    (hrb : ∀ v, Op.apply δRust op.toIr xs = some (.ok v) → v.DimBounded) :
    eval.outcomes.apply_primitive heap op vs ⦃ r => ∀ S : List SObj,
      (∀ x ∈ primInterns (opIr op) xs (Op.apply δRust op.toIr xs), x ∈ S) →
        Grow nodes S 0 heap r.2 ⦄ := by
  unfold eval.outcomes.apply_primitive
  step with applied_to_spec op vs xs h2 hvs hsm hxb hrb as ⟨a, ha⟩
  obtain ⟨ha, hka, hkf⟩ := ha
  cases a with
  | Done x =>
    cases hR : Op.apply δRust op.toIr xs with
    | none => rw [hR] at ha; exact ha.elim
    | some r =>
      cases r with
      | error c => rw [hR] at ha; exact ha.elim
      | ok v =>
        rw [hR] at ha
        obtain ⟨hxv, rfl⟩ := ha
        step with value_of_operand_grow hwf hlen hxv.1 (hka x rfl) as ⟨i, heap1, hg⟩
        intro S hS
        exact hg S hS
  | Fault cause =>
    cases hR : Op.apply δRust op.toIr xs with
    | none => rw [hR] at ha; exact ha.elim
    | some r =>
      cases r with
      | ok v => rw [hR] at ha; exact ha.elim
      | error c =>
        rw [hR] at ha
        have hk : ∀ o, cause = .StepNotPositive o → ∀ p ∈ o.dimension.val, p.1.val < nameLimit :=
          fun o ho => hkf o (by rw [ho])
        step with cause_requirement_grow hwf hlen op vs xs cause c ha hR hk as ⟨req, heap1, hg⟩
        intro S hS
        exact hg S (fun x hx => hS x (by simpa [primInterns, opIr_eq] using hx))
  | Undefined =>
    simp only [spec_ok]
    exact fun S _ => grow_refl _ _ _
end Lemma.Link
