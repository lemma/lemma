module
public import Proofs.F1.PrimOut
public import Proofs.Steps.GrowRaise

/-! sl-run-15: the cells a primitive adds, relative to the objects it interns.

`apply_primitive` (outcomes.rs) interns the value of its result (`value_of_operand`), or, for the
fault `StepNotPositive`, the value of the step (`cause_requirement`): one object, what
`reqInterns` lists. `prim_out` then raises the requirement of a fault (`raise`). So `prim_out`
adds no cell besides the objects of its outcome (`outObjs`), and a reading of a ratio, a `prim`
and every rule that applies a primitive pay their cells as objects. -/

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

/-- An amount of a number and a measure, as a value: one intern. -/
theorem s1_amount {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (r : math.rationals.Rational) (md : eval.heap.MeasDraft) (q : ℚ) (n : Meas)
    (hv : Rational.Valid r) (hq : Rational.toQ r = q) (hm : MeasDraftRep md n) :
    ∃ id heap', eval.heap.Heap.intern heap (.Amount (numDraft r) md) = ok (id, heap') ∧
      S1Interned nodes heap (.Amount (numDraft r) md) id heap' ∧
      ValueRep nodes heap' id.val (.amt q n) := by
  obtain ⟨id, heap', hi, hint⟩ := s1_intern hwf (.Amount (numDraft r) md) (fun h => False.elim h)
    (by simp [draftParts]) ⟨r, rfl, hv⟩ trivial trivial hroom
  obtain ⟨c, hc, hv'⟩ := hint.2.2.1
  exact ⟨id, heap', hi, hint, (valueRep_iff_view hc hv').mpr ⟨⟨r, rfl, hv, hq⟩, hm⟩⟩

/-- **`value_of_operand` interns the value of the operand and nothing else.** -/
theorem value_of_operand_grow {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap)
    (hlen : heap.cells.val.length + 2 ≤ Usize.max) {o : primitives.Operand}
    (hok : primitives.Operand.Ok o) (hk : ∀ p ∈ o.dimension.val, p.1.val < nameLimit) :
    eval.cells.value_of_operand heap o ⦃ r => ∀ S : List SObj, SObj.val o.toValue ∈ S →
      Grow nodes S 0 heap r.2 ⦄ := by
  obtain ⟨hsc, hsh, hnum⟩ := hok
  unfold eval.cells.value_of_operand
  obtain ⟨sc, dim⟩ := o
  simp only at hsc hsh hnum hk ⊢
  cases sc with
  | Bool b =>
    simp only [primitives.Operand.toValue, primitives.Sc.toIr, make]
    obtain ⟨v, heap', h, hint, hrep⟩ := s1_value_bool hwf hlen b
    rw [h]
    simp only [spec_ok]
    exact fun S hS => grow_of_interned hint (o := .val (.bool b)) hrep hS
  | Num r =>
    have hr : Rational.Valid r := hsc
    simp only [alloc.vec.Vec.is_empty, bind_ok]
    by_cases he : dim.val = []
    · have hl0 : alloc.vec.Vec.length dim = 0 := by simp [alloc.vec.Vec.length, he]
      simp only [hl0, decide_true, ↓reduceIte]
      have hv : (primitives.Operand.mk (primitives.Sc.Num r) dim).toValue = .num (Rational.toQ r) := by
        simp [primitives.Operand.toValue, primitives.Sc.toIr, make, he, dimOf]
      rw [hv]
      obtain ⟨v, heap', h, hint, hrep⟩ := s1_value_num hwf hlen r hr
      rw [h]
      simp only [spec_ok]
      exact fun S hS => grow_of_interned hint (o := .val (.num (Rational.toQ r))) hrep hS
    · have hl0 : ¬ alloc.vec.Vec.length dim = 0 := by simpa [alloc.vec.Vec.length] using he
      simp only [hl0, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hne : dimOf dim.val ≠ 0 := fun h => he ((dimOf_eq_zero_iff hsh).mp h)
      have hv : (primitives.Operand.mk (primitives.Sc.Num r) dim).toValue =
          .amt (Rational.toQ r) (.dimension (dimOf dim.val)) := by
        simp [primitives.Operand.toValue, primitives.Sc.toIr, make, hne]
      rw [hv]
      have hrep : HeapSpec.MeasDraftRep (.Dimension (alloc.vec.Vec.deref dim))
          (.dimension (dimOf dim.val)) :=
        Tt_dimRep_iff.mpr ⟨by simpa [s1_deref_val] using hsh,
          fun p hp => hk p (by simpa [s1_deref_val] using hp), by simp⟩
      rw [HeapSpec.number_draft_eq, bind_ok]
      obtain ⟨v, heap', h, hint, hrep'⟩ := s1_amount hwf hlen r _ _ _ hr rfl hrep
      rw [h]
      simp only [spec_ok]
      exact fun S hS => grow_of_interned hint hrep' (o := .val _) hS
  | Ratio r =>
    have hr : Rational.Valid r := hsc
    simp only [primitives.Operand.toValue, primitives.Sc.toIr, make]
    rw [HeapSpec.number_draft_eq, bind_ok]
    obtain ⟨v, heap', h, hint, hrep'⟩ := s1_amount hwf hlen r .Ratio _ .ratio hr rfl trivial
    rw [h]
    simp only [spec_ok]
    exact fun S hS => grow_of_interned hint hrep' (o := .val _) hS
  | Text v =>
    simp only [primitives.Operand.toValue, primitives.Sc.toIr, make]
    obtain ⟨i, heap', hi, hint, hrep⟩ := s1_value_text hwf hlen (alloc.vec.Vec.deref v)
      (v.val.map (·.val)) (by simp)
    rw [hi]
    simp only [spec_ok]
    exact fun S hS => grow_of_interned hint hrep (o := .val _) hS

/-- **`cause_requirement` interns what the requirement interns** (`reqInterns`): the value of the
step of `StepNotPositive`, nothing for any other cause. -/
theorem cause_requirement_grow {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap)
    (hlen : heap.cells.val.length + 2 ≤ Usize.max) (op : ir.syntax.Op) (vs : Slice Usize)
    (xs : List Value) (cause : primitives.Cause)
    (cause' : Cause) (hrep : cause.Rep cause')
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
      exact hg S (hS _ (by simp [Cause.requirement, reqInterns]))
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
  | some (.ok v) => [.val v]
  | some (.error cause) => reqInterns (cause.requirement op xs)
  | none => []

/-- **`apply_primitive` interns the objects of `primInterns` and nothing else.** -/
theorem apply_primitive_grow {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap)
    (hlen : heap.cells.val.length + 2 ≤ Usize.max) (h2 : 2 * nameLimit < Usize.max)
    (op : ir.syntax.Op) (vs : Slice Usize) (xs : List Value)
    (hvs : ValuesRep nodes heap vs xs) (hsm : CellsSmall heap) (hxb : ∀ x ∈ xs, x.DimBounded)
    (hrb : ∀ v, Op.apply δRust op.toIr xs = some (.ok v) → v.DimBounded) :
    eval.outcomes.apply_primitive heap op vs ⦃ r => ∀ S : List SObj,
      (∀ x ∈ primInterns (opIr op) xs (Op.apply δRust op.toIr xs), x ∈ S) →
        Grow nodes S 0 heap r.2 ⦄ := by
  unfold eval.outcomes.apply_primitive
  step with applied_to_spec h2 op vs xs hvs hsm hxb hrb as ⟨a, ha⟩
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
        exact hg S (hS _ (by simp [primInterns]))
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
        step with cause_requirement_grow hwf hlen op vs xs cause c ha hk as ⟨req, heap1, hg⟩
        intro S hS
        exact hg S (fun x hx => hS x (by simpa [primInterns, opIr_eq] using hx))
  | Undefined =>
    simp only [spec_ok]
    exact fun S _ => grow_refl _ _ _

/-- The objects of an optional outcome of a rule of the frame `Φ`. -/
noncomputable def optObjs (c : Ctx) (Φ : Frame) : Option Outcome → List SObj
  | some o => outObjs c Φ o
  | none => []

/-- **`prim_out` adds no cell besides the objects of its outcome** (`outObjs`): the value of the
result, or the objects of the raise of the fault. -/
theorem prim_out_grow {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hp : ProgramRep ctx.program c.prog)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (hW : WfProgram ctx.program)
    (hwf : WfHeap ctx.program.exprs.nodes.val heap) (hδ : c.δ = δRust)
    (hsm : CellsSmall heap) (hroom : heap.cells.val.length + 5 ≤ Usize.max)
    (h2 : 2 * nameLimit < Usize.max) {frame : Usize} {Φ : Frame}
    (hfr : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (op : ir.syntax.Op) (vs : Slice Usize) (xs : List Value)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs)
    (hxb : ∀ x ∈ xs, x.DimBounded)
    (hrb : ∀ v, primOut c Φ (opIr op) xs = some (.val v) → v.DimBounded) :
    eval.outcomes.prim_out ctx heap frame op vs ⦃ r => ∀ S : List SObj,
      (∀ x ∈ optObjs c Φ (primOut c Φ (opIr op) xs), x ∈ S) →
        Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
  have hrb' : ∀ v, Op.apply δRust op.toIr xs = some (.ok v) → v.DimBounded := by
    intro v hv
    apply hrb
    unfold primOut
    rw [hδ, opIr_eq, hv]
    rfl
  have hout : primOut c Φ (opIr op) xs =
      (Op.apply δRust op.toIr xs).map fun
        | .ok v => .val v
        | .error cause => c.raise Φ (cause.requirement op.toIr xs) := by
    unfold primOut
    rw [hδ, opIr_eq]
    rfl
  unfold eval.outcomes.prim_out
  step with grow_spec_and (apply_primitive_grow hwf (by omega) h2 op vs xs hvs hsm hxb hrb')
      (apply_primitive_spec hwf (by omega) h2 op vs xs hvs hsm hxb hrb') as ⟨p, heap1, hg, hgrew, hrep⟩
  have hext1 := hgrew.1
  have hwf1 := hgrew.2.1
  have hlen1 := hgrew.2.2.1
  rw [hout]
  cases p with
  | Value i =>
    simp only [spec_ok]
    intro S hS
    refine hg S fun x hx => hS x ?_
    cases hR : Op.apply δRust op.toIr xs with
    | none => rw [hR] at hx; simp [primInterns] at hx
    | some r =>
      rw [hR] at hx
      cases r with
      | ok v => simpa [primInterns, optObjs, outObjs] using hx
      | error cause => rw [hR] at hrep; obtain ⟨req, h, _⟩ := hrep; cases h
  | Undefined =>
    simp only [spec_ok]
    intro S hS
    refine hg S fun x hx => ?_
    cases hR : Op.apply δRust op.toIr xs with
    | none => rw [hR] at hx; simp [primInterns] at hx
    | some r =>
      rw [hR] at hrep
      cases r with
      | ok v => obtain ⟨i', h, _⟩ := hrep; cases h
      | error cause => obtain ⟨req, h, _⟩ := hrep; cases h
  | Fails req =>
    simp only
    cases hR : Op.apply δRust op.toIr xs with
    | none => rw [hR] at hrep; cases hrep
    | some r =>
      rw [hR] at hrep
      cases r with
      | ok v => obtain ⟨i', h, _⟩ := hrep; cases h
      | error cause =>
        obtain ⟨req', h, hreq⟩ := hrep
        cases h
        have hfr1 := Lists.frameMono hext1 hfr
        have hroom1 : heap1.cells.val.length + 4 ≤ Usize.max := by omega
        step with s1_raise_grow hp hT rfl hwf1 hW.1 hroom1 hfr1 hreq as ⟨o, heap2, h2g⟩
        intro S hS
        have hsub : ∀ x ∈ raiseObjs c Φ (cause.requirement op.toIr xs), x ∈ S := fun x hx =>
          hS x (by simpa [optObjs, outObjs_raise] using hx)
        have g1 : Grow ctx.program.exprs.nodes.val S 0 heap heap1 := hg S fun x hx => hsub x (by
          rw [hR] at hx
          simp only [primInterns, opIr_eq] at hx
          simp [raiseObjs, hx])
        exact grow_trans g1 (h2g S hsub)

end Lemma.Link
