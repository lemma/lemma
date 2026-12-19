module
public import Proofs.F1.OperandPair
public import Proofs.F1.PrimApply
public import Proofs.Steps.StepRaise
public import Proofs.Steps.ListsCells
public import Proofs.Steps.ListsIntern
public import Proofs.F1.Operands

/-! `apply_primitive`, `cause_requirement` and `prim_out` against `Op.apply`,
`Cause.requirement` and `primOut`, for operands and a result whose dimensions are bounded
(`Value.DimBounded`: the exponents of the values of a typed answer are within 2^40; of an unbounded
dimension the Rust may have none, `Applied.Undefined`, where the Lean has a value). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.F1

open Lemma.Ir

theorem opIr_eq (op : ir.syntax.Op) : opIr op = op.toIr := by cases op <;> rfl

theorem apply_congr {δ : Precision} {op : Op} {vs vs' : List Value}
    (h : vs.mapM Ir.view = vs'.mapM Ir.view) : Op.apply δ op vs = Op.apply δ op vs' := by
  unfold Op.apply
  rw [h]

theorem mapM_view_of_forall₂ {xs : List Value} {ops : List primitives.Operand}
    (h : List.Forall₂ OperandOf xs ops) : xs.mapM Ir.view = some (ops.map primitives.Operand.view) := by
  induction h with
  | nil => rfl
  | @cons x o xs' ops' hx _ ih =>
    obtain ⟨p, hp, _, hov, _⟩ := hx
    simp [List.mapM_cons, hp, ih, hov]

theorem mapM_view_toValue {ops : List primitives.Operand} (h : ∀ o ∈ ops, primitives.Operand.Ok o) :
    (ops.map primitives.Operand.toValue).mapM Ir.view = some (ops.map primitives.Operand.view) := by
  induction ops with
  | nil => rfl
  | cons o ops ih =>
    simp [List.mapM_cons, primitives.Operand.view_toValue (h o (by simp)),
      ih (fun o' ho' => h o' (by simp [ho']))]

theorem mapM_view_none {xs : List Value} (h : ∃ x ∈ xs, Ir.view x = none) :
    xs.mapM Ir.view = none := by
  obtain ⟨x, hx, hv⟩ := h
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [List.mapM_cons, hv]
    · simp [List.mapM_cons, ih hx]

theorem valueBounded_iff (v : Value) : ValueBounded v ↔ v.DimBounded := by
  cases v with
  | amt q m => cases m <;> exact Iff.rfl
  | _ => exact Iff.rfl

theorem step_operand_cost {op : Op} {xs : List Value} {v : Value}
    (result : Op.apply δRust op xs = some (.error (.stepNotPositive v))) :
    operandCells v = 1 := by
  cases view : xs.mapM Ir.view with
  | none =>
    unfold Op.apply at result
    rw [view] at result
    split at result <;> contradiction
  | some l => exact ((apply_out δRust op xs l view _ result).2 _ rfl).2

/-- The requirement that a cause of a primitive is, as a source holds it. -/
theorem cause_requirement_cost {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap)
    (hlen : heap.cells.val.length + 8 ≤ Usize.max) (op : ir.syntax.Op) (vs : Slice Usize)
    (xs : List Value) (hvs : ValuesRep nodes heap vs xs) (cause : primitives.Cause)
    (cause' : Cause) (hrep : cause.Rep cause')
    (cost : ∀ v, cause' = .stepNotPositive v → operandCells v = 1)
    (hk : ∀ o, cause = .StepNotPositive o → ∀ p ∈ o.dimension.val, p.1.val < measureLimit) :
    eval.outcomes.cause_requirement heap op vs cause ⦃ r => Lists.Grew nodes heap r.2 1 ∧
      Lists.RequirementRep nodes r.2 r.1 (cause'.requirement (opIr op) xs) ⦄ := by
  unfold eval.outcomes.cause_requirement
  cases cause with
  | BeyondExact =>
    cases cause' with
    | beyondExact =>
      simp only [spec_ok]
      exact ⟨(Lists.Grew.refl hwf).mono (by omega), by simp [Cause.requirement, Lists.RequirementRep]⟩
    | _ => exact hrep.elim
  | DivisionByZero =>
    cases cause' with
    | divisionByZero =>
      simp only [spec_ok]
      exact ⟨(Lists.Grew.refl hwf).mono (by omega), by simp [Cause.requirement, Lists.RequirementRep]⟩
    | _ => exact hrep.elim
  | StepNotPositive o =>
    cases cause' with
    | stepNotPositive v =>
      obtain ⟨hv, rfl⟩ := hrep
      have hkeys := hk o rfl
      have cost := cost _ rfl
      step with value_of_operand_cost hwf hlen hv.1 hkeys as ⟨i, heap1, hg, hrv⟩
      simp only [Cause.requirement, Lists.RequirementRep]
      rw [cost] at hg
      exact ⟨hg, hrv⟩
    | _ => exact hrep.elim
  | OutsideDomain =>
    cases cause' with
    | outsideDomain =>
      step with Lists.copy_ids_spec vs as ⟨v, hv⟩
      refine ⟨(Lists.Grew.refl hwf).mono (by omega), ?_⟩
      simp only [Cause.requirement, Lists.RequirementRep, ids, hv]
      exact ⟨trivial, hvs⟩
    | _ => exact hrep.elim
  | PrecisionNotEnough =>
    cases cause' with
    | precisionNotEnough =>
      step with Lists.copy_ids_spec vs as ⟨v, hv⟩
      refine ⟨(Lists.Grew.refl hwf).mono (by omega), ?_⟩
      simp only [Cause.requirement, Lists.RequirementRep, ids, hv]
      exact ⟨trivial, hvs⟩
    | _ => exact hrep.elim

/-- The requirement that a cause of a primitive is, as a source holds it. -/
theorem cause_requirement_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap)
    (hlen : heap.cells.val.length + 8 ≤ Usize.max) (op : ir.syntax.Op) (vs : Slice Usize)
    (xs : List Value) (hvs : ValuesRep nodes heap vs xs) (cause : primitives.Cause)
    (cause' : Cause) (hrep : cause.Rep cause')
    (result : Op.apply δRust op.toIr xs = some (.error cause'))
    (hk : ∀ o, cause = .StepNotPositive o → ∀ p ∈ o.dimension.val, p.1.val < measureLimit) :
    eval.outcomes.cause_requirement heap op vs cause ⦃ r => Lists.Grew nodes heap r.2 1 ∧
      Lists.RequirementRep nodes r.2 r.1 (cause'.requirement (opIr op) xs) ⦄ := by
  apply cause_requirement_cost hwf hlen op vs xs hvs cause cause' hrep _ hk
  rintro v rfl
  exact step_operand_cost result

theorem apply_none_of_view_none {δ : Precision} {op : Op} {xs : List Value}
    (h : xs.mapM Ir.view = none) : Op.apply δ op xs = none := by
  unfold Op.apply
  rw [h]
  split <;> first | rfl | contradiction

/-- The measures of the dimension of an operand that a primitive makes are below the limit of
names, when the measures of the result are those of the operands. -/
theorem keys_of_out {ops : List primitives.Operand} {x : primitives.Operand}
    (hx : primitives.Operand.Ok x)
    (hout : Out (ViewSupp (ops.map primitives.Operand.view)) x.toValue)
    (hops : ∀ o ∈ ops, ∀ q ∈ o.dimension.val, q.1.val < measureLimit) :
    ∀ p ∈ x.dimension.val, p.1.val < measureLimit := by
  intro p hp
  have hsh := hx.2.1
  have hk : dimOf x.dimension.val p.1.val ≠ 0 := by
    rw [dimOf_mem hsh hp]; exact hsh.2 p hp
  obtain ⟨pr, hpr, hpk⟩ := hout _ _ (primitives.Operand.view_toValue hx) _ hk
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hpr
  by_contra hnot
  obtain ⟨q, hq, hqk⟩ : ∃ q ∈ o.dimension.val, q.1.val = p.1.val := by
    by_contra hno
    push Not at hno
    exact hpk (dimOf_notMem o.dimension.val hno)
  exact absurd (hqk ▸ hops o ho q hq) hnot

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {y : β} (hy : y ∈ m) : ∃ x ∈ l, R x y := by
  induction h with
  | nil => simp at hy
  | cons hr _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, by simp, hr⟩
    · obtain ⟨x, hx, hrx⟩ := ih hy
      exact ⟨x, by simp [hx], hrx⟩

/-- What `apply_primitive` gives: the value, the requirement that fails, or no meaning. -/
def PrimitiveRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) (op : ir.syntax.Op)
    (xs : List Value) (p : eval.outcomes.Primitive) : Option Res → Prop
  | none => p = .Undefined
  | some (.ok v) => ∃ i, p = .Value i ∧ ValueRep nodes heap i.val v
  | some (.error cause) => ∃ req, p = .Fails req ∧
      Lists.RequirementRep nodes heap req (cause.requirement op.toIr xs)

/-- What `primitives::apply` gives, with the measures of the dimension of an operand that it makes
below the limit of names. -/
def AppliedOk (a : primitives.Applied) (r : Option Res) : Prop :=
  a.RepValid r ∧ (∀ x, a = .Done x → ∀ p ∈ x.dimension.val, p.1.val < measureLimit) ∧
    ∀ o, a = .Fault (.StepNotPositive o) → ∀ p ∈ o.dimension.val, p.1.val < measureLimit

/-- An operand that is `Ok` and has measures below the limit of names is the operand of the value
it stands for. -/
theorem operandOf_toValue {o : primitives.Operand} (hok : primitives.Operand.Ok o)
    (hk : ∀ p ∈ o.dimension.val, p.1.val < measureLimit) : OperandOf o.toValue o := by
  refine ⟨o.view, primitives.Operand.view_toValue hok, hok, rfl, ?_, hk, ?_⟩
  · have h1 := HeapSpec.pairwise_lt_length_le (n := measureLimit) (l := o.dimension.val.map (·.1.val))
      (List.pairwise_map.mpr hok.2.1.1) (by
        intro a ha
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        exact hk p hp)
    simpa using h1
  · intro hb
    exact primitives.Operand.bound_of_value hok ((valueBounded_iff _).mpr hb)

/-- `primitives::apply` of the operands of values of bounded dimensions, with a bounded result. -/
theorem apply_operands_spec (op : ir.syntax.Op)
    (ops : Slice primitives.Operand) (xs : List Value) (h2 : ∀ x ∈ xs, DimensionRoom x)
    (hops : List.Forall₂ OperandOf xs ops.val)
    (hxb : ∀ x ∈ xs, x.DimBounded)
    (hrb : ∀ v, Op.apply δRust op.toIr xs = some (.ok v) → v.DimBounded) :
    primitives.apply op ops ⦃ a => AppliedOk a (Op.apply δRust op.toIr xs) ⦄ := by
  have hmem : ∀ o ∈ ops.val, ∃ x ∈ xs, OperandOf x o := fun o ho => forall₂_mem_right hops ho
  have hok : ∀ o ∈ ops.val, primitives.Operand.Ok o := by
    intro o ho
    obtain ⟨x, hx, hxo⟩ := hmem o ho
    exact hxo.choose_spec.2.1
  have hvalid : ∀ o ∈ ops.val, o.Valid := by
    intro o ho
    obtain ⟨x, hx, p, hp, hOk, hv, hl, hk, hb⟩ := hmem o ho
    exact ⟨hOk, hb (hxb x hx)⟩
  have hlenb : ∀ o ∈ ops.val, 2 * o.dimension.val.length < Usize.max := by
    intro o ho
    obtain ⟨x, hx, hxo⟩ := hmem o ho
    exact h2 x hx o hxo
  have hkeys : ∀ o ∈ ops.val, ∀ q ∈ o.dimension.val, q.1.val < measureLimit := by
    intro o ho
    obtain ⟨x, hx, p, hp, hOk, hv, hl, hk, hb⟩ := hmem o ho
    exact hk
  have hmv := mapM_view_of_forall₂ hops
  have htv := mapM_view_toValue hok
  have hcongr : Op.apply δRust op.toIr (ops.val.map primitives.Operand.toValue) =
      Op.apply δRust op.toIr xs := apply_congr (by rw [hmv, htv])
  have hb' : ∀ v, Op.apply δRust op.toIr (ops.val.map primitives.Operand.toValue) =
      some (.ok v) → ValueBounded v := by
    intro v hv
    rw [hcongr] at hv
    exact (valueBounded_iff v).mpr (hrb v hv)
  apply spec_mono (primitives_apply_room op ops hvalid hlenb hb')
  intro a ha
  rw [hcongr] at ha
  refine ⟨ha, ?_, ?_⟩
  · intro x hx
    subst hx
    cases hR : Op.apply δRust op.toIr xs with
    | none => rw [hR] at ha; exact ha.elim
    | some r =>
      cases r with
      | error c => rw [hR] at ha; exact ha.elim
      | ok v =>
        rw [hR] at ha
        obtain ⟨hxv, rfl⟩ := ha
        exact keys_of_out hxv.1 ((apply_out δRust op.toIr xs _ hmv _ hR).1 _ rfl) hkeys
  · intro o ho
    subst ho
    cases hR : Op.apply δRust op.toIr xs with
    | none => rw [hR] at ha; exact ha.elim
    | some r =>
      cases r with
      | ok v => rw [hR] at ha; exact ha.elim
      | error c =>
        rw [hR] at ha
        cases c with
        | stepNotPositive w =>
          obtain ⟨hov, rfl⟩ := ha
          exact keys_of_out hov.1 ((apply_out δRust op.toIr xs _ hmv _ hR).2 _ rfl).1 hkeys
        | _ => exact ha.elim

/-- `applied_to`: a primitive applied to the values of the slice. -/
theorem applied_to_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (op : ir.syntax.Op) (vs : Slice Usize) (xs : List Value) (h2 : ∀ x ∈ xs, DimensionRoom x)
    (hvs : ValuesRep nodes heap vs xs) (hsm : CellsSmall heap) (hxb : ∀ x ∈ xs, x.DimBounded)
    (hrb : ∀ v, Op.apply δRust op.toIr xs = some (.ok v) → v.DimBounded) :
    eval.outcomes.applied_to heap op vs ⦃ a => AppliedOk a (Op.apply δRust op.toIr xs) ⦄ := by
  have slots : PairSlots heap vs := by
    intro x y hxy
    have ax := s1_values_lt hvs x.val (by simp [hxy])
    have ay := s1_values_lt hvs y.val (by simp [hxy])
    exact ⟨_,_,HeapSpec.vec_index_ok (List.getElem?_eq_getElem ax),HeapSpec.vec_index_ok (List.getElem?_eq_getElem ay)⟩
  rw [Lemma.Link.applied_to_eq heap op vs slots]
  step with operands_of_spec hvs hsm as ⟨o, ho⟩
  rcases ho with ⟨rfl, hnone⟩ | ⟨ops, rfl, hops⟩
  · simp only [spec_ok]
    rw [apply_none_of_view_none (mapM_view_none hnone)]
    exact ⟨trivial, (fun x hx => by cases hx), (fun o ho => by cases ho)⟩
  · simp only
    exact apply_operands_spec op (alloc.vec.Vec.deref ops) xs h2
      (by simpa [s1_deref_val] using hops) hxb hrb

theorem apply_primitive_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap)
    (hlen : heap.cells.val.length + 8 ≤ Usize.max)
    (op : ir.syntax.Op) (vs : Slice Usize) (xs : List Value)
    (h2 : ∀ x ∈ xs, DimensionRoom x)
    (hvs : ValuesRep nodes heap vs xs) (hsm : CellsSmall heap) (hxb : ∀ x ∈ xs, x.DimBounded)
    (hrb : ∀ v, Op.apply δRust op.toIr xs = some (.ok v) → v.DimBounded) :
    eval.outcomes.apply_primitive heap op vs ⦃ r => Lists.Grew nodes heap r.2 (match r.1 with | .Value _ => 7 | _ => 1) ∧
      PrimitiveRep nodes r.2 op xs r.1 (Op.apply δRust op.toIr xs) ⦄ := by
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
        step with value_of_operand_spec hwf hlen hxv.1 (hka x rfl) as ⟨i, heap1, hg, hrv⟩
        exact ⟨hg, i, rfl, hrv⟩
  | Fault cause =>
    cases hR : Op.apply δRust op.toIr xs with
    | none => rw [hR] at ha; exact ha.elim
    | some r =>
      cases r with
      | ok v => rw [hR] at ha; exact ha.elim
      | error c =>
        rw [hR] at ha
        have hk : ∀ o, cause = .StepNotPositive o → ∀ p ∈ o.dimension.val, p.1.val < measureLimit :=
          fun o ho => hkf o (by rw [ho])
        step with cause_requirement_spec hwf hlen op vs xs hvs cause c ha hR hk as ⟨req, heap1, hg, hrq⟩
        exact ⟨hg, req, rfl, hrq⟩
  | Undefined =>
    cases hR : Op.apply δRust op.toIr xs with
    | none =>
      simp only [spec_ok]
      exact ⟨(Lists.Grew.refl hwf).mono (by omega), rfl⟩
    | some r => rw [hR] at ha; cases r <;> exact ha.elim

theorem mapM_length_eq {α β : Type} {f : α → Option β} {l : List α} {r : List β}
    (h : l.mapM f = some r) : r.length = l.length := by
  induction l generalizing r with
  | nil => simp at h; subst h; rfl
  | cons x l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, r', hr, h⟩ := h
    simp at h; subst h; simp [ih hr]

/-- A primitive is defined for at most two operands. -/
theorem op_apply_length {δ : Precision} {op : Op} {vs : List Value} {r : Res}
    (h : Op.apply δ op vs = some r) : vs.length ≤ 2 := by
  by_contra hc
  cases hm : vs.mapM view with
  | none => cases op <;> simp [Op.apply, hm] at h
  | some l =>
    have hl := mapM_length_eq hm
    match l, hl with
    | _ :: _ :: _ :: _, _ => cases op <;> simp [Op.apply, hm] at h
    | [], hl => simp only [List.length_nil] at hl; omega
    | [_], hl => simp only [List.length_nil, List.length_cons] at hl; omega
    | [_, _], hl => simp only [List.length_nil, List.length_cons] at hl; omega

theorem two_le_eighth : 2 ≤ Usize.max / 8 := by
  have : 4294967295 ≤ Usize.max := by scalar_tac
  omega

/-- The requirement of a cause holds the operands: within an eighth of the indices when they are. -/
theorem cause_req_small {op : Op} {vs : List Value} (cause : Cause) (h : vs.length ≤ Usize.max / 8) :
    HeapSpec.ReqSmall (cause.requirement op vs) := by
  cases cause <;> simp [Cause.requirement, HeapSpec.ReqSmall, HeapSpec.reqValueLens] <;> omega

/-- A successful exact value needs at most seven cells. A fault stores at most
one rational step and three cells for its source. -/
theorem prim_out_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hp : ProgramRep ctx.program c.prog)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (hW : WfProgram ctx.program)
    (hwf : WfHeap ctx.program.exprs.nodes.val heap) (hδ : c.δ = δRust)
    (hsm : CellsSmall heap) (hroom : heap.cells.val.length + 8 ≤ Usize.max)
    {frame : Usize} {Φ : Frame}
    (hfr : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (op : ir.syntax.Op) (vs : Slice Usize) (xs : List Value)
    (h2 : ∀ x ∈ xs, DimensionRoom x)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs)
    (hxb : ∀ x ∈ xs, x.DimBounded)
    (hrb : ∀ v, primOut c Φ (opIr op) xs = some (.val v) → v.DimBounded) :
    eval.outcomes.prim_out ctx heap frame op vs ⦃ r => Lists.Grew ctx.program.exprs.nodes.val heap r.2 7 ∧
      OptOutcomeRep ctx.program.exprs.nodes.val r.2 r.1 (primOut c Φ (opIr op) xs) ⦄ := by
  have hrb' : ∀ v, Op.apply δRust op.toIr xs = some (.ok v) → v.DimBounded := by
    intro v hv
    apply hrb
    unfold primOut
    rw [hδ, opIr_eq, hv]
    rfl
  unfold eval.outcomes.prim_out
  step with apply_primitive_spec hwf (by omega) op vs xs h2 hvs hsm hxb hrb' as ⟨p, heap1, hg, hrep⟩
  have hout : primOut c Φ (opIr op) xs =
      (Op.apply δRust op.toIr xs).map fun
        | .ok v => .val v
        | .error cause => c.raise Φ (cause.requirement op.toIr xs) := by
    unfold primOut
    rw [hδ, opIr_eq]
    rfl
  rw [hout]
  cases p with
  | Value i =>
    simp only at hg
    simp only [spec_ok]
    cases hR : Op.apply δRust op.toIr xs with
    | none => rw [hR] at hrep; exact absurd hrep (by simp [PrimitiveRep])
    | some r =>
      rw [hR] at hrep
      cases r with
      | error cause => obtain ⟨req, h, _⟩ := hrep; cases h
      | ok v =>
        obtain ⟨i', h, hv⟩ := hrep
        cases h
        exact ⟨hg.mono (by omega), OutcomeRep.val hv⟩
  | Undefined =>
    simp only [spec_ok]
    cases hR : Op.apply δRust op.toIr xs with
    | none => exact ⟨hg.mono (by decide), trivial⟩
    | some r =>
      rw [hR] at hrep
      cases r with
      | error cause => obtain ⟨req, h, _⟩ := hrep; cases h
      | ok v => obtain ⟨i', h, _⟩ := hrep; cases h
  | Fails req =>
    simp only at hg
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
        have hsm1 := hg.2.2.2 hsm
        have hfr1 := Lists.frameMono hg.1 hfr
        have hroom1 : heap1.cells.val.length + 4 ≤ Usize.max := by
          have := hg.2.2.1; omega
        step with s1_raise hp hT rfl hg.2.1 hW.1 hroom1 hsm1 hfr1 hreq
          (cause_req_small _ (le_trans (op_apply_length hR) two_le_eighth)) as ⟨o, heap2, h2e, h2w, h2l, h2s, h2o⟩
        refine ⟨⟨HeapSpec.heapExtends_trans hg.1 h2e, h2w, by have := hg.2.2.1; omega, fun _ => h2s⟩, ?_⟩
        exact h2o

end Lemma.Link.F1
