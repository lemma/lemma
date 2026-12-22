module
public import Proofs.F1.OperandPair
public import Proofs.F1.PrimApply
public import Proofs.Steps.StepRaise
public import Proofs.Steps.ListsCells
public import Proofs.Steps.ListsIntern
public import Proofs.F1.Operands
public import Proofs.Common
public import Proofs.CommonRust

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

/-- The requirement that a cause of a primitive is, as a source holds it. -/
theorem cause_requirement_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap)
    (hlen : heap.cells.val.length + 2 ≤ Usize.max) (op : ir.syntax.Op) (vs : Slice Usize)
    (xs : List Value) (hvs : ValuesRep nodes heap vs xs) (cause : primitives.Cause)
    (cause' : Cause) (hrep : cause.Rep cause')
    (hk : ∀ o, cause = .StepNotPositive o → ∀ p ∈ o.dimension.val, p.1.val < measureLimit) :
    eval.outcomes.cause_requirement heap op vs cause ⦃ r => Lists.Grew nodes heap r.2 1 ∧
      Lists.RequirementRep nodes r.2 r.1 (cause'.requirement (opIr op) xs) ⦄ := by
  rw [primitive_requirement]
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
      step with value_of_operand_spec hwf hlen hv.1 hkeys as ⟨i, heap1, hg, hrv⟩
      simp only [Cause.requirement, Lists.RequirementRep]
      exact ⟨hg, hrv⟩
    | _ => exact hrep.elim
  | OutsideDomain =>
    cases cause' with
    | outsideDomain =>
      step with Lemma.Proofs.kd_copy_ids_spec vs as ⟨v, hv⟩
      refine ⟨(Lists.Grew.refl hwf).mono (by omega), ?_⟩
      simp only [Cause.requirement, Lists.RequirementRep, ids, hv]
      exact ⟨trivial, hvs⟩
    | _ => exact hrep.elim
  | PrecisionNotEnough =>
    cases cause' with
    | precisionNotEnough =>
      step with Lemma.Proofs.kd_copy_ids_spec vs as ⟨v, hv⟩
      refine ⟨(Lists.Grew.refl hwf).mono (by omega), ?_⟩
      simp only [Cause.requirement, Lists.RequirementRep, ids, hv]
      exact ⟨trivial, hvs⟩
    | _ => exact hrep.elim

/-- The measures of the dimension of an operand that a primitive makes are below the limit of
names, when the measures of the result are those of the operands. -/
theorem keys_of_out {ops : List primitives.Operand} {x : primitives.Operand}
    (hx : primitives.Operand.Ok x)
    (hout : Out (ViewSupp (ops.map primitives.Operand.view)) x.toValue)
    (hops : ∀ o ∈ ops, ∀ q ∈ o.dimension.val, q.1.val < measureLimit) :
    ∀ p ∈ x.dimension.val, p.1.val < measureLimit := by
  intro p hp
  obtain ⟨hsc, hsh, hnum⟩ := hx
  obtain ⟨sc, dim⟩ := x
  simp only at hsc hsh hnum hp hout ⊢
  cases sc with
  | Num r =>
    have hne : dimOf dim.val ≠ 0 := fun h => by
      have := (dimOf_eq_zero_iff hsh).mp h
      rw [this] at hp; simp at hp
    have hv : (primitives.Operand.mk (primitives.Sc.Num r) dim).toValue =
        .amt (Rational.toQ r) (.dimension (dimOf dim.val)) := by
      simp [primitives.Operand.toValue, primitives.Sc.toIr, make, hne]
    rw [hv] at hout
    have hk : dimOf dim.val p.1.val ≠ 0 := by
      rw [dimOf_mem hsh hp]; exact hsh.2 p hp
    obtain ⟨pr, hpr, hpk⟩ := hout _ _ rfl _ hk
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hpr
    by_contra hnot
    obtain ⟨q, hq, hqk⟩ : ∃ q ∈ o.dimension.val, q.1.val = p.1.val := by
      by_contra hno
      push Not at hno
      exact hpk (dimOf_notMem o.dimension.val hno)
    exact absurd (hqk ▸ hops o ho q hq) hnot
  | Bool b => have := hnum (by simp [primitives.Sc.IsNum]); simp [this] at hp
  | Ratio r => have := hnum (by simp [primitives.Sc.IsNum]); simp [this] at hp
  | Text v => have := hnum (by simp [primitives.Sc.IsNum]); simp [this] at hp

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
    obtain ⟨hsc, hsh, hnum⟩ := hok
    obtain ⟨sc, dim⟩ := o
    simp only at hsc hsh hnum hb ⊢
    cases sc with
    | Num r =>
      by_cases he : dim.val = []
      · simp [DimBound, he]
      · have hne : dimOf dim.val ≠ 0 := fun h => he ((dimOf_eq_zero_iff hsh).mp h)
        have hv : (primitives.Operand.mk (primitives.Sc.Num r) dim).toValue =
            .amt (Rational.toQ r) (.dimension (dimOf dim.val)) := by
          simp [primitives.Operand.toValue, primitives.Sc.toIr, make, hne]
        rw [hv] at hb
        intro p hp
        have := hb p.1.val
        rwa [dimOf_mem hsh hp] at this
    | Bool b => simp [DimBound, hnum (by simp [primitives.Sc.IsNum])]
    | Ratio r => simp [DimBound, hnum (by simp [primitives.Sc.IsNum])]
    | Text v => simp [DimBound, hnum (by simp [primitives.Sc.IsNum])]

/-- `primitives::apply` of the operands of values of bounded dimensions, with a bounded result. -/
theorem apply_operands_spec (op : ir.syntax.Op)
    (ops : Slice primitives.Operand) (xs : List Value) (h2 : ∀ x ∈ xs, DimensionRoom x)
    (hops : List.Forall₂ OperandOf xs ops.val)
    (hxb : ∀ x ∈ xs, x.DimBounded)
    (hrb : ∀ v, Op.apply δRust op.toIr xs = some (.ok v) → v.DimBounded) :
    primitives.apply op ops ⦃ a => AppliedOk a (Op.apply δRust op.toIr xs) ⦄ := by
  have hmem : ∀ o ∈ ops.val, ∃ x ∈ xs, OperandOf x o := fun o ho => Lemma.Ir.FFold.forall₂_right_mem hops ho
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
          exact keys_of_out hov.1 ((apply_out δRust op.toIr xs _ hmv _ hR).2 _ rfl) hkeys
        | _ => exact ha.elim

/-- A primitive is defined for at most two operands. -/
theorem op_apply_length {δ : Precision} {op : Op} {vs : List Value} {r : Res}
    (h : Op.apply δ op vs = some r) : vs.length ≤ 2 := by
  by_contra hc
  cases hm : vs.mapM view with
  | none => cases op <;> simp [Op.apply, hm] at h
  | some l =>
    have hl := Lemma.Ir.FKeyed.mapM_length hm
    match l, hl with
    | _ :: _ :: _ :: _, _ => cases op <;> simp [Op.apply, hm] at h
    | [], hl => simp only [List.length_nil] at hl; omega
    | [_], hl => simp only [List.length_nil, List.length_cons] at hl; omega
    | [_, _], hl => simp only [List.length_nil, List.length_cons] at hl; omega

/-- `applied_to`: a primitive applied to the values of the slice. -/
theorem applied_to_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (op : ir.syntax.Op) (vs : Slice Usize) (xs : List Value) (h2 : ∀ x ∈ xs, DimensionRoom x)
    (hvs : ValuesRep nodes heap vs xs) (hxb : ∀ x ∈ xs, x.DimBounded)
    (hrb : ∀ v, Op.apply δRust op.toIr xs = some (.ok v) → v.DimBounded) :
    eval.outcomes.applied_to heap op vs ⦃ a => AppliedOk a (Op.apply δRust op.toIr xs) ⦄ := by
  have slots := pair_slots hvs
  have absent : ∀ (hnone : ∃ x ∈ xs, Ir.view x = none),
      AppliedOk .Undefined (Op.apply δRust op.toIr xs) := by
    intro hnone
    rw [apply_none_of_view_none (mapM_view_none hnone)]
    exact ⟨trivial, (fun x hx => by cases hx), (fun o ho => by cases ho)⟩
  match h : vs.val with
  | [i] =>
    rw [applied_one heap op h (s1_values_lt hvs i.val (by simp [h]))]
    simp only [ValuesRep,h,List.map_cons,List.map_nil] at hvs
    cases hvs with
    | cons val tail =>
    cases tail
    rename_i x
    obtain ⟨r,read,meaning⟩ := operand_of_checked (v := i) val
    rw [read.direct,bind_ok]
    cases view : Ir.view x with
    | none =>
      simp only [view] at meaning
      simp only [meaning,spec_ok]
      exact absent ⟨_,List.mem_cons_self,view⟩
    | some a =>
      simp only [view] at meaning
      obtain ⟨arg,rfl,rep⟩ := meaning
      exact apply_operands_spec op (Array.to_slice (Array.make 1#usize [arg])) [x] h2
        (by simp only [Array.to_slice,Array.make]; exact .cons rep .nil) hxb hrb
  | [i,j] =>
    rw [pair_at heap op h slots]
    unfold operandPair
    simp only [ValuesRep,h,List.map_cons,List.map_nil] at hvs
    cases hvs with
    | cons left tail =>
    cases tail with
    | cons right tail =>
    cases tail
    rename_i x y
    obtain ⟨r,read,meaning⟩ := operand_of_checked (v := i) left
    rw [read.direct,bind_ok]
    cases view : Ir.view x with
    | none =>
      simp only [view] at meaning
      simp only [meaning,spec_ok]
      exact absent ⟨_,List.mem_cons_self,view⟩
    | some a =>
      simp only [view] at meaning
      obtain ⟨arg,rfl,rep⟩ := meaning
      obtain ⟨r',read',meaning'⟩ := operand_of_checked (v := j) right
      simp only [read'.direct,bind_ok]
      cases view' : Ir.view y with
      | none =>
        simp only [view'] at meaning'
        simp only [meaning',spec_ok]
        exact absent ⟨y,by simp,view'⟩
      | some b =>
        simp only [view'] at meaning'
        obtain ⟨arg',rfl,rep'⟩ := meaning'
        exact apply_operands_spec op (Array.to_slice (Array.make 2#usize [arg,arg'])) [x,y] h2
          (by simp only [Array.to_slice,Array.make]; exact .cons rep (.cons rep' .nil)) hxb hrb
  | [] =>
    rw [applied_other heap op (vs := vs) (by simp [h]) (by simp [h])]
    simp only [ValuesRep,h,List.map_nil] at hvs
    cases hvs
    have eq : Op.apply δRust op.toIr [] = none := by cases op <;> simp [ir.syntax.Op.toIr,Op.apply]
    rw [eq]
    exact (by simp only [spec_ok]; exact ⟨trivial,(fun _ e => by cases e),(fun _ e => by cases e)⟩)
  | _ :: _ :: _ :: _ =>
    rw [applied_other heap op (vs := vs) (by simp [h]) (by simp [h])]
    have len := hvs.length_eq
    simp only [h,List.length_map,List.length_cons] at len
    have eq : Op.apply δRust op.toIr xs = none := by
      cases eq : Op.apply δRust op.toIr xs with
      | none => rfl
      | some r => have := op_apply_length eq; omega
    rw [eq]
    exact (by simp only [spec_ok]; exact ⟨trivial,(fun _ e => by cases e),(fun _ e => by cases e)⟩)

theorem apply_primitive_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap)
    (hlen : heap.cells.val.length + 2 ≤ Usize.max)
    (op : ir.syntax.Op) (vs : Slice Usize) (xs : List Value)
    (h2 : ∀ x ∈ xs, DimensionRoom x)
    (hvs : ValuesRep nodes heap vs xs) (hxb : ∀ x ∈ xs, x.DimBounded)
    (hrb : ∀ v, Op.apply δRust op.toIr xs = some (.ok v) → v.DimBounded) :
    eval.outcomes.apply_primitive heap op vs ⦃ r => Lists.Grew nodes heap r.2 1 ∧
      PrimitiveRep nodes r.2 op xs r.1 (Op.apply δRust op.toIr xs) ⦄ := by
  rw [primitive_call]
  step with applied_to_spec op vs xs h2 hvs hxb hrb as ⟨a, ha⟩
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
        step with cause_requirement_spec hwf hlen op vs xs hvs cause c ha hk as ⟨req, heap1, hg, hrq⟩
        exact ⟨hg, req, rfl, hrq⟩
  | Undefined =>
    cases hR : Op.apply δRust op.toIr xs with
    | none =>
      simp only [spec_ok]
      exact ⟨(Lists.Grew.refl hwf).mono (by omega), rfl⟩
    | some r => rw [hR] at ha; cases r <;> exact ha.elim

theorem two_le_eighth : 2 ≤ heapRoom := by
  have : 4294967295 ≤ Usize.max := by scalar_tac
  omega

/-- The requirement of a cause holds the operands: within an eighth of the indices when they are. -/
theorem cause_req_small {op : Op} {vs : List Value} (cause : Cause) (h : vs.length ≤ heapRoom) :
    HeapSpec.ReqSmall (cause.requirement op vs) := by
  cases cause <;> simp [Cause.requirement, HeapSpec.ReqSmall, HeapSpec.reqValueLens] <;> omega

theorem prim_out_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hp : ProgramRep ctx.program c.prog)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (hW : WfProgram ctx.program)
    (hwf : WfHeap ctx.program.exprs.nodes.val heap) (hδ : c.δ = δRust)
    (hsm : CellsSmall heap) (hroom : heap.cells.val.length + 5 ≤ Usize.max)
    {frame : Usize} {Φ : Frame}
    (hfr : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (op : ir.syntax.Op) (vs : Slice Usize) (xs : List Value)
    (h2 : ∀ x ∈ xs, DimensionRoom x)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs)
    (hxb : ∀ x ∈ xs, x.DimBounded)
    (hrb : ∀ v, primOut c Φ (opIr op) xs = some (.val v) → v.DimBounded) :
    eval.outcomes.prim_out ctx heap frame op vs ⦃ r => Lists.Grew ctx.program.exprs.nodes.val heap r.2 4 ∧
      OptOutcomeRep ctx.program.exprs.nodes.val r.2 r.1 (primOut c Φ (opIr op) xs) ⦄ := by
  have hrb' : ∀ v, Op.apply δRust op.toIr xs = some (.ok v) → v.DimBounded := by
    intro v hv
    apply hrb
    unfold primOut
    rw [hδ, opIr_eq, hv]
    rfl
  unfold eval.outcomes.prim_out
  step with apply_primitive_spec hwf (by omega) op vs xs h2 hvs hxb hrb' as ⟨p, heap1, hg, hrep⟩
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
    | none => exact ⟨hg.mono (by omega), trivial⟩
    | some r =>
      rw [hR] at hrep
      cases r with
      | error cause => obtain ⟨req, h, _⟩ := hrep; cases h
      | ok v => obtain ⟨i', h, _⟩ := hrep; cases h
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
        have hsm1 := hg.2.2.2 hsm
        have hfr1 := Lemma.Link.HeapSpec.heapExtends_frame hg.1 hfr
        have hroom1 : heap1.cells.val.length + 4 ≤ Usize.max := by
          have := hg.2.2.1; omega
        step with s1_raise hp hT rfl hg.2.1 hW.1 hroom1 hsm1 hfr1 hreq
          (cause_req_small _ (le_trans (op_apply_length hR) two_le_eighth)) as ⟨o, heap2, h2e, h2w, h2l, h2s, h2o⟩
        refine ⟨⟨HeapSpec.heapExtends_trans hg.1 h2e, h2w, by have := hg.2.2.1; omega, fun _ => h2s⟩, ?_⟩
        exact h2o

end Lemma.Link.F1
