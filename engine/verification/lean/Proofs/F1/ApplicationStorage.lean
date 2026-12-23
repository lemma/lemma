module
public import Proofs.F1.ArithmeticInputs

/-! Storage of a primitive call, including the operand reads that precede
the calculation. The second operand observes the first read's grants. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.F1

open Lemma.Ir Ir.Execution HeapSpec

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap} {op : ir.syntax.Op}
    {xs : List Value} {x y : Value} {i j : Usize} {a b : primitives.Operand}
    {out : primitives.Applied} {vs : Slice Usize}

def ApplicationRead (heap : eval.heap.Heap) (op : ir.syntax.Op) (vs : Slice Usize)
    (out : primitives.Applied) : Prop :=
  ∃ events : Nat → List Event, (∀ stride, ApplicationWrites (ordinaryStep op.toIr) stride 0 (2 * measureLimit) (events stride)) ∧
    PrimitiveResult (fun limbs dims => eval.outcomes.try_applied_to limbs dims heap op vs) out events

theorem OperandRead.cost (read : OperandRead heap i (some a)) (noText : copiedWords a = 0) :
    ∃ events : Nat → List Event, (∀ stride, OperandReads stride 0 a.dimension.val.length (events stride)) ∧
    ∀ {M : Type} {trace : CopyTrace M} {limbs : plan.premises.TableBuffer M U32}
      {dims : plan.premises.TableBuffer M (Usize × I64)} {state : M} {prior : List Event} {stride : Nat},
      trace.Fresh limbs 4 → trace.Fresh dims stride → trace.live state prior →
      trace.Returns (prior ++ events stride)
        (eval.cells.try_operand_of limbs dims heap i state) (some a) := by
  obtain ⟨events,charge,run⟩ := read
  refine ⟨events,?_,run⟩
  rcases a with ⟨s,d⟩
  cases s <;> simp [copiedWords] at noText <;> simp [*]
  simpa [noText] using charge

private theorem arithmetic_cells (noText : op ≠ .Is)
    (hxy : vs.val = [i,j]) (rep : ValuesRep nodes heap vs [x,y])
    (ordinary : eval.outcomes.applied_to heap op vs = ok out)
    (defined : out ≠ .Undefined) :
    ∀ {M : Type} (limbs : plan.premises.TableBuffer M U32)
      (dims : plan.premises.TableBuffer M (Usize × I64)) (state : M),
    eval.outcomes.try_applied_to limbs dims heap op vs state =
      eval.outcomes.try_read_pair limbs dims heap op i j state := by
  obtain ⟨a,b,getA,getB⟩ := pair_slots rep i j hxy
  intro M limbs dims state
  rw [try_pair_at limbs dims heap op state hxy getA getB]
  split
  · rename_i l r ea eb
    unfold eval.outcomes.applied_to at ordinary
    rw [try_pair_at _ _ _ _ _ hxy ea eb] at ordinary
    simp only [Std.bind_assoc] at ordinary
    obtain ⟨_,_,rest⟩ := (bind_eq_ok ..).mp ordinary
    obtain ⟨_,_,rest⟩ := (bind_eq_ok ..).mp rest
    apply (defined _).elim
    cases op <;> first | exact (noText rfl).elim
                       | simp [primitives.texts,plan.types.copied,uncurry] at rest
                         exact rest.symm
  · rfl

theorem checked_pair (noText : op ≠ .Is)
    (hxy : vs.val = [i,j]) (rep : ValuesRep nodes heap vs [x,y])
    (bounded : ∀ z ∈ [x,y], z.DimBounded)
    (result : ∀ z, Op.apply δRust op.toIr [x,y] = some (.ok z) → z.DimBounded)
    (ordinary : eval.outcomes.applied_to heap op vs = ok out)
    (defined : out ≠ .Undefined) : ApplicationRead heap op vs out := by
  have cells := @arithmetic_cells _ _ _ _ _ _ _ _ _ noText hxy rep ordinary defined
  rw [pair_at heap op hxy (pair_slots rep)] at ordinary
  unfold operandPair at ordinary
  obtain ⟨a,first,part⟩ := (bind_eq_ok ..).mp ordinary
  cases a with
  | none => exact (defined (ok_injective part).symm).elim
  | some a =>
  obtain ⟨b,second,last⟩ := (bind_eq_ok ..).mp part
  cases b with
  | none => exact (defined (ok_injective last).symm).elim
  | some b =>
  simp only [ValuesRep,hxy,List.map_cons,List.map_nil] at rep
  cases rep with
  | cons left tail =>
  cases tail with
  | cons right tail =>
  obtain ⟨readA,ha⟩ := checked_operand left first
  obtain ⟨readB,hb⟩ := checked_operand right second
  simp only [apply_pair] at last
  obtain ⟨ta,tb,writes,cost,execute⟩ := operation_pair noText ha hb bounded result last defined
  obtain ⟨xs,xa,runA⟩ := readA.cost ta
  obtain ⟨ys,yb,runB⟩ := readB.cost tb
  obtain ⟨_,_,_,_,la,_⟩ := ha
  obtain ⟨_,_,_,_,lb,_⟩ := hb
  have binary : ordinaryStep op.toIr → op ≠ .Pow := by
    rintro h rfl
    exact h
  refine ⟨fun stride => xs stride ++ ys stride ++ writes stride,
    fun stride => .binary (by omega) le_rfl le_rfl (xa stride) (yb stride) ((cost stride).restrict binary),?_⟩
  intro M trace limbs dims state prior stride numbers dimensions live
  dsimp only
  rw [cells limbs dims state,List.append_assoc (xs stride),← List.append_assoc prior]
  apply (runA numbers dimensions live).thenCall
  · intro t call here
    rw [← List.append_assoc]
    simp only [eval.outcomes.try_read_pair,call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    apply (runB numbers dimensions here).thenCall
    · intro u next there
      simp only [next,uncurry,bind_ok]
      exact execute numbers dimensions there
    · intro u reason failure
      simp [failure,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  · intro t reason stop
    simp [eval.outcomes.try_read_pair,stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

theorem checked_single (single : ordinaryStep op.toIr → exactUnary op)
    (one : vs.val = [i]) (left : ValueRep nodes heap i.val x) (bounded : x.DimBounded)
    (ordinary : eval.outcomes.applied_to heap op vs = ok out)
    (defined : out ≠ .Undefined) : ApplicationRead heap op vs out := by
  have rep : ValuesRep nodes heap vs [x] := by
    simp only [ValuesRep,one,List.map_cons,List.map_nil]
    exact .cons left .nil
  have slot := s1_values_lt rep i.val (by simp [one])
  have get := HeapSpec.vec_index_ok (v := heap.cells) (u := i) (List.getElem?_eq_getElem slot)
  by_cases text : ∃ span, heap.cells.val[i.val] = .Text span
  · obtain ⟨span,eq⟩ := text
    rw [eq] at get
    unfold eval.outcomes.applied_to at ordinary
    rw [try_one_at _ _ _ _ _ one get] at ordinary
    simp only [Std.bind_assoc] at ordinary
    obtain ⟨s,read,rest⟩ := (bind_eq_ok ..).mp ordinary
    obtain ⟨answer,call,eq⟩ := (bind_eq_ok ..).mp rest
    simp [plan.types.copied,uncurry] at eq
    subst answer
    refine ⟨fun _ => [],fun _ => .immediate,?_⟩
    intro M trace limbs dims state prior stride numbers dimensions live
    dsimp only
    rw [try_one_at _ _ _ _ _ one get]
    simp only [read,call,bind_ok,List.append_nil]
    exact CopyTrace.done _ live
  rw [applied_one heap op one slot] at ordinary
  obtain ⟨arg,read,run⟩ := (bind_eq_ok ..).mp ordinary
  cases arg with
  | none => exact (defined (ok_injective run).symm).elim
  | some a =>
  obtain ⟨trace,hx⟩ := checked_operand left read
  obtain ⟨_,view,okA,rfl,la,_,ba⟩ := hx
  have noText : copiedWords a = 0 := by
    cases ha : a.sc <;> simp [copiedWords,ha]
    cases left with
    | @text _ span ps slotText hs hp =>
      exact (text ⟨span,Option.some.inj ((List.getElem?_eq_getElem slot).symm.trans slotText)⟩).elim
    | @amt _ _ _ _ _ n => cases n <;> simp [Ir.view,primitives.Operand.view,ha,primitives.Sc.toIr] at view
    | _ => simp [Ir.view,primitives.Operand.view,ha,primitives.Sc.toIr] at view
  obtain ⟨events,charge,fetch⟩ := trace.cost noText
  simp only [apply_one] at run
  obtain ⟨actual,_,direct,check⟩ := unary_checked op a ⟨okA,ba bounded⟩
  unfold directPrimitive at direct
  simp only [primitives.unary,direct,uncurry,bind_ok,plan.types.copied] at run
  cases ok_injective run
  obtain ⟨writes,cost,execute⟩ := check
  refine ⟨fun stride => events stride ++ writes stride,
    fun stride => .unary (by omega) le_rfl (charge stride) ((cost stride).restrict single),?_⟩
  intro M host limbs dims state prior stride numbers dimensions live
  dsimp only
  rw [try_one_at _ _ _ _ _ one get,← List.append_assoc]
  split
  · rename_i span eq heq
    exact (text ⟨_,eq⟩).elim
  apply (fetch numbers dimensions live).thenCall
  · intro t call here
    simp only [readOne,call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    exact execute numbers dimensions here
  · intro t reason stop
    simp [readOne,stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]


theorem checked_application (active : eval.steps.arithmetic_step op vs.len = ok true)
    (rep : ValuesRep nodes heap vs xs) (bounded : ∀ z ∈ xs, z.DimBounded)
    (result : ∀ z, Op.apply δRust op.toIr xs = some (.ok z) → z.DimBounded)
    (ordinary : eval.outcomes.applied_to heap op vs = ok out)
    (defined : out ≠ .Undefined) : ApplicationRead heap op vs out := by
  match h : vs.val with
  | [i] =>
    have single : ordinaryStep op.toIr → exactUnary op := by
      have len : vs.len = 1#usize := by apply usize_ext; simp [h]
      rw [len] at active
      cases op <;> simp [eval.steps.arithmetic_step,ordinaryStep,ir.syntax.Op.toIr,exactUnary] at active ⊢
    simp only [ValuesRep,h,List.map_cons,List.map_nil] at rep
    cases rep with
    | cons left tail =>
    cases tail
    exact checked_single single h left (bounded _ List.mem_cons_self) ordinary defined
  | [i,j] =>
    have test : op ≠ .Is := by rintro rfl; simp [eval.steps.arithmetic_step] at active
    have len := rep.length_eq
    simp only [h,List.length_map,List.length_cons,List.length_nil] at len
    obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp len.symm
    exact checked_pair test h rep bounded result ordinary defined
  | [] | _ :: _ :: _ :: _ =>
    rw [applied_other heap op (by simp [h]) (by simp [h])] at ordinary
    exact (defined (ok_injective ordinary).symm).elim

end Lemma.Link.F1
