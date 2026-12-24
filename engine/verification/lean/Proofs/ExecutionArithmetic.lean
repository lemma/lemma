module
public import Proofs.ExecutionArithmeticCall

/-! A primitive can report a failed requirement after the calculation
has already interned the rejected operand. The subject, source and
violation retain the calculation's entire allocation history. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom F1

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {c : Ctx} {Φ : Frame}
    {ctx : context.Ctx} {f : Usize} {op : ir.syntax.Op} {vs : Slice Usize}
    {xs : List Value} {answer : outcome.Outcome}

inductive ArithmeticCost (op : Op) (bound : Nat) : List Event → Prop where
  | evaluated {events} : ArithmeticCharge op bound events → ArithmeticCost op bound events
  | failed {n k before after} : op ≠ .not → n ≤ bound + 1 → DiagnosticWidth op k →
      ArithmeticCharge op bound before → StrictWrites n k after → ArithmeticCost op bound (before ++ after)

theorem ArithmeticCost.layout {bits work bound events op} (cost : ArithmeticCost op bound events)
    (width : bits = Usize.numBits) (le : bound ≤ work)
    (cells : (work + 1) * 96 < 2 ^ (bits - 1))
    (fault : op ≠ .not → (work + 4) * 96 < 2 ^ (bits - 1)) : Addressable bits events := by
  cases cost with
  | evaluated charge => exact charge.layout width le cells
  | failed active n small charge tail =>
    have := small.1
    have := fault active
    have := arithmetic_dimensions width
    exact (charge.layout width le cells).append (tail.layout (work := work + 1)
      (by omega) (by omega) (by omega) (by omega))

def ArithmeticInputs (op : ir.syntax.Op) (values : List Value) : Prop :=
  (∀ v ∈ values, v.DimBounded) ∧
    ∀ v, Op.apply δRust op.toIr values = some (.ok v) → v.DimBounded

def PrimitiveSide (entries : List Entry) (Φ : Frame) (op : ir.syntax.Op) (args : List Expr) : Prop :=
  ∀ os vals, Gets (Memo.ofEntries entries) (args.map fun e => (⟨Φ,e⟩ : Place)) os →
    os.mapM Outcome.value? = some vals → ArithmeticInputs op vals

theorem primitive_side {entries : List Entry} {args : List Expr} {π : Place}
    (δ : c.δ = δRust) (side : StepSide c (Memo.ofEntries entries) π)
    (form : π.expr = .prim op.toIr args) : PrimitiveSide entries π.frame op args := by
  intro os vals gets values
  have data := side.prim _ _ form os vals gets values
  refine ⟨data.1,fun v eq => data.2 (.val v) ?_⟩
  unfold primOut
  rw [δ,eq]
  rfl

theorem StrictHost.primitive (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h)
    (frame : FrameRep ctx.program.exprs.nodes.val h f.val Φ)
    (room : h.cells.val.length + 5 ≤ Usize.max)
    (active : steps.arithmetic_step op vs.len = ok true)
    (rep : ValuesRep ctx.program.exprs.nodes.val h vs xs) (data : ArithmeticInputs op xs)
    (ordinary : outcomes.prim_out ctx h f op vs = ok (some answer,out)) :
    ∃ writes, ArithmeticCost op.toIr h.cells.val.length writes ∧ ∃ next,
      (outcomes.try_prim_out host ctx h f op vs state = ok (.Ok answer,out,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, outcomes.try_prim_out host ctx h f op vs state =
        ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap ctx.program.exprs.nodes.val partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  unfold outcomes.prim_out at ordinary
  obtain ⟨⟨value,dst⟩,execute,finish⟩ := (bind_eq_ok ..).mp ordinary
  have defined : value ≠ .Undefined := by rintro rfl; simp [uncurry] at finish
  obtain ⟨_,charge,t,⟨call,alive,pass,ready,grow⟩ | ⟨reason,denied,stop⟩⟩ :=
    b.application width here paid wf.2.2.1 (by omega) active rep data.1 data.2 execute defined f
  case inr =>
    refine ⟨_,.evaluated charge,t,.inr ⟨reason,h,?_,heapExtends_refl _,wf.2.2.1,stop⟩⟩
    unfold applyCall at denied
    simp [outcomes.try_prim_out,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  unfold applyCall at call
  simp only [outcomes.try_prim_out,call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  cases value with
  | Undefined => contradiction
  | Value id =>
    cases ok_injective finish
    exact ⟨_,.evaluated charge,t,.inl ⟨rfl,alive,pass⟩⟩
  | Fails req =>
    simp only [uncurry] at finish
    obtain ⟨⟨o,d⟩,raise,eq⟩ := (bind_eq_ok ..).mp finish
    cases ok_injective eq
    obtain ⟨opNe,_,_,small,cause⟩ := ready
    have size := grow.2.2.1
    obtain ⟨_,tail,next,attempt⟩ := b.raise_single width alive pass
      (Lemma.Machine.ctxRep_mono grow.1 wf env) (Lemma.Machine.wfCtx_mono grow.1 grow.2.1 wf)
      (heapExtends_frame grow.1 frame) (by omega) cause raise
    refine ⟨_,.failed opNe size small charge tail,next,?_⟩
    rw [← List.append_assoc]
    rcases attempt with ⟨okCall,grants⟩ | ⟨reason,partialHeap,fail,ext,valid,stop⟩
    · exact .inl ⟨okCall,grants⟩
    · exact .inr ⟨reason,partialHeap,fail,heapExtends_trans grow.1 ext,valid,stop⟩

/-- A strict call can stop in the operand buffers, construct a list or apply an operator. -/
inductive StrictCost (bound count limit : Nat) (action : steps.StrictAction) : List Event → Prop where
  | basic {writes} : StrictWrites bound count writes → StrictCost bound count limit action writes
  | joined {before writes n} : (action = .Append ∨ action = .Top) →
      StrictWrites bound count before → n ≤ limit + limit →
      Collection (bound + 2 * n) n 8 writes →
      StrictCost bound count limit action (before ++ writes)
  | applied {op before writes} : action = .Primitive op → arithmeticArity op.toIr count →
      StrictWrites bound count before → ArithmeticCost op.toIr bound writes →
      StrictCost bound count limit action (before ++ writes)

theorem StrictCost.plain {bound count limit action writes}
    (cost : StrictCost bound count limit action writes)
    (kind : ¬ (action = .Append ∨ action = .Top ∨ ∃ op, action = .Primitive op)) :
    StrictWrites bound count writes := by
  cases cost with
  | basic b => exact b
  | joined eq => exact (kind (eq.imp_right Or.inl)).elim
  | applied eq => exact (kind (.inr (.inr ⟨_,eq⟩))).elim

end Lemma.Ir.Execution
