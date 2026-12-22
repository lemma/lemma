module
public import Proofs.ExecutionFoldFinish

/-! The translated loop has one exit for exhaustion and one for the
first failed operator. Neither reads a later operand. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lists

variable {M : Type} {host : storage.Storage M} {b : lists.FoldBuffer M}
    {state next : M} {h : heap.Heap} {op : ir.syntax.Op} {vs : Slice Usize}
    {made : Option primitives.Operand} {i acc id : Usize}

abbrev foldIteration (b : lists.FoldBuffer M) (ctx : context.Ctx) (h : heap.Heap) (f : Usize)
    (op : ir.syntax.Op) (acc : Usize) (vs : Slice Usize) :=
  lists.try_fold_out_loop.body b ctx.program ctx.annotations ctx.tables ctx.request h f op acc vs

def foldApply (b : lists.FoldBuffer M) (h : heap.Heap) (op : ir.syntax.Op) (acc : Usize)
    (made : Option primitives.Operand) (id : Usize) (state : M) : CopyTrace.Call primitives.Applied M :=
  match made with
  | none => b.first state h op (Array.to_slice (Array.make 2#usize [acc,id]))
  | some a => lists.try_fold_step
      b.cellsOperandBufferInst.unitsAmountBufferInst.planpremisesTableBufferSelfU32Inst
      b.planpremisesTableBufferSelfPairUsizeI64Inst h op a id state

theorem fold_direct {ap events}
    (call : PrimitiveResult (FoldCompute h op acc made id) ap events) :
    foldApply directFold h op acc made id () = ok (.Ok ap,()) := by
  have raw := call.direct
  cases made with
  | none =>
    simp only [FoldCompute] at raw
    simp [foldApply,plan.occurrences.Direct.Insts.Lemma_irEvalListsFoldBuffer.first,
      outcomes.applied_to,raw,uncurry,plan.types.copied]
  | some a => exact raw

theorem fold_host (host : storage.Storage M) :
    foldApply (lists.FoldBuffer.Blanket host) h op acc made id state =
      FoldCompute h op acc made id (plan.premises.TableBuffer.Blanket U32 host)
        (plan.premises.TableBuffer.Blanket (Usize × I64) host) state := by
  cases made <;> rfl

def FoldLimit (b : lists.FoldBuffer M) : Prop :=
  ∀ t h op ids, b.fault t h op ids .BeyondExact = ok (.Ok (.WithinExactLimit op),t,h)

theorem direct_limit : FoldLimit directFold := by
  intro t h op ids
  simp [plan.occurrences.Direct.Insts.Lemma_irEvalListsFoldBuffer.fault,primitive_requirement,uncurry]

theorem host_limit (host : storage.Storage M) : FoldLimit (lists.FoldBuffer.Blanket host) := by
  intro t h op ids
  simp [lists.FoldBuffer.Blanket.fault,outcomes.try_cause_requirement,uncurry]

theorem fold_denied {reason : storage.Stop} (ctx : context.Ctx) (f : Usize)
    (more : i < vs.len) (get : Slice.index_usize vs i = ok id)
    (read : foldApply b h op acc made id state = ok (.Err reason,next)) :
    foldIteration b ctx h f op acc vs state made i = ok (.done (.Err reason,h,next)) := by
  cases made <;> simp only [foldApply] at read <;>
    simp [foldIteration,lists.try_fold_out_loop.body,more,get,lift,read,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

theorem fold_continues {a : primitives.Operand} (ctx : context.Ctx) (f : Usize)
    (more : i < vs.len) (get : Slice.index_usize vs i = ok id)
    (read : foldApply b h op acc made id state = ok (.Ok (.Done a),next)) :
    foldIteration b ctx h f op acc vs state made i = (do
      let j ← i + 1#usize
      ok (.cont (next,some a,j))) := by
  cases made <;> simp only [foldApply] at read <;>
    simp [foldIteration,lists.try_fold_out_loop.body,more,get,lift,read,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch]

theorem fold_exhausted (ctx : context.Ctx) (f : Usize)
    (last : ¬ i < vs.len) :
    foldIteration b ctx h f op acc vs state made i = (do
      let r ← finishFold b ctx h f op acc made false state
      ok (.done r)) := by
  cases made with
  | none => simp [foldIteration,lists.try_fold_out_loop.body,last,finishFold,savedOperand,uncurry]
  | some a =>
    simp only [foldIteration,lists.try_fold_out_loop.body,last,ite_false,finishFold,savedOperand,
      Std.bind_assoc]
    congr 1
    funext y
    obtain ⟨r,t,d⟩ := y
    cases r <;> simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

theorem fold_failed (ctx : context.Ctx) (f : Usize) (fault : FoldLimit b)
    (more : i < vs.len) (get : Slice.index_usize vs i = ok id)
    (read : foldApply b h op acc made id state = ok (.Ok (.Fault .BeyondExact),next)) :
    foldIteration b ctx h f op acc vs state made i = (do
      let r ← finishFold b ctx h f op acc made true next
      ok (.done r)) := by
  unfold FoldLimit at fault
  cases made <;> simp only [foldApply] at read <;>
    simp only [foldIteration,lists.try_fold_out_loop.body,more,ite_true,get,lift_ok,read,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,finishFold,savedOperand,bind_ok,Std.bind_assoc,fault]
  case' some =>
    congr 1
    funext y
    obtain ⟨r,t,d⟩ := y
    cases r <;> simp [uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  all_goals
    congr 1
    funext z
    obtain ⟨r,t,d⟩ := z
    cases r <;> simp [uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

end Lemma.Ir.Execution
