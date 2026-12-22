module
public import Proofs.F1.ApplicationStorage

/-! The first step reads two heap cells. Further steps borrow the
running operand and only read the next cell. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir Ir.Execution F1 HeapSpec

def foldApplied (heap : eval.heap.Heap) (op : ir.syntax.Op) (m : primitives.Operand) (v : Usize) :
    Result primitives.Applied := do
  let (r,_) ← eval.lists.try_fold_step
    (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer U32)
    (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer (Usize × I64)) heap op m v ()
  plan.types.copied r

theorem fold_step_call (heap : eval.heap.Heap) (op : ir.syntax.Op) (m : primitives.Operand) (v : Usize) :
    foldApplied heap op m v = (do
      let arg ← eval.cells.operand_of heap v
      match arg with
      | none => ok .Undefined
      | some a => primitives.apply op (Array.to_slice (Array.make 2#usize [m,a]))) := by
  simp only [foldApplied,eval.lists.try_fold_step,eval.cells.operand_of,
    Std.bind_assoc,uncurry]
  congr 1
  funext t
  obtain ⟨r,⟨⟩⟩ := t
  cases r with
  | Err => simp [plan.types.copied,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  | Ok a => cases a <;> simp [plan.types.copied,core.result.Result.Insts.CoreOpsTry.branch,
      apply_pair,primitives.binary,uncurry]

theorem foldApplied.direct {heap : eval.heap.Heap} {op : ir.syntax.Op} {a : primitives.Operand}
    {v : Usize} {out} (done : foldApplied heap op a v = ok out) :
    eval.lists.try_fold_step
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer U32)
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer (Usize × I64)) heap op a v () =
      ok (.Ok out,()) := by
  unfold foldApplied at done
  obtain ⟨⟨r,⟨⟩⟩,call,eq⟩ := (bind_eq_ok ..).mp done
  cases r
  · cases ok_injective eq
    exact call
  · simp [uncurry,plan.types.copied] at eq

theorem fold_read {nodes : List ir.program.Node} {heap : eval.heap.Heap} {op : ir.syntax.Op}
    {x y : Value} {v : Usize} {a : primitives.Operand} {out : primitives.Applied}
    (noPower : op ≠ .Pow) (noText : op ≠ .Is)
    (left : OperandOf x a) (right : ValueRep nodes heap v.val y)
    (bounded : ∀ z ∈ [x,y], z.DimBounded)
    (result : ∀ z, Op.apply δRust op.toIr [x,y] = some (.ok z) → z.DimBounded)
    (ordinary : foldApplied heap op a v = ok out) (defined : out ≠ .Undefined) :
    ∃ events, (∀ stride, FoldApplication stride (2 * measureLimit) (events stride)) ∧
      PrimitiveResult (fun limbs dims => eval.lists.try_fold_step limbs dims heap op a v)
        out events := by
  rw [fold_step_call] at ordinary
  obtain ⟨arg,get,computation⟩ := (bind_eq_ok ..).mp ordinary
  cases arg with
  | none => exact (defined (ok_injective computation).symm).elim
  | some b =>
    obtain ⟨read,rep⟩ := checked_operand right get
    simp only [apply_pair] at computation
    obtain ⟨_,empty,writes,charge,compute⟩ := arithmetic_pair noPower noText left rep bounded result computation defined
    obtain ⟨reads,cost,fetch⟩ := read.cost empty
    obtain ⟨_,_,_,_,la,_⟩ := left
    obtain ⟨_,_,_,_,lb,_⟩ := rep
    refine ⟨fun stride => reads stride ++ writes stride,
      fun stride => .next (by omega) (cost stride) (charge stride),?_⟩
    intro M trace limbs dims state prior stride numbers dimensions live
    dsimp only
    rw [← List.append_assoc]
    apply (fetch numbers dimensions live).thenCall
    · intro t call here
      simp only [eval.lists.try_fold_step,call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      exact compute numbers dimensions here
    · intro t reason stop
      simp [eval.lists.try_fold_step,stop,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

end Lemma.Link.Lists
