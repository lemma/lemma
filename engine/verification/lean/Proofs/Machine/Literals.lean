module
public import Proofs.ExecutionSchedule
public import Proofs.Machine.NamedProof

/-! The three scalar literal cases in the checked evaluator. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.eval Lemma.Ir.Execution
open Lemma.Link Lemma.Ir HeapSpec

/-- The borrowed draft in a checked step is the same one that the pure
step interns. In particular a rational needs no temporary clone. -/
theorem literal_step {M : Type} (host : storage.Storage M) (state : M) (s : stacks.PlaceStack)
    (ctx : context.Ctx) (h : heap.Heap) (memo : outcome.Memo)
    (np : paths.NamedPaths) (p : stacks.Pending) (keep : Bool)
    {e : Expr} {limit : Nat} (valid : WfHeap ctx.program.exprs.nodes.val h)
    (room : h.cells.val.length + 2 ≤ Usize.max)
    (expr : ExprRep ctx.program.exprs.nodes.val p.place.expr.val e)
    (numeric : ∀ q, e = .number q → Fits q)
    (size : literalWords e = some limit) :
    ∃ d length id dst, Literal d length limit ∧ h.intern d = ok (id,dst) ∧
      np.step ctx h memo p.place p.cursor keep = ok
        (.Ok (.Done (alloc.vec.Vec.new outcome.Place) (.Val id)),np,dst) ∧
      ∀ result out next, literalCall host state h d length = ok (result,out,next) →
        stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step host ⟨s,state⟩ ctx h memo np p keep =
          ok ((match result with
            | .Ok k => core.result.Result.Ok (.Done (alloc.vec.Vec.new outcome.Place) (.Val k))
            | .Err reason => core.result.Result.Err reason),⟨s,next⟩,out,np) := by
  cases expr <;> simp only [literalWords,Option.some.injEq,reduceCtorEq] at size
  case boolean b node =>
    subst limit
    obtain ⟨id,dst,ordinary,_⟩ := s1_value_bool valid room b
    refine ⟨_,_,id,dst,.boolean b,ordinary,named_step_plain node (by intros; contradiction) ?_,?_⟩
    · simp [steps.step_with_reads,vec_index_ok node,ordinary,uncurry]
    · intro result out next run
      change h.try_bare host (.Bool b) state = _ at run
      cases result <;> simp [stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step,
        stacks.VisitBuffer.Blanket.visit,stacks.try_operation,
        vec_index_ok node,heap.Heap.try_bool,run,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  case text v ps points node =>
    subst limit
    have count : v.deref.len.val ≤ ps.length := by simp [← points,deref_val]
    obtain ⟨id,dst,ordinary,_⟩ := s1_value_text valid room v.deref ps (by rw [deref_val,points])
    refine ⟨_,_,id,dst,.words (.text v.deref) count,ordinary,
      named_step_plain node (by intros; contradiction) ?_,?_⟩
    · simp [steps.step_with_reads,vec_index_ok node,ordinary,uncurry]
    · intro result out next run
      change h.try_payload U32.Insts.Lemma_irEvalHeapPayload host (.Text v.deref) v.deref.len state = _ at run
      cases result <;> simp [stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step,
        stacks.VisitBuffer.Blanket.visit,stacks.try_operation,
        vec_index_ok node,heap.Heap.try_text,run,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  case number r q wf value sized node =>
    subst limit
    have number := Rational.valid_iff.mpr ⟨wf,numeric _ (congrArg Expr.number value.symm)⟩
    obtain ⟨id,dst,ordinary,_⟩ := s1_value_num valid room r number
    have plain := named_step_plain (n := np) (ctx := ctx) (memo := memo) (place := p.place)
      (k := p.cursor) (keep := keep) (heap := h) (heap1 := dst)
      (s := .Done (alloc.vec.Vec.new outcome.Place) (.Val id)) node (by intros; contradiction)
      (by simp [steps.step_with_reads,vec_index_ok node,rational_clone_eq,ordinary,uncurry])
    rw [cells.value_num,number_draft_eq,bind_ok] at ordinary
    cases r with
    | Small x =>
      refine ⟨_,_,id,dst,.small x,ordinary,plain,?_⟩
      intro result out next run
      change h.try_bare host (.Num (.Small x)) state = _ at run
      cases result <;> simp [stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step,
        stacks.VisitBuffer.Blanket.visit,stacks.try_operation,
        vec_index_ok node,heap.Heap.try_number,heap.Heap.try_numeric,number_draft_eq,numDraft,run,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Large parts =>
      obtain ⟨count,sum,length,le⟩ := large_count number
      refine ⟨_,_,id,dst,.words (.number parts.negative _ _ length) le,ordinary,plain,?_⟩
      intro result out next run
      change h.try_payload U32.Insts.Lemma_irEvalHeapPayload host (.Num (.Large parts.negative parts.numerator.limbs.deref
        parts.denominator.limbs.deref)) count state = _ at run
      cases result <;> simp [stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step,
        stacks.VisitBuffer.Blanket.visit,stacks.try_operation,
        vec_index_ok node,heap.Heap.try_number,heap.Heap.try_numeric,number_draft_eq,numDraft,sum,lift,run,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

end Lemma.Machine
