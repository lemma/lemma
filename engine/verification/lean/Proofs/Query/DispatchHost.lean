module
public import Proofs.Query.SearchReturn
public import Proofs.Query.RustAStep
public import Proofs.Query.SizeAStepAt
public import Proofs.Query.SearchBudget

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Link.QuerySearch Lemma.Ir Lemma.Ir.AbsStep Lemma.Machine
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Execution
open Lemma.Link.QueryTable Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.eval eval.query.astep Lemma.Link.PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Lemma.Ir.Execution.Machine}
    {live : M → List Event → Prop} {state : M} {prior : List Event}
    {word place dense witness entry : Usize}

/-- All operations, including the final conversion of a search, see the same host. -/
abbrev hostDispatch (host : storage.Storage M) :=
  try_abstract_step (SearchBuffer.Blanket host) (SearchStep.Blanket host)
    (cells.FrameBuffer.Blanket host) (cells.RowBuffer.Blanket host)
    (steps_lists.FindBuffer.Blanket host) (plan.premises.TableBuffer.Blanket outcome.Place host)
    (plan.premises.TableBuffer.Blanket U32 host) (plan.typing.Slot.Blanket query.table.Rep host)
    (plan.typing.Slot.Blanket Bool host) (plan.typing.Slot.Blanket Candidate host)
    (plan.typing.Slot.Blanket outcome.Entry host)

/-- Host laws shared by the search branches of the abstract step. -/
structure DispatchHost (host : storage.Storage M) (m : Lemma.Ir.Execution.Machine)
    (live : M → List Event → Prop) (word place dense witness entry : Usize) (π : Place) where
  choices : ChoiceHost host m live word place dense witness
  strict : StrictHost host m live
  merge : MergeHost host m live word entry
  entries : FreshHost outcome.Entry host m live dense
  width : m.bits = Usize.numBits
  physical : ∀ state prior, live state prior → StepBuffers host m state prior
  retains : ∀ state prior next n writes, live state prior →
    StepAction host m state prior next π n writes none → Passed m (prior ++ writes) →
    live next (prior ++ writes)

variable {w : Late.World} {w₀ : World} {A : Annotations} {S : Start}
    {ctx : context.Ctx} {rr : ReadReps} {h : heap.Heap} {gv : List Place}
    {R : Place → ARec} {loc : outcome.Place} {π : Place} {N W L C U : Nat}
    {more : alloc.vec.Vec outcome.Place}

set_option maxHeartbeats 850000 in
theorem StepAt.checked_plain (H : StepAt w w₀ A S ctx rr h gv R loc π N W L C)
    (b : DispatchHost host m live word place dense witness entry π)
    (limits : SearchLimits w.ctx π m.bits word place dense witness
      h.cells.val.length 0 more.val.length N L U)
    (here : live state prior) (paid : Passed m prior) (hmore : more.val.length ≤ heapRoom)
    {n : ir.program.Node} {mode : eval.query.astep.Mode}
    (hel : is_element ctx h loc = ok false)
    (hnode : ctx.program.exprs.nodes.val[loc.expr.val]? = some n)
    (hs : searchNode n = some mode) (hk : AbsStep.Searched π.expr)
    (hng : ∀ l fb, π.expr ≠ .given l fb) (hnp : ∀ e l ds ty, π.expr ≠ .project e l ds ty)
    (hm : modeOf' mode = modeOf π.expr)
    (hc : modeOf' mode = .cond → ∃ d bs ty, π.expr = .choose d bs ty) :
    hostDispatch host ctx h rr loc more state ⦃ OperatorEnded m live prior
      (fun r => abstract_step ctx h rr loc more = ok r ∧
        AStepPost ctx.program.exprs.nodes.val w A h gv π more r) ⦄ := by
  have P := searchAt_plain H.reps H.place hk hng hm
  have room := H.bounds.search_space P ⟨H.seen,hc,H.sets,by simp⟩ H.made (more := more) limits
  have done := checked_search_return P hk hnp hm (H.world.sufficient _ _ hk)
    (pinnedF_nil _ _ _) more paid (Array.to_slice (Std.Array.empty outcome.Entry))
    (b.choices.checked_search b.strict b.merge b.entries b.width here paid P _ more
      (by simp [Array.to_slice, Std.Array.empty]) hmore room b.physical b.retains)
  simp only [dispatch_eq,stepView,hel,Bool.false_eq_true,↓reduceIte,bind_ok,
    s1_node_index ctx loc _ hnode]
  unfold hostDispatch try_abstract_step
  rw [hel,bind_ok]
  simp only [Bool.false_eq_true,↓reduceIte]
  rw [s1_node_index ctx loc _ hnode,bind_ok]
  cases n <;> simp only [searchNode,reduceCtorEq,Option.some.injEq] at hs <;> subst hs <;>
    simp only [try_fold_operands,Std.uncurry_apply_pair,bind_ok,lists.allocated,
      QueryWorld.branch_ok',lift,nodeAnswer,plainAnswer,plan.types.copied] <;>
    exact done

open Lemma.Link.Follow

theorem StepAt.checked_given {Φ : Ir.Frame} {l : Nat} {fb : Option Expr}
    (H : StepAt w w₀ A S ctx rr h gv R loc ⟨Φ,.given l fb⟩ N W L C)
    (b : DispatchHost host m live word place dense witness entry ⟨Φ,.given l fb⟩)
    (limits : SearchLimits w.ctx ⟨Φ,.given l fb⟩ m.bits word place dense witness
      h.cells.val.length rr.followed.met.val.length more.val.length N L U)
    (here : live state prior) (paid : Passed m prior) (hmore : more.val.length ≤ heapRoom)
    {label : Usize} {fallback : Option Usize}
    (hel : is_element ctx h loc = ok false)
    (hnode : ctx.program.exprs.nodes.val[loc.expr.val]? = some (.Given label fallback)) :
    hostDispatch host ctx h rr loc more state ⦃ OperatorEnded m live prior
      (fun r => abstract_step ctx h rr loc more = ok r ∧
        AStepPost ctx.program.exprs.nodes.val w A h gv ⟨Φ,.given l fb⟩ more r) ⦄ := by
  obtain ⟨es,P,pinned,roots⟩ := given_searchAt H.world H.reps H.place H.known
  have room := H.bounds.search_space P ⟨H.seen,(fun h => nomatch h),H.sets,
    fun e he => ⟨(roots e he).1, (roots e he).2 _ (Late.madeCheck_world H.seen.table)⟩⟩
    H.made (more := more) limits
  simp only [dispatch_eq,stepView,hel,Bool.false_eq_true,↓reduceIte,bind_ok,
    s1_node_index ctx loc _ hnode]
  unfold hostDispatch try_abstract_step
  rw [hel,bind_ok]
  simp only [Bool.false_eq_true,↓reduceIte]
  rw [s1_node_index ctx loc _ hnode,bind_ok]
  simp only [try_fold_operands,Std.uncurry_apply_pair,bind_ok,lists.allocated,QueryWorld.branch_ok',nodeAnswer,plan.types.copied]
  exact checked_search_return P trivial (fun _ _ _ _ h => nomatch h) rfl
    (H.world.sufficient _ _ trivial) pinned more paid (alloc.vec.Vec.deref rr.followed.met)
    (b.choices.checked_search b.strict b.merge b.entries b.width here paid P _ more
      (deref_val rr.followed.met) hmore room b.physical b.retains)

theorem checked_element (P : RepsAt w A ⟨ctx,rr⟩ h gv R)
    (b : MergeHost host m live word entry) (width : m.bits = Usize.numBits)
    (here : live state prior) (paid : Passed m prior)
    (start : 16 * 8 < 2 ^ (m.bits - 1))
    (hel : π.IsElement) (hie : is_element ctx h loc = ok true) :
    hostDispatch host ctx h rr loc more state ⦃ OperatorEnded m live prior
      (fun r => abstract_step ctx h rr loc more = ok r ∧
        AStepPost ctx.program.exprs.nodes.val w A h gv π more r) ⦄ := by
  unfold hostDispatch try_abstract_step
  rw [hie,bind_ok]
  simp only [↓reduceIte]
  obtain ⟨xs,cost,s,⟨g,call,active,grants,direct⟩ | ⟨reason,no,stop⟩⟩ :=
    b.gather_start width here paid
  all_goals have ax := cost.layout (bits := m.bits) (by omega) start
  case inr =>
    simp only [no,uncurry,bind_ok,lists.allocated,QueryWorld.branch_err',
      QueryWorld.from_residual_err',spec_ok]
    exact OperatorEnded.refused ax paid stop
  have done := astep_element (A := A) (rr := rr) (gv := gv) (w := w) (more := more)
    hel hie P.env.wf.2.2.1 P.env.small
  rw [dispatch_eq] at done
  unfold stepView at done
  obtain ⟨answer,result,_⟩ := spec_imp_exists (gathered_into_result_spec g)
  simp only [hie,bind_ok,↓reduceIte,direct,result,spec_ok] at done
  simp only [call,uncurry,bind_ok,lists.allocated,QueryWorld.branch_ok',result,spec_ok]
  refine ⟨xs,ax,.inl ⟨active,grants,?_,done⟩⟩
  rw [dispatch_eq]
  simp only [stepView,hie,bind_ok,↓reduceIte,direct,result]

end Lemma.Size
