module
public import Proofs.Query.SearchBranch
public import Proofs.Query.RustSearchNode

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom HeapSpec Lemma.eval QuerySearch eval.query.table eval.query.astep
open Lemma.Link.WorldEnsure (from_halt)

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {L : LoopEnv} {look : Look} {target : outcome.Place} {h : heap.Heap}
    {memo : outcome.Memo} {cursor : Usize} {node : ir.program.Node}

/-- The two checked evaluator entry points at a search node. The supplied
input path uses the paths already followed by the search. -/
def searchOperation (host : storage.Storage M) (state : M) (look : Look) (h : heap.Heap)
    (memo : outcome.Memo) (target : outcome.Place) (cursor : Usize) (node : ir.program.Node) :=
  match node with
  | .Given l fallback => paths.try_known_given host look.ctx h memo ⟨target,cursor⟩
      (l,fallback) look.reps.followed.known state
  | _ => stacks.try_operation host look.ctx h memo ⟨target,cursor⟩ true state

theorem resume_operation (host : storage.Storage M) (state : M)
    (atNode : look.ctx.program.exprs.nodes.val[target.expr.val]? = some node)
    (check : eval.query.table.rule_room look.ctx h memo target = ok (.Ok ()))
    {r : core.result.Result outcome.Stepped storage.Stop} {next : M} {dst : heap.Heap}
    (call : searchOperation host state look h memo target cursor node = ok (r,dst,next)) :
    SearchStep.Blanket.resume host state look h memo target cursor = (do
      match r with
      | .Err reason => ok (.Err (.Stop reason),next,dst)
      | .Ok s =>
        let size ← eval.query.table.room dst.cells.len
        match size with
        | .Ok _ => ok (.Ok s,next,dst)
        | .Err reason => ok (.Err reason,next,dst)) := by
  simp only [SearchStep.Blanket.resume,check,core.result.Result.Insts.CoreOpsTry.branch,
    bind_ok,vec_index_ok atNode]
  conv_lhs =>
    arg 1
    tactic =>
      refine Eq.trans (b := ok (next,dst,r)) ?_ rfl
      cases node <;> simp only [searchOperation] at call <;> simp only [call,bind_ok,uncurry]
  cases r with
  | Err =>
    simp [uncurry,lists.allocated,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok =>
    simp only [uncurry,bind_ok,lists.allocated]
    congr 1
    funext answer
    cases answer <;> simp only [bind_ok,from_halt]

theorem resume_checked {Q : List Event → Prop} (empty : Q [])
    (atNode : look.ctx.program.exprs.nodes.val[target.expr.val]? = some node)
    {r : core.result.Result outcome.Stepped Halt} {out : heap.Heap}
    (direct : concrete_step look h memo target cursor = ok (r,out))
    (operation : eval.query.table.rule_room look.ctx h memo target = ok (.Ok ()) →
      ∀ s dst, nodeRunFrom look h memo target cursor = ok (s,dst) →
      ∀ state prior, live state prior → Passed m prior →
      ∃ xs, Q xs ∧ ∃ mid,
        (live mid (prior ++ xs) ∧ Passed m (prior ++ xs) ∧
          searchOperation host state look h memo target cursor node = ok (.Ok s,dst,mid)) ∨
        ∃ reason partialHeap, searchOperation host state look h memo target cursor node =
          ok (.Err reason,partialHeap,mid) ∧ GrowthStop m (prior ++ xs) reason) :
    ResumeWrites (SearchStep.Blanket host) m live look target h memo cursor Q := by
  intro state prior here paid
  have original := direct
  rw [concrete_step_from atNode] at direct
  obtain ⟨status,check,after⟩ := (bind_eq_ok ..).mp direct
  cases status with
  | Err reason =>
    cases ok_injective after
    refine ⟨[],empty,state,.inl ⟨by simpa using here,by simpa using paid,?_⟩⟩
    intro answer dst run
    cases ok_injective (original.symm.trans run)
    simp only [SearchStep.Blanket.resume,check,core.result.Result.Insts.CoreOpsTry.branch,
      bind_ok,from_halt]
  | Ok u =>
    obtain ⟨⟨s,dst⟩,plain,after⟩ := (bind_eq_ok ..).mp after
    obtain ⟨xs,space,mid,⟨active,pass,save⟩ | ⟨reason,partialHeap,save,stop⟩⟩ :=
      operation check s dst plain state prior here paid
    · refine ⟨xs,space,mid,.inl ⟨active,pass,?_⟩⟩
      intro answer final eq
      cases ok_injective (original.symm.trans eq)
      change SearchStep.Blanket.resume host state look h memo target cursor = _
      rw [resume_operation host state atNode check save]
      obtain ⟨status,room,post⟩ := (bind_eq_ok ..).mp after
      cases status <;> cases ok_injective post <;> simp [room]
    · exact ⟨xs,space,mid,.inr ⟨reason,partialHeap,resume_operation host state atNode check save,stop⟩⟩

end Lemma.Ir.Execution
