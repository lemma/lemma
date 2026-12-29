module
public import Proofs.Query.GlobalRetryChecked
public import Proofs.Query.ReturnChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family Lemma.Size

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize}
    {bound : Nat} {nodes : List ir.program.Node} {c : Ctx}
    {π : Place} {pi : eval.outcome.Place}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {C : Caps} {ctx : context.Ctx} {S : Start} {P fee : Nat} {rt : Rate}

/-- A closure visit pays for the copy from what remains after finishing the
    operand. This includes visits for which the operand was already finished. -/
theorem RecordHost.closure_record (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (V : WideEnv C ctx nodes c S P rt fee) (visit : VisitCalls host m live C ctx nodes c S P rt bound)
    (R : Rest C ctx nodes c S W heap ps) (hp : PlaceRep nodes heap pi π)
    (good : Late.GoodP (wide c) c.ann π) (made : Late.MadeP (wide c) c.ann S π)
    (space : 18 * (owed c S P rt fee W heap ps + 1) + 1 ≤ bound)
    (active : live state prior) (pass : Passed m prior) :
    W.try_record (RoundBuffer.Blanket host) heap pi state ⦃ r =>
      WorldEnded m live prior id (W.record heap pi) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  refine b.return_record layout (stage_wide V.setup) V.rep V.step R.rep wide_calm R.wf hp good pass
    ?_ (visit R hp made (by unfold owed at space; omega) active pass)
  intro i t g run
  obtain ⟨after,_,smaller,_⟩ := (post_iff.mp (ensure_owed V R hp made) _ run).2 i rfl
  dsimp only at smaller
  have := held_le_owed (c := c) (S := S) (P := P) (rt := rt) (b := fee) t g after
  omega

open plan.occurrences.Direct.Insts

/-- After ensure, the traversal pays for the read IDs and way IDs alone.
If the second copy is refused its history includes the first copy. -/
theorem RecordHost.closure_dependencies (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (V : WideEnv C ctx nodes c S P rt fee) (visit : VisitCalls host m live C ctx nodes c S P rt bound)
    (R : Rest C ctx nodes c S W heap ps) (hp : PlaceRep nodes heap pi π)
    (made : Late.MadeP (wide c) c.ann S π)
    (space : 18 * (owed c S P rt fee W heap ps + 1) + 1 ≤ bound)
    (active : live state prior) (pass : Passed m prior) :
    W.try_dependencies (RoundBuffer.Blanket host) heap pi state ⦃ r =>
      WorldEnded m live prior id
        (W.try_dependencies Lemma_irEvalQueryWorldRoundBuffer heap pi ())
        (r.1,(r.2.1,r.2.2.1,()),r.2.2.2) ⦄ := by
  unfold eval.query.world.World.try_dependencies
  rw [try_ensure_direct]
  refine spec_bind (visit R hp made (by unfold owed at space; omega) active pass) ?_
  rintro ⟨r,t,g,s⟩ ⟨xs,ax,ans⟩
  dsimp only at ans ⊢
  rcases ans with ⟨here,paid,run⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,WorldId.from_err,spec_ok,id]
    exact .stopped pass ax stop rfl
  simp only [run,uncurry,bind_ok]
  cases r with
  | Err reason =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WorldId.from_err,spec_ok]
    exact .granted ax here paid rfl
  | Ok i =>
    obtain ⟨after,_,smaller,_⟩ := (post_iff.mp (ensure_owed V R hp made) _ run).2 i rfl
    dsimp only at smaller
    have kept := held_le_owed (c := c) (S := S) (P := P) (rt := rt) (b := fee) t g after
    have inv := ensure_spec (stage_wide V.setup) V.rep V.step R.rep wide_calm R.wf hp made.1
    rw [run,spec_ok] at inv
    obtain ⟨w',ps',-, -,inv',-, -,ix,fin⟩ := inv
    obtain ⟨src,get,stored⟩ := spec_imp_exists (placeTable_record_spec inv'.table
      (List.getElem?_eq_some_iff.mp ix).1)
    obtain ⟨full,res,a,rep⟩ := inv'.records i.val π src ix fin stored
    have size := stored_record_space inv'.toWorldCore rep
    simp only [recSize,res.fields.2.1,res.fields.2.2.1] at size
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,get]
    refine WorldEnded.after_writes ax pass ?_
    obtain ⟨ys,bill,u,⟨reads,first,h1,p1,call⟩ | ⟨reason,first,stop⟩⟩ :=
      b.merge.decision_copy b.width here paid src.reads (by omega) layout.room
    case inr =>
      simp only [first,uncurry,bind_ok,WorldId.from_err,spec_ok]
      exact .stopped paid (bill.layout layout.cells layout.start) stop rfl
    simp only [first,call,uncurry,bind_ok]
    refine WorldEnded.after_writes (bill.layout layout.cells layout.start) paid ?_
    obtain ⟨zs,fit,v,⟨ways,second,h2,p2,direct⟩ | ⟨reason,second,stop⟩⟩ :=
      b.merge.decision_copy b.width h1 p1 src.ways (by omega) layout.room
    · simp only [second,direct,uncurry,bind_ok,spec_ok]
      exact .granted (fit.layout layout.cells layout.start) h2 p2 rfl
    · simp only [second,uncurry,bind_ok,WorldId.from_err,spec_ok]
      exact .stopped p1 (fit.layout layout.cells layout.start) stop rfl

end Lemma.Ir.Execution
