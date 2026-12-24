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

end Lemma.Ir.Execution
