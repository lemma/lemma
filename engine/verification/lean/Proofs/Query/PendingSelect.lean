module
public import Proofs.Query.PendingChoice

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

open WorldStorage

variable {mach : query.machine.Machine} {i : Usize}
open plan.occurrences.Direct.Insts
open CloseLoop
open AbsStep

open RequiredLoop

def SolverRun (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (pi : eval.outcome.Place)
    (collect : Bool) (state : M) (prior : List Event) : Prop :=
  query.machine.try_solve (query.machine.RequiredBuffer.Blanket host) W heap pi collect state ⦃ r =>
    WorldEnded m live prior id
      (do let (a,t,g,_) ← query.machine.try_solve Lemma_irEvalQueryMachineRequiredBuffer W heap pi collect ()
          ok (a,t,g)) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄

set_option maxHeartbeats 1300000 in
theorem RecordHost.select_run (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (V : WideEnv C ctx nodes c S P rt fee) (visit : VisitCalls host m live C ctx nodes c S P rt bound)
    (ready : WideReady C ctx nodes c S P) {es : List Entry} {e : Entry} (hT : TotalLaw c es) (he : e ∈ es)
    (R : Rest C ctx nodes c S W heap ps)
    (hi : ps[i.val]? = some e.place) (made : Late.MadeP (wide c) c.ann S e.place)
    (done : WorldEnsure.Done W ps e.place)
    (empty : IdSetRep mach.out.places []) (work : mach.work.val = []) (givens : mach.out.givens.val = [])
    (seen : ClosureSeen mach W)
    (space : 18 * (owed c S P rt fee W heap ps + viabilityAllowance P C.insts + 1) + 1 ≤ bound)
    (pass : Passed m prior)
    (solve : ∀ p, PlaceRep nodes heap p e.place → SolverRun host m live W heap p false state prior) :
    mach.try_select (query.machine.RequiredBuffer.Blanket host) W heap i state ⦃
      SelectionEnded m live prior
        (dropClosureHost (mach.try_select Lemma_irEvalQueryMachineRequiredBuffer W heap i ())) ⦄ := by
  obtain ⟨p,atId,hp⟩ := spec_imp_exists (QueryGraph.place_of_table R.rep.table hi)
  obtain ⟨⟨res,A,g,⟨⟩⟩,direct,sol⟩ :=
    spec_imp_exists (viability_entry_spec V.setup hT he V.rep V.step R.rep R.wf hp)
  unfold dropClosureHost
  rw [selection_eq,selection_eq,atId,bind_ok,bind_ok,direct,bind_ok]
  refine spec_bind (solve p hp) ?_
  rintro ⟨result,t,w,next⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨here,paid,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WorldId.from_err,spec_ok]
    exact ⟨.stopped pass ax stop rfl,fun _ h => by cases h⟩
  simp only [direct,uncurry,bind_ok] at same
  cases ok_injective same
  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  cases res with
  | Err err =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact ⟨.granted ax here paid rfl,fun _ h => by cases h⟩
  | Ok pair =>
    obtain ⟨sets,root⟩ := pair
    change Solution ⟨W,heap,ps⟩ false nodes c none e.place A g (sets,root) at sol
    obtain ⟨k,E⟩ := ready
    obtain ⟨ps1,step⟩ := ((widening_solve (gl := 0) V E (wide_visit V E rfl) R rfl
      (fun _ h => h) hp made).out direct).2 _ rfl
    have seen1 : ClosureSeen mach A := seen.next rfl step.step.ways.length_le
    obtain ⟨decision,call,-⟩ := spec_imp_exists sol.entry_viable
    simp only [call,bind_ok]
    cases decision
    case false =>
      simp only [Bool.false_eq_true,↓reduceIte,uncurry,bind_ok,spec_ok]
      exact ⟨.granted ax here paid rfl,fun _ _ => seen1⟩
    obtain ⟨n,hn,iff⟩ := choice_shape (π := e.place) hp.2
    have idx : W.ctx.program.exprs.nodes.val[p.expr.val]? = some n := by
      rw [R.rep.nodesEq]; exact hn
    simp only [↓reduceIte,vec_index_ok idx,bind_ok]
    refine SelectionEnded.after ax pass ?_
    split
    · have met : Lemma.Size.Met c S ps1 0 mach := ⟨⟨[],empty,by simp [IdsMade]⟩,
        by simp [work,IdsMade],by simp [work],by simp [givens]⟩
      have done1 : WorldEnsure.Done A ps1 e.place := by
        obtain ⟨j,hj,hf⟩ := done
        exact ⟨j, QueryWays.pre_get step.step.places hj, step.step.finished j hf⟩
      have size := step.size
      simp only [owes,Nat.mul_zero,Nat.add_zero] at size
      exact b.select_choice_run layout V visit step.rest (QueryWays.pre_get step.step.places hi)
        made done1 (iff.mpr (by assumption)) sol met seen1 (by dsimp only; omega) here paid
    · exact b.seed_pending layout (by omega) empty work seen1 here paid i sets

end Lemma.Ir.Execution
