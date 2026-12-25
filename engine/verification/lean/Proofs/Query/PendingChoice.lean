module
public import Proofs.Query.PendingLoop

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

theorem RecordHost.select_choice_run (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (V : WideEnv C ctx nodes c S P rt fee) (visit : VisitCalls host m live C ctx nodes c S P rt bound)
    (R : Rest C ctx nodes c S W heap ps)
    (hi : ps[i.val]? = some π) (made : Late.MadeP (wide c) c.ann S π)
    (done : WorldEnsure.Done W ps π) (choice : OneChoice π)
    {origin : RequiredLoop.SolveStart} {sets : query.machine.Requireds} {root : Usize}
    (solution : RequiredLoop.Solution origin false nodes c none π W heap (sets,root))
    (met : Lemma.Size.Met c S ps 0 mach) (seen : ClosureSeen mach W)
    (space : 18 * (owed c S P rt fee W heap ps + 1) + 1 ≤ bound)
    (active : live state prior) (pass : Passed m prior) :
    choiceSelection (query.machine.RequiredBuffer.Blanket host) mach W heap i state sets ⦃
      SelectionEnded m live prior
        (dropClosureHost (choiceSelection Lemma_irEvalQueryMachineRequiredBuffer mach W heap i () sets)) ⦄ := by
  obtain ⟨reads,run,ids,checked⟩ := b.choice_inputs layout V R hi made done choice
    (by have := held_le_owed (c := c) (S := S) (P := P) (rt := rt) (b := fee) W heap ps; omega)
    active pass
  have direct := direct_copy_result (call := W.try_reads_of QueryTable.directIds i ()) run
  have viable : ∀ k ∈ reads.items.val, ∃ decision, sets.viable k = ok decision := by
    obtain ⟨reads',run',rs,hrs,hlt,hok⟩ := spec_imp_exists (choice_reads R.rep hi done choice)
    rw [run] at run'
    cases ok_injective run'
    intro k hk
    have mem := List.mem_map_of_mem (f := fun x : Usize => x.val) hk
    obtain ⟨ρ,loc,-⟩ := ids k.val mem
    have read := (hok ρ).mpr ⟨_,loc, by rw [← hrs.1]; exact mem⟩
    have need : RequiredRule.Needs c (RequiredLoop.Rc c none) π ρ := by
      obtain ⟨Φ,d,test,body,ty,eq⟩ := choice
      rw [eq] at read ⊢
      rcases singleton_choice_read read with rfl | rfl | rfl <;> exact .choose (by simp)
    obtain ⟨decision,call,-⟩ := spec_imp_exists (solution.read_viable R.rep.table (arm := k) loc need)
    exact ⟨decision,call⟩
  unfold choiceSelection dropClosureHost
  erw [direct,bind_ok]
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine spec_bind checked ?_
  rintro ⟨result,next⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨here,paid,same⟩ | ⟨reason,rfl,stop,-⟩
  · cases ok_injective same
    simp only [uncurry,bind_ok]
    refine SelectionEnded.after ax pass ?_
    exact b.select_reads_loop layout V visit viable R met seen ids space here paid 0#usize
  · simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact ⟨.stopped pass ax stop rfl,fun _ h => by cases h⟩

end Lemma.Ir.Execution
