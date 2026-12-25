module
public import Proofs.Bounds.GuardCounts
public import Proofs.Query.ConditionSolved
public import Proofs.Query.RequiredWork

/-! The terminating accepting round pays for the slot representing all
outside places. Its table, which includes unfinished places, is already
charged by the solver. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval RequiredLoop QueryTable QueryRequired Lemma.Size WorldEnsure QueryContract QueryTop
open Lemma.plan.occurrences.Direct.Insts

variable {c : Ctx} {nodes : List ir.program.Node}
  {W : query.world.World} {h : heap.Heap} {ms : query.machine.Requireds}
  {π : Place} {origin : SolveStart} {depth : Nat} {id : Usize}

theorem solution_slots (sol : Solution origin true nodes c (some depth) π W h (ms,id)) :
    ms.sets.val.length ≤ W.table.places.val.length := by
  obtain ⟨Z,S0,S,ps,last,_,_⟩ := sol
  exact last.rnd.st.requireds.le.trans last.rnd.st.world.table.1.length_eq.symm.le

theorem accepting_storage {ctx : context.Ctx} {memo : outcome.Memo} {es : List Entry}
    {pi : outcome.Place} (hin : QueryInputs ctx h c memo es pi π)
    (hc : W.ctx = requiredCtx ctx) (hk : W.kind = .Accepting)
    (world : WorldRep ctx.program.exprs.nodes.val c (worldOf c .Accepting) W h [])
    (ways : W.ways.ways.val.length = 1) (glob : W.global_sets.val = []) (prev : W.prev.val = []) :
    Post (query.machine.try_solve Lemma_irEvalQueryMachineRequiredBuffer W h pi true ()) fun r =>
      OnErr r.1 (Full (h.cells.val.length + requiredCost c π)) ∧
      ∀ u, r.1 = .Ok u →
        Solution ⟨W,h,[]⟩ true ctx.program.exprs.nodes.val c (some c.rowDepth) π r.2.1 r.2.2.1 u ∧
        FinishedMade ctx.program.exprs.nodes.val c (some c.rowDepth) π.frame.start r.2.1 r.2.2.1 u.1 ∧
        r.2.2.1.cells.val.length + (u.1.sets.val.length + 1) ≤ h.cells.val.length + requiredCost c π := by
  obtain ⟨e,he,rfl⟩ := hin.entry
  obtain ⟨E,WS,made,paid⟩ := accepting_start_exact hin.setup hin.total he hin.representable
    hin.precision hin.rep hin.wf hc hk world ways glob prev
  have ent := CleanEntry.entry_round hin.setup hin.total (O := fun _ _ => False)
    (E := fun _ _ => False) he
  refine post_mono (post_and (post_spec (solve_core true (representable_none hin.representable)
    hin.precision (fun _ h => by cases h; exact ⟨_,_,E⟩) (fun _ h => by cases h; exact made)
    WS (fun _ => hk) hin.place ent.1 ent.2)) (solve_retained_table_made true E
    (representable_none hin.representable) hin.precision WS hin.place ent.1 ent.2 made
    (needs_within _ _))) ?_
  rintro ⟨r,A,g,⟨⟩⟩ ⟨hr,err,growth⟩
  dsimp only at hr err growth ⊢
  refine ⟨err.mono fun full => full.mono paid,?_⟩
  rintro ⟨sets,root⟩ rfl
  have slots := solution_slots hr
  have used := (growth _ rfl).1.trans paid
  exact ⟨hr,(growth _ rfl).2,Nat.le_trans (Nat.add_le_add_left
    (Nat.add_le_add_right (le_max_of_le_right slots) 1) _) used⟩

end Lemma.Ir.Execution.Conditions
