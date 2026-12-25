module
public import Proofs.Bounds.GuardLog

/-! No caller-supplied size estimate is needed to bound the number of
active entries. The accepting solver inserted them into its own table
and already checked each table extension. -/

@[expose] public section

namespace Lemma.Ir.Execution.Conditions

open Classical Aeneas.Std Lemma.Link Lemma.eval RequiredLoop Lemma.Size

variable {c : Ctx} {es : List Entry} {d : Region c} {π : Place} {nodes : List ir.program.Node}
  {W : query.world.World} {h : heap.Heap} {ms : query.machine.Requireds}
  {origin : SolveStart} {depth : Nat} {id : Usize}

def ActiveRows {c : Ctx} (d : Region c) (es : List Entry) :=
  (es.filter fun e => decide (d.active e.place)).length ≤ heapRoom + 1

theorem solution_small (sol : Solution origin true nodes c (some depth) π W h (ms,id)) :
    ms.sets.val.length < Usize.max ∧ W.table.places.val.length ≤ heapRoom + 1 := by
  have slots := solution_slots sol
  obtain ⟨_,_,_,ps,last,_,_⟩ := sol
  have small := last.rnd.st.world.room
  have size := last.rnd.st.world.table.1.length_eq
  have big : 16 ≤ Usize.max := by scalar_tac
  omega

theorem SolvedRows.active_rows {ps : List Place} (rows : SolvedRows d nodes W h ms ps)
    (law : TotalLaw c es) (small : W.table.places.val.length ≤ heapRoom + 1) : ActiveRows d es := by
  unfold ActiveRows
  rw [← List.length_map (f := Entry.place)]
  have unique := law.1.1.sublist ((List.filter_sublist (p := fun e => decide (d.active e.place))
    (l := es)).map Entry.place)
  apply le_trans (unique.length_le_of_subset (l₂ := ps) ?_)
  · rwa [← rows.table.1.length_eq]
  · intro y mem
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
    exact rows.present (of_decide_eq_true (List.mem_filter.mp he).2)

theorem ActiveRows.log_capacity (small : ActiveRows d es) (law : TotalLaw c es)
    (n : Nat) (log : List Nat) (auth : Authentic d es n log) : log.length + 2 ≤ Usize.max := by
  have := (auth.length_le law).trans small
  have big : 16 ≤ Usize.max := by scalar_tac
  omega

end Lemma.Ir.Execution.Conditions
