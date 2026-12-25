module
public import Proofs.Bounds.WideGuard
public import Proofs.Query.ConditionBindSlot

/-! The extra slot blocks unsettled entries. On a settled entry, testing
the retained set for All is exactly the negation of the solver's viability
test, independent of the memo and solver numbering. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions query.machine RequiredLoop

variable {c : Ctx} {nodes : List ir.program.Node}
  {W : query.world.World} {h : heap.Heap} {ms : Requireds} {ps : List Place}
  {y : Place} {id : Usize}

theorem WideRows.slot (rows : WideRows c nodes W h ms ps)
    {p : outcome.Place} (hp : PlaceRep nodes h p y) :
    Answers.slot W.table ms.finished.slice p ms.sets.len
      ⦃ ColumnSlot rows.region ps ms.sets.val.length y ⦄ :=
  answers_slot rows.finishedLen (rows.lookup hp)

open Classical in
noncomputable def wideBit (d : Region c) (y : Place) : Bool :=
  decide (¬ d.active y ∨ ¬ WideCan c c.ann y)

@[simp] theorem wideBit_spec (d : Region c) (y : Place) :
    wideBit d y = true ↔ ¬ d.active y ∨ ¬ WideCan c c.ann y := by
  simp [wideBit]

theorem WideRows.bit (rows : WideRows c nodes W h ms ps)
    {sets : alloc.vec.Vec KeySet}
    (stored : sets.val = ms.sets.val ++ [.All])
    (slot : ColumnSlot rows.region ps ms.sets.val.length y id) :
    ∃ ks, sets.val[id.val]? = some ks ∧ ks.is_all = ok (wideBit rows.region y) := by
  rw [stored]
  rcases slot with ⟨eq,off⟩ | ⟨lt,loc,on⟩
  · rw [eq,(wideBit_spec _ _).mpr (.inl off)]
    exact ⟨.All,by simp,rfl⟩
  rw [List.getElem?_append_left lt]
  have read := List.getElem?_eq_getElem lt
  obtain ⟨v,run,okv⟩ := spec_imp_exists (rows.viable loc on)
  unfold Requireds.viable at run
  rw [vec_index_ok ((rows.finished loc).mp on),bind_ok] at run
  simp only [massert,↓reduceIte,bind_ok,vec_index_ok read] at run
  refine ⟨_,read,?_⟩
  have yes : v = true ↔ WideCan c c.ann y := okv
  have bit : wideBit rows.region y = !v := by
    apply Bool.eq_iff_iff.mpr
    simp [on,← yes]
  rw [bit]
  cases eq : ms.sets.val[id.val] <;> simp [eq,KeySet.is_all] at run <;> subst v <;> rfl

end Lemma.Ir.Execution.Conditions
