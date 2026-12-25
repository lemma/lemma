module
public import Proofs.Query.RequiredLoop

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.RequiredLoop

open Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir.RequiredRule

variable {origin : SolveStart} {collect : Bool} {Z : Option Sizes} {nodes : List ir.program.Node}
  {c : Ctx} {dp : Option Nat} {S S0 : Place → Set Key}
  {ms : eval.query.machine.Requireds} {W : eval.query.world.World} {heap : eval.heap.Heap}
  {ps : List Place} {π₀ π : Place} {id : Usize}

/-- The final round settles the entry and every operand its rule needs.
Reading a settled bit decides the selected world's value predicate. -/
theorem REnd.viable (I : REnd origin collect Z nodes c dp π₀ S0 S ms W heap ps)
    (hc : ms.changed = false) (hi : ps[id.val]? = some π)
    (hf : Fin ms ps π) :
    eval.query.machine.Requireds.viable ms id ⦃ b => b = true ↔ CanValueFor c (Rc c dp) π ⦄ := by
  have T := I.rnd.round.solved I.idle (by rw [hc]; simp)
  have M := I.rnd.st.requireds
  obtain ⟨i, h1, h2⟩ := hf
  obtain rfl := idx_uniq I.rnd.nodup hi h1
  have hl : id.val < ms.sets.val.length := by
    rw [← M.finishedLen]
    exact (List.getElem?_eq_some_iff.mp h2).1
  obtain ⟨ks, hks⟩ : ∃ ks, ms.sets.val[id.val]? = some ks := ⟨_, List.getElem?_eq_getElem hl⟩
  unfold eval.query.machine.Requireds.viable
  rw [vec_index_ok h2, bind_ok]
  simp only [massert, ↓reduceIte, bind_ok]
  rw [vec_index_ok hks, bind_ok]
  refine spec_bind (is_all_spec (M.sets _ _ _ hi hks)) ?_
  intro b hb
  simp only [spec_ok]
  have iff : S π ≠ Set.univ ↔ CanValueFor c (Rc c dp) π :=
    ⟨T.can π, fun h => finite_ne (T.finite h ⟨_, hi, h2⟩)⟩
  simp [← iff, ← hb]

theorem Solution.entry_viable (h : Solution origin collect nodes c dp π₀ W heap (ms, id)) :
    eval.query.machine.Requireds.viable ms id ⦃ b => b = true ↔ CanValueFor c (Rc c dp) π₀ ⦄ := by
  obtain ⟨Z, S0, S, ps, I, hi, hc⟩ := h
  exact I.viable hc hi I.entry

theorem Solution.heap_extension (h : Solution origin collect nodes c dp π₀ W heap (ms, id)) :
    HeapExtends origin.heap heap ∧ WfHeap nodes heap ∧ CellsSmall heap := by
  obtain ⟨_, _, _, _, I, _, _⟩ := h
  exact ⟨I.rnd.extendsWorld.heap, I.rnd.st.world.wf, I.rnd.st.world.small⟩

/-- The selected reads use the solver's own physical ids. -/
theorem Solution.read_viable (h : Solution origin collect nodes c dp π₀ W heap (ms, id))
    (table : PlaceTableRep nodes heap W.table ps) {arm : Usize} (loc : ps[arm.val]? = some π)
    (need : Needs c (Rc c dp) π₀ π) :
    eval.query.machine.Requireds.viable ms arm ⦃ b => b = true ↔ CanValueFor c (Rc c dp) π ⦄ := by
  obtain ⟨Z, S0, S, ps', I, hi, hc⟩ := h
  dsimp only at I hi hc
  obtain rfl := Size.places_unique table I.rnd.st.world.table
  exact I.viable hc loc ((I.rnd.round.solved I.idle (by rw [hc]; simp)).closed I.entry need)

/-- All direct choice operands have a settled slot in the selected world.
The physical index is local to this table, even when the widening world
encountered the same places in a different order. -/
theorem Solution.operand (h : Solution origin collect nodes c dp π₀ W heap (ms, id))
    (hn : WfExprs nodes) {child : eval.outcome.Place}
    {current : eval.heap.Heap} (hext : HeapExtends heap current) (wf : WfHeap nodes current)
    (small : CellsSmall current) (hp : PlaceRep nodes current child π) (need : Needs c (Rc c dp) π₀ π) :
    ∃ arm, eval.query.table.PlaceTable.id_of W.table child = ok (some arm) ∧
      (eval.query.machine.Requireds.viable ms arm ⦃ b => b = true ↔ CanValueFor c (Rc c dp) π ⦄) := by
  obtain ⟨Z, S0, S, ps, I, hi, hc⟩ := h
  dsimp only at I hi hc
  have settled := (I.rnd.round.solved I.idle (by rw [hc]; simp)).closed I.entry need
  have world := (I.rnd.st.world.grow hext wf small).1
  obtain ⟨o, ho, no, yes⟩ := spec_imp_exists (placeTable_id_of_spec hn world.wf world.table hp)
  cases o with
  | none =>
    obtain ⟨_, hπ, _⟩ := settled
    exact absurd (List.mem_of_getElem? hπ) (no.mp rfl)
  | some arm => exact ⟨arm, ho, I.viable hc (yes arm rfl).1 settled⟩

end Lemma.Link.RequiredLoop
