module
public import Proofs.Table.Loops
public import Proofs.Table.Slots
public import Proofs.Machine.History

@[expose] public section

open Aeneas Aeneas.Std Result WP ControlFlow Lemma.Proofs Lemma.Bytes

namespace Lemma.Link.TableSpec
open HeapSpec

/-- Each position contributes at most one entry. Equal keys retain the first
entry. The load test never asks for a replacement slot array. -/
def FixedPrefix (capacity used : Nat) (t : eval.table.KeyTable) : Prop :=
  WfKeyTable t ∧ t.entries.val.length ≤ used ∧ t.slots.val.length = 2 * capacity + 1

theorem fixed_insert {capacity used : Nat} {t : eval.table.KeyTable}
    (valid : FixedPrefix capacity used t) (next : used < capacity)
    (room : capacity ≤ Usize.max) (key : Usize × Usize × Usize) (value : Usize) :
    eval.table.KeyTable.insert t key value ⦃ r => FixedPrefix capacity (used + 1) r.2 ⦄ := by
  obtain ⟨wf,entries,slots⟩ := valid
  refine spec_mono (insert_slots_spec t key value wf (fun _ => by omega)) ?_
  rintro ⟨added,u⟩ ⟨ins,hw,growth⟩
  refine ⟨hw,?_⟩
  rcases ins with ⟨rfl,_,eq⟩ | ⟨_,_,same⟩
  · have size := growth rfl
    unfold SlotsAdd at size
    rw [eq,List.length_append,List.length_singleton]
    exact ⟨by omega,by omega⟩
  · subst t
    exact ⟨Nat.le_succ_of_le entries,slots⟩

/-- The inner loop carries the same allocation through each insertion,
including a definition with no members. -/
theorem fixed_rows {α : Type} (rows : alloc.vec.Vec α) (key : α → Usize × Usize × Usize)
    {capacity used : Nat} {t : eval.table.KeyTable} (valid : FixedPrefix capacity used t)
    (bound : used + rows.val.length ≤ capacity) (room : capacity ≤ Usize.max) :
    loop (fun q : eval.table.KeyTable × Usize => insBody rows key q.1 q.2) (t,0#usize) ⦃ result =>
      Lemma.Machine.History (fun q : eval.table.KeyTable × Usize => insBody rows key q.1 q.2)
        (fun q _ => q.2.val ≤ rows.val.length ∧ FixedPrefix capacity (used + q.2.val) q.1)
        (t,0#usize) result ∧ FixedPrefix capacity (used + rows.val.length) result ⦄ := by
  apply QueryWorld.invariantHistory
    (measure := fun q : eval.table.KeyTable × Usize => rows.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ rows.val.length ∧ FixedPrefix capacity (used + q.2.val) q.1)
  · rintro ⟨cur,i⟩ ⟨hi,hcur⟩
    dsimp only at hi hcur ⊢
    unfold insBody
    by_cases active : i < alloc.vec.Vec.len rows
    · have lt : i.val < rows.val.length := by scalar_tac
      simp only [active,↓reduceIte,vec_index_ok (List.getElem?_eq_getElem lt),bind_ok]
      step with fixed_insert hcur (by omega) room (key rows.val[i.val]) i as ⟨added,u,hu⟩
      step as ⟨j,hj⟩
      exact ⟨by omega,by simpa [hj,Nat.add_assoc] using hu,by omega⟩
    · have eq : i.val = rows.val.length := by scalar_tac
      simpa [active,eq] using hcur
  · simpa using valid

/-- A single reservation serves all definitions, including duplicate keys
within one definition. The budget advances by input length on every row. -/
theorem fixed_outer {α β : Type} (defs : alloc.vec.Vec β) (items : β → alloc.vec.Vec α)
    (key : Usize → α → Usize × Usize × Usize)
    {capacity : Nat} {t : eval.table.KeyTable} (valid : FixedPrefix capacity 0 t)
    (count : (defs.val.map fun D => (items D).val.length).sum = capacity)
    (room : capacity ≤ Usize.max) :
    loop (fun q : eval.table.KeyTable × Usize =>
      outerBody defs (fun tab d D =>
        loop (fun p : eval.table.KeyTable × Usize => insBody (items D) (key d) p.1 p.2)
          (tab,0#usize)) q.1 q.2) (t,0#usize) ⦃ result =>
      FixedPrefix capacity capacity result ⦄ := by
  let size := fun D => (items D).val.length
  refine spec_mono (outer_loop_spec defs _
    (fun i => FixedPrefix capacity ((defs.val.take i).map size).sum)
    t 0#usize (by simp) (by simpa using valid) ?_) ?_
  · intro i D current d _ found before
    have le := sum_take_le defs.val size (i + 1)
    rw [sum_take_succ _ _ found] at le ⊢
    rw [show (defs.val.map size).sum = capacity from count] at le
    exact spec_mono (fixed_rows (items D) (key d) before le room) (fun _ h => h.2)
  · intro u h
    rw [List.take_length,show (defs.val.map size).sum = capacity from count] at h
    exact h

end Lemma.Link.TableSpec
