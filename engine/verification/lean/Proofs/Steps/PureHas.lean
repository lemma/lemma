module
public import Proofs.Steps.GivenCells
public import Proofs.Steps.ListsSrcFun
public import Proofs.Steps.ListsWf
public import Proofs.Table.Insert
public import Proofs.Table.Slots
public import Proofs.CommonRust

/-! The table of source IDs retained in first-occurrence order. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- A new id is kept when it is not there. -/
def S1Keep (acc : List Usize) (x : Usize) : List Usize := if x ∈ acc then acc else acc ++ [x]

/-- A list of distinct ids below `N` has at most `N` ids. -/
theorem s1_nodup_length {l : List Usize} {N : Nat} (hnd : l.Nodup) (h : ∀ x ∈ l, x.val < N) :
    l.length ≤ N := by
  have h1 : (l.map (·.val)).Nodup :=
    hnd.map_on (fun a _ b _ hab => UScalar.eq_of_val_eq hab)
  have h2 : (l.map (·.val)).Subperm (List.range N) :=
    h1.subperm (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact List.mem_range.mpr (h x hx))
  simpa using h2.length_le

/-- Keeping an id keeps the ids distinct. -/
theorem s1_keep_nodup {acc : List Usize} (h : acc.Nodup) (x : Usize) : (S1Keep acc x).Nodup := by
  unfold S1Keep
  split
  · exact h
  · rename_i hx
    rw [List.nodup_append]
    refine ⟨h, List.nodup_singleton x, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    rintro rfl
    exact hx ha

/-- The ids kept are ids of the list or kept before. -/
theorem s1_mem_keep {acc : List Usize} {x y : Usize} (hy : y ∈ S1Keep acc x) : y ∈ acc ∨ y = x := by
  unfold S1Keep at hy
  split at hy
  · exact Or.inl hy
  · simpa using hy

/-- A table of the Rust on ids holds the ids `kept` and no other: an entry keyed `(x, 0, 0)` for
each, as many entries as ids, and at most `max 16 (4 * entries)` slots (it is built by inserts
alone from `KeyTable::new`). -/
def S1Seen (seen : eval.table.KeyTable) (kept : List Usize) : Prop :=
  WfKeyTable seen ∧ seen.entries.val.length = kept.length ∧
    (∀ k, (∃ e ∈ seen.entries.val, e.key = k) ↔ ∃ x ∈ kept, k = (x, 0#usize, 0#usize)) ∧
    seen.slots.val.length ≤ max 16 (4 * seen.entries.val.length)

/-- `KeyTable::new` holds no id. -/
theorem s1_seen_new : eval.table.KeyTable.new ⦃ t => S1Seen t [] ⦄ :=
  spec_mono Lemma.Bytes.table_new_slots_spec (fun t ⟨he, hw, hs⟩ =>
    ⟨hw, by simp [he], fun k => by simp [he], by rw [hs, he]; simp⟩)

/-- Inserting an id into a table that holds `kept` says whether the id is new, and holds the ids
`S1Keep kept x`. -/
theorem s1_seen_insert (seen : eval.table.KeyTable) (kept : List Usize) (x : Usize)
    (hs : S1Seen seen kept) (hroom : kept.length + 2 ≤ Usize.max) :
    eval.table.KeyTable.insert seen (x, 0#usize, 0#usize) 0#usize ⦃ p =>
      (p.1 = true ↔ x ∉ kept) ∧ S1Seen p.2 (S1Keep kept x) ⦄ := by
  obtain ⟨hw, hl, hk, hsl⟩ := hs
  refine spec_mono (Lemma.Bytes.insert_slots_spec seen _ 0#usize hw (fun _ => by omega)) ?_
  rintro ⟨added, t'⟩ ⟨hins, hw', hsa⟩
  have hsl' := Lemma.Bytes.Inserted.slots_le hins hsa hsl
  have hmem : (∃ e ∈ seen.entries.val, e.key = (x, 0#usize, 0#usize)) ↔ x ∈ kept := by
    rw [hk]
    constructor
    · rintro ⟨y, hy, he⟩
      simp only [Prod.mk.injEq, and_true] at he
      exact he ▸ hy
    · intro h
      exact ⟨x, h, rfl⟩
  rcases hins with ⟨rfl, hno, he⟩ | ⟨rfl, hyes, rfl⟩
  · have hx : x ∉ kept := fun h => by
      obtain ⟨e, he1, he2⟩ := hmem.mpr h
      exact hno e he1 he2
    refine ⟨by simp [hx], hw', ?_, ?_, hsl'⟩
    · simp [S1Keep, hx, he, hl]
    · intro k
      have := hk k
      simp only [S1Keep, hx, ite_false, he, List.mem_append, List.mem_singleton, or_and_right,
        exists_or, exists_eq_left] at this ⊢
      rw [this]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr h.symm
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr h.symm
  · have hx : x ∈ kept := hmem.mp hyes
    exact ⟨by simp [hx], hw', by simp [S1Keep, hx, hl], by simpa [S1Keep, hx] using hk, hsl⟩


end Lemma.Link
