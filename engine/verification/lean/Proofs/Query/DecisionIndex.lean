module
public import Specification.Link.QueryReps
public import Proofs.Table.Insert

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryTable

open Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec

/-! ## The index of a set -/

/-- A key of an entry of a table has a value. -/
theorem keyGet_entry {t : eval.table.KeyTable} {e : eval.table.KeyEntry} (he : e ∈ t.entries.val) :
    keyGet t e.key.1.val e.key.2.1.val e.key.2.2.val ≠ none := by
  rw [keyGet_eq]
  intro hn
  rw [Option.map_eq_none_iff, List.find?_eq_none] at hn
  exact hn e he (by simp [keyIs])

/-- A key with a value is the key of an entry. -/
theorem entry_of_keyGet {t : eval.table.KeyTable} {a b c : Nat} (h : keyGet t a b c ≠ none) :
    ∃ e ∈ t.entries.val, e.key.1.val = a ∧ e.key.2.1.val = b ∧ e.key.2.2.val = c := by
  rw [keyGet_eq] at h
  cases hf : t.entries.val.find? (keyIs a b c) with
  | none => rw [hf] at h; exact absurd rfl h
  | some e =>
  have he := hf
  have hm := List.mem_of_find?_eq_some he
  have hk := List.find?_some he
  simp only [keyIs, Bool.and_eq_true, beq_iff_eq] at hk
  exact ⟨e, hm, hk.1.1, hk.1.2, hk.2⟩

/-- The index of a set has no more entries than the set has ids. -/
theorem index_entries {t : eval.table.KeyTable} {xs : List Nat} (h : IdIndex t xs) :
    t.entries.val.length ≤ xs.length := by
  obtain ⟨hw, hk⟩ := h
  have hsub : (t.entries.val.map fun e => (e.key.1.val, e.key.2.1.val, e.key.2.2.val)) ⊆
      xs.map fun a => (a, 0, 0) := by
    intro k hk'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk'
    obtain ⟨ha, hb, hc⟩ := (hk _ _ _).mp (keyGet_entry he)
    exact List.mem_map.mpr ⟨_, ha, by simp [hb, hc]⟩
  have := (hw.1.subperm hsub).length_le
  simpa using this

theorem idSetRep_entries {s : eval.query.table.IdSet} {xs : List Nat} (h : IdSetRep s xs) :
    s.index.entries.val.length ≤ xs.length := by
  have ix := h.2.2
  split at ix
  · simp [ix.1]
  · exact index_entries ix

theorem index_start :
    eval.table.KeyTable.new ⦃ t => IdIndex t [] ⦄ := by
  obtain ⟨t, start, he, hw⟩ := spec_imp_exists new_spec
  rw [start, spec_ok]
  exact ⟨hw, fun a b c => by simp [keyGet_eq, he]⟩

/-- Adding an id to a table uses only the existing keys. The position can
be chosen by the caller both during promotion and on later insertions. -/
theorem index_push {t : eval.table.KeyTable} {xs : List Nat} (h : IdIndex t xs)
    (id pos : Usize) (hroom : id.val ∉ xs → xs.length + 1 ≤ Usize.max) :
    t.insert (id, 0#usize, 0#usize) pos ⦃ r =>
      (r.1 = true ∧ id.val ∉ xs ∧ IdIndex r.2 (xs ++ [id.val])) ∨
      (r.1 = false ∧ id.val ∈ xs ∧ r.2 = t) ⦄ := by
  have hent := index_entries h
  obtain ⟨hw, hk⟩ := h
  have missing (hnew : ∀ e ∈ t.entries.val, e.key ≠ (id, 0#usize, 0#usize)) : id.val ∉ xs := by
      intro hm
      obtain ⟨e, he, h1, h2, h3⟩ := entry_of_keyGet ((hk _ 0 0).mpr ⟨hm, rfl, rfl⟩)
      exact hnew e he (Prod.ext (usize_ext h1) (Prod.ext (usize_ext h2) (usize_ext h3)))
  obtain ⟨p, hp, hins, hw'⟩ := spec_imp_exists (insert_spec' t (id, 0#usize, 0#usize)
    pos hw (fun fresh => by have := hroom (missing fresh); omega))
  rw [hp, spec_ok]
  obtain ⟨added, t'⟩ := p
  have hget := keyGet_inserted hins
  rcases hins with ⟨rfl, hnew, -⟩ | ⟨rfl, ⟨e, he, hek⟩, rfl⟩
  · refine .inl ⟨rfl, missing hnew, hw', fun a b c => ?_⟩
    have hz : (0#usize : Usize).val = 0 := by simp
    have hg := hget a b c
    dsimp only at hg
    rw [hz] at hg
    rw [hg]
    have := hk a b c
    by_cases hab : id.val = a ∧ 0 = b ∧ 0 = c
    · obtain ⟨rfl, rfl, rfl⟩ := hab
      simp
    · simp only [hab, ↓reduceIte, Option.or_none]
      rw [this]
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨ha, hb, hc⟩; exact ⟨Or.inl ha, hb, hc⟩
      · rintro ⟨ha | ha, hb, hc⟩
        · exact ⟨ha, hb, hc⟩
        · exact absurd ⟨ha.symm, hb.symm, hc.symm⟩ hab
  · have hin : id.val ∈ xs := by
      have := keyGet_entry he
      rw [hek] at this
      exact ((hk _ _ _).mp this).1
    exact .inr ⟨rfl,hin,rfl⟩

end Lemma.Link.QueryTable
