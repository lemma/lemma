module
public import Proofs.Steps.GivenCells
public import Proofs.Steps.ListsSrcFun
public import Proofs.Steps.ListsWf
public import Proofs.Table.Insert
public import Proofs.Bytes.TableSlots

/-! Package S1: the loops of `engine/src/core/eval/outcomes.rs` that read lists of ids: `dedup` and the
table of the ids it has kept (`S1Seen`), also of `all_sources`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- A specification of a computation says that it ends with a result that the post holds of. -/
theorem s1_spec_exists {α : Type} {x : Result α} {p : α → Prop} (h : x ⦃ r => p r ⦄) :
    ∃ r, x = ok r ∧ p r := by
  cases x with
  | ret v => exact ⟨v, rfl, by simpa using h⟩
  | vis i k => exact ((spec_vis (p := fun r => p r) i k).mp h).elim
  | div => simp at h

theorem s1_spec_of_exists {α : Type} {x : Result α} {p : α → Prop} {r : α} (hx : x = ok r)
    (hp : p r) : x ⦃ r => p r ⦄ := by
  subst hx; simpa using hp

theorem s1_deref_val {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref]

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

/-- The loop of `dedup` keeps the ids of the sources in the order of first read, without
duplicates; the table `seen` holds the ids kept. -/
theorem s1_dedup_loop (sources : Slice Usize) (kept : alloc.vec.Vec Usize)
    (seen : eval.table.KeyTable) (i : Usize) (N : Nat) (hN : N + 2 ≤ Usize.max)
    (hsrc : ∀ x ∈ sources.val, x.val < N) (hi : i.val ≤ sources.val.length)
    (hs : S1Seen seen kept.val) (hnd : kept.val.Nodup) (hkN : ∀ x ∈ kept.val, x.val < N) :
    eval.outcomes.dedup_loop sources kept seen i
      ⦃ r => r.val = (sources.val.drop i.val).foldl S1Keep kept.val ⦄ := by
  unfold eval.outcomes.dedup_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × eval.table.KeyTable × Usize) =>
      sources.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ sources.val.length ∧ S1Seen q.2.1 q.1.val ∧ q.1.val.Nodup ∧
      (∀ x ∈ q.1.val, x.val < N) ∧
      (sources.val.drop q.2.2.val).foldl S1Keep q.1.val =
        (sources.val.drop i.val).foldl S1Keep kept.val)
  · rintro ⟨kp, sn, j⟩ ⟨hj, hsn, hknd, hkl, hq⟩
    simp only at hj hsn hknd hkl hq ⊢
    unfold eval.outcomes.dedup_loop.body
    by_cases hlt : j < Slice.len sources
    · have hlt' : j.val < sources.val.length := by have := Slice.len_val sources; scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨x, hx⟩
      have hd : sources.val.drop j.val = x :: sources.val.drop (j.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt', hx]
      have hxN : x.val < N := hsrc x (by rw [hx]; exact List.getElem_mem hlt')
      have hlen := s1_nodup_length hknd hkl
      step with s1_seen_insert sn kp.val x hsn (by omega) as ⟨b, sn', hb, hsn'⟩
      have hkeep : ∀ y ∈ S1Keep kp.val x, y.val < N := fun y hy => by
        rcases s1_mem_keep hy with h | rfl
        · exact hkl y h
        · exact hxN
      by_cases hbb : b = true
      · simp only [hbb, ↓reduceIte]
        have hxk : x ∉ kp.val := hb.mp hbb
        step as ⟨kp', hkp'⟩
        step as ⟨j', hj'⟩
        have hk' : kp'.val = S1Keep kp.val x := by simp [S1Keep, hxk, hkp']
        refine ⟨by scalar_tac, by rw [hk']; exact hsn', by rw [hk']; exact s1_keep_nodup hknd x,
          by rw [hk']; exact hkeep, ?_, by scalar_tac⟩
        rw [hj', ← hq, hd, List.foldl_cons, hk']
      · simp only [hbb, Bool.false_eq_true, ↓reduceIte, bind_ok]
        have hxk : x ∈ kp.val := by
          by_contra h
          exact hbb (hb.mpr h)
        have hk' : S1Keep kp.val x = kp.val := by simp [S1Keep, hxk]
        step as ⟨j', hj'⟩
        refine ⟨by scalar_tac, by rw [← hk']; exact hsn', hknd, hkl, ?_, by scalar_tac⟩
        rw [hj', ← hq, hd, List.foldl_cons, hk']
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : j.val = sources.val.length := by have := Slice.len_val sources; scalar_tac
      rw [← hq, this]; simp
  · exact ⟨hi, hs, hnd, hkN, rfl⟩

end Lemma.Link
