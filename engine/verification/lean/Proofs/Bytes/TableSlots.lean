module
public import Proofs.Table.Insert
public import Proofs.Bytes.Grow

/-! The slots of the index of a table of keys (`eval/table.rs`): `KeyTable::new` has 16
(`table_new_slots_spec`), `KeyTable::grow` makes `grownSlots` of them (`table_grow_slots_spec`), and
`KeyTable::insert` of a new key adds as `SlotsAdd` says (`insert_slots_spec`: `insert_spec'` with
the slots). A table keeps `Doubled` (`TableDoubled`, `TableDoubled.insert`): every table of the Rust
only inserts. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Bytes

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.TableSpec

/-- The index of a table: `Doubled` of its entries and slots. -/
def TableDoubled (t : eval.table.KeyTable) : Prop := Doubled t.entries.val.length t.slots.val.length

/-- `KeyTable::new` is a well formed table with no entries and 16 slots. -/
theorem table_new_slots_spec :
    eval.table.KeyTable.new ⦃ t => t.entries.val = [] ∧ WfKeyTable t ∧
      t.slots.val.length = 16 ⦄ := by
  unfold eval.table.KeyTable.new
  obtain ⟨sl, hsl, hslv, -⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize 16#usize (by rfl))
  rw [hsl, bind_ok, spec_ok]
  refine ⟨rfl, (wfKeyTable_iff _).mpr ⟨by simp [keysOf], ?_, ?_⟩, by simp [hslv]⟩
  · simp [hslv]
  · simp only [hslv]
    exact TableSpec.slotsOf_replicate _ _

/-- A table that `KeyTable::new` returns has 16 slots. -/
theorem table_new_slots_of_eq {t : eval.table.KeyTable} (h : eval.table.KeyTable.new = ok t) :
    t.slots.val.length = 16 := by
  obtain ⟨t', h', -, -, hs⟩ := spec_imp_exists table_new_slots_spec
  rw [h, Result.ok.injEq] at h'
  rw [h']
  exact hs

/-- A new table is `Doubled`. -/
theorem tableDoubled_new {t : eval.table.KeyTable} (he : t.entries.val = [])
    (hs : t.slots.val.length = 16) : TableDoubled t := by
  unfold TableDoubled
  rw [he, hs]
  exact doubled_new

/-- `KeyTable::grow` keeps the entries and gives an index of `grownSlots` slots that indexes them
(`grow_spec` with the number of slots). -/
theorem table_grow_slots_spec (t : eval.table.KeyTable) (hw : WfKeyTable t)
    (hroom : t.entries.val.length + 1 ≤ Usize.max) :
    eval.table.KeyTable.grow t ⦃ t1 => t1.entries = t.entries ∧
      t.entries.val.length + 1 ≤ t1.slots.val.length ∧ WfKeyTable t1 ∧
      t1.slots.val.length = grownSlots t.slots.val.length ⦄ := by
  have hn := ((wfKeyTable_iff t).mp hw).2.1
  have hnd := ((wfKeyTable_iff t).mp hw).1
  unfold eval.table.KeyTable.grow
  obtain ⟨half, hhalf, hhv⟩ := UScalar.div_spec core.num.Usize.MAX (y := 2#usize) (by simp)
  rw [hhalf, bind_ok]
  obtain ⟨size, hsize, hsv⟩ : ∃ size : Usize,
      (if alloc.vec.Vec.len t.slots ≤ half then alloc.vec.Vec.len t.slots * 2#usize
        else ok core.num.Usize.MAX) = ok size ∧ size.val = grownSlots t.slots.val.length := by
    have hlen : (alloc.vec.Vec.len t.slots).val = t.slots.val.length := alloc.vec.Vec.len_val _
    have hhv' : half.val = Usize.max / 2 := by rw [hhv]; simp [core.num.Usize.MAX]
    split
    · rename_i hle
      have hle' : t.slots.val.length ≤ Usize.max / 2 := by
        have : (alloc.vec.Vec.len t.slots).val ≤ half.val := hle
        omega
      obtain ⟨z, hz, hv⟩ := spec_imp_exists (UScalar.mul_spec (x := alloc.vec.Vec.len t.slots)
        (y := 2#usize) (by scalar_tac))
      refine ⟨z, hz, ?_⟩
      rw [grownSlots_of_le hle']
      simp at hv
      omega
    · rename_i hle
      have hle' : ¬ t.slots.val.length ≤ Usize.max / 2 := by
        intro h
        apply hle
        show (alloc.vec.Vec.len t.slots).val ≤ half.val
        omega
      refine ⟨_, rfl, ?_⟩
      unfold grownSlots
      simp [hle', core.num.Usize.MAX]
  rw [hsize, bind_ok]
  have hgr : t.entries.val.length + 1 ≤ size.val := by
    rw [hsv]
    unfold grownSlots
    split <;> omega
  obtain ⟨sl, hsl, hslv, -⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize size (by rfl))
  rw [hsl, bind_ok]
  have hs0 : TableSpec.SlotsOf t.entries.val sl.val (0#usize : Usize).val := by
    rw [hslv]; exact TableSpec.slotsOf_replicate _ _
  obtain ⟨s, hs, hsl', hsf⟩ := spec_imp_exists (TableSpec.grow_loop_spec t.entries sl 0#usize
    (by simp) (by rw [hslv]; simp; omega) hs0)
  rw [hs, bind_ok, spec_ok]
  have hsl2 : s.val.length = size.val := by rw [hsl', hslv]; simp
  exact ⟨rfl, by rw [hsl2]; exact hgr, (wfKeyTable_iff _).mpr ⟨hnd, by dsimp only; omega, hsf⟩,
    by rw [hsl2, hsv]⟩

/-- `KeyTable::insert` as `insert_spec'` says, and a new key adds to the slots as `SlotsAdd` says
(a key that has an entry keeps the table). -/
theorem insert_slots_spec (t : eval.table.KeyTable) (key : Usize × Usize × Usize) (value : Usize)
    (hw : WfKeyTable t)
    (hroom : (∀ e ∈ t.entries.val, e.key ≠ key) → t.entries.val.length + 1 ≤ Usize.max) :
    eval.table.KeyTable.insert t key value ⦃ p =>
      Inserted t key value p ∧ WfKeyTable p.2 ∧
      (p.1 = true → SlotsAdd t.entries.val.length t.slots.val.length p.2.slots.val.length) ⦄ := by
  unfold eval.table.KeyTable.insert
  obtain ⟨o, ho, hof⟩ := spec_imp_exists (position_spec t key hw)
  rw [ho, bind_ok]
  cases o with
  | some i =>
    obtain ⟨e, he, hek⟩ := hof
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
      spec_ok]
    exact ⟨Or.inr ⟨rfl, ⟨e, List.mem_of_getElem? he, hek⟩, rfl⟩, hw, fun h => by cases h⟩
  | none =>
    simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
    have hnew : ∀ e ∈ t.entries.val, e.key ≠ key := by
      intro e he hek
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
      exact hof i e hi hek
    have hroom := hroom hnew
    have hlen : (alloc.vec.Vec.len t.entries).val = t.entries.val.length :=
      alloc.vec.Vec.len_val _
    have hslen : (alloc.vec.Vec.len t.slots).val = t.slots.val.length := alloc.vec.Vec.len_val _
    obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := alloc.vec.Vec.len t.entries) (y := 1#usize)
      (by simp only [hlen]; simp; omega)
    rw [hi1, bind_ok]
    obtain ⟨i3, hi3, hi3v⟩ := UScalar.div_spec (alloc.vec.Vec.len t.slots) (y := 2#usize)
      (by simp)
    rw [hi3, bind_ok]
    simp only [hlen] at hi1v
    simp only [hslen] at hi3v
    simp at hi1v hi3v
    obtain ⟨t1, ht1, ht1e, ht1l, ht1w, ht1s⟩ : ∃ t1, (if i1 > i3 then eval.table.KeyTable.grow t
        else ok t) = ok t1 ∧ t1.entries = t.entries ∧
        t.entries.val.length + 1 ≤ t1.slots.val.length ∧ WfKeyTable t1 ∧
        SlotsAdd t.entries.val.length t.slots.val.length t1.slots.val.length := by
      split
      · rename_i hgt
        have hgt' : i3.val < i1.val := hgt
        obtain ⟨t1, h1, h2, h3, h4, h5⟩ := spec_imp_exists (table_grow_slots_spec t hw hroom)
        exact ⟨t1, h1, h2, h3, h4, Or.inr ⟨by omega, h5⟩⟩
      · rename_i hle
        have : i1.val ≤ i3.val := by scalar_tac
        have := hw.2.1.2
        exact ⟨t, rfl, rfl, by omega, hw, Or.inl ⟨by omega, rfl⟩⟩
    rw [ht1, bind_ok]
    obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec t1.entries
      ({ key := key, value := value } : eval.table.KeyEntry) (by rw [ht1e]; omega))
    rw [hv, bind_ok]
    obtain ⟨H, hH⟩ := hash_key_ok key
    rw [hH, bind_ok]
    have hagr := (wfKeyTable_iff t1).mp ht1w
    rw [ht1e] at hagr
    have hz : ∃ j : Nat, (alloc.vec.Vec.deref t1.slots).val[j]? = some 0#usize := by
      rw [deref_val]
      exact exists_zero_slot t1.slots.val t.entries.val.length (by omega) hagr.2.2.1 hagr.2.2.2.1
    obtain ⟨k, hk, hkp⟩ := spec_imp_exists (empty_slot_spec (alloc.vec.Vec.deref t1.slots) H hz)
    rw [deref_val] at hkp
    rw [hk, bind_ok]
    have hkl : k.val < t1.slots.val.length := by
      obtain ⟨D, -, e, -, -⟩ := hkp; rw [e]; exact Nat.mod_lt _ (by omega)
    obtain ⟨x0, hx0⟩ : ∃ x, t1.slots.val[k.val]? = some x := ⟨_, List.getElem?_eq_getElem hkl⟩
    rw [vec_index_mut_ok hx0, bind_ok]
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    rw [ht1e] at hvv
    refine ⟨Or.inl ⟨rfl, hnew, hvv⟩, (wfKeyTable_iff _).mpr ⟨?_, ?_, ?_⟩, fun _ => ?_⟩
    · rw [hvv]
      simp only [keysOf, List.map_append, List.map_cons, List.map_nil]
      refine List.nodup_append.mpr ⟨hagr.1, List.nodup_singleton _, ?_⟩
      intro a ha b hb hab
      simp only [List.mem_singleton] at hb
      subst hb hab
      obtain ⟨e, he, hee⟩ := List.mem_map.mp ha
      apply hnew e he
      have := (keyIs_iff key e).mp (by simp [keyIs] at hee ⊢; omega)
      exact this
    · simp only [alloc.vec.Vec.set_val_eq, List.length_set, hvv, List.length_append,
        List.length_singleton]
      omega
    · simp only [alloc.vec.Vec.set_val_eq, hvv, List.length_append, List.length_singleton]
      have hlv : (alloc.vec.Vec.len v).val = t.entries.val.length + 1 := by
        rw [alloc.vec.Vec.len_val]; simp [alloc.vec.Vec.length, hvv]
      have hs := TableSpec.slotsOf_append hagr.2.2 (le_refl _) [{ key := key, value := value }]
      exact TableSpec.slotsOf_insert _ _ _ hs (e := { key := key, value := value }) (by simp) hH
        hkp _ hlv
    · simp only [alloc.vec.Vec.set_val_eq, List.length_set]
      exact ht1s

/-- An insert keeps `TableDoubled` while twice the entries are at most half of what a `usize`
counts. -/
theorem TableDoubled.insert {t : eval.table.KeyTable} {key : Usize × Usize × Usize}
    {value : Usize} {p : Bool × eval.table.KeyTable} (hd : TableDoubled t) (hw : WfKeyTable t)
    (hi : Inserted t key value p)
    (hs : p.1 = true → SlotsAdd t.entries.val.length t.slots.val.length p.2.slots.val.length)
    (hn : 2 * t.entries.val.length + 1 ≤ Usize.max / 2) : TableDoubled p.2 := by
  obtain ⟨added, t'⟩ := p
  rcases hi with ⟨rfl, -, he⟩ | ⟨-, -, rfl⟩
  · unfold TableDoubled
    rw [he, List.length_append, List.length_singleton]
    exact Doubled.add hd hw.2.1.1 (hs rfl) hn
  · exact hd

/-- An insert keeps the upper bound of `Doubled`: at most 16 slots or four times the entries. -/
theorem Inserted.slots_le {t : eval.table.KeyTable} {key : Usize × Usize × Usize}
    {value : Usize} {p : Bool × eval.table.KeyTable} (hi : Inserted t key value p)
    (hs : p.1 = true → SlotsAdd t.entries.val.length t.slots.val.length p.2.slots.val.length)
    (hle : t.slots.val.length ≤ max 16 (4 * t.entries.val.length)) :
    p.2.slots.val.length ≤ max 16 (4 * p.2.entries.val.length) := by
  obtain ⟨added, t'⟩ := p
  rcases hi with ⟨rfl, -, he⟩ | ⟨-, -, rfl⟩
  · rw [he, List.length_append, List.length_singleton]
    exact (hs rfl).up hle
  · exact hle

/-- The slots of a table of at most `2^56` entries whose index is `Doubled` fit in bytes. -/
theorem TableDoubled.bytes {t : eval.table.KeyTable} (hd : TableDoubled t)
    (hn : t.entries.val.length ≤ 2 ^ 56) : VecFits t.slots.val.length slotBytes :=
  vecFits_slots hd.2 hn

end Lemma.Bytes
