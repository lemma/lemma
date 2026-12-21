module
public import Proofs.Heap.SlotsGrow
public import Proofs.Table.Get

/-! Adding to a table of keys (`eval/table.rs`): `KeyTable::new` is a well formed table with no
entries (`new_spec`), `KeyTable::grow` keeps the entries and gives an index with more slots
(`grow_spec`), and `KeyTable::insert` adds the entry of a key that has none, after the entries,
keeps a table with an entry of the key unchanged, and keeps the table well formed (`insert_spec`):
the value of a key is that of its first insert (`keyGet_insert`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.TableSpec

open Lemma.Link Lemma.Link.HeapSpec

/-! ## The slots of entries -/

/-- The slots `slots` index the first `i` entries as `WfKeyTable` says. -/
def SlotsOf (es : List eval.table.KeyEntry) (slots : List Usize) (i : Nat) : Prop :=
  (∀ (k : Nat) (x : Usize), slots[k]? = some x → x.val ≤ i) ∧
  (∀ (k k' : Nat) (x : Usize), slots[k]? = some x → slots[k']? = some x → x.val ≠ 0 → k = k') ∧
  ∀ j < i, ∀ (e : eval.table.KeyEntry), es[j]? = some e →
    ∃ H : Usize, eval.table.hash_key e.key = ok H ∧
      ∃ (D : Nat) (x : Usize), D < slots.length ∧ slots[(H.val + D) % slots.length]? = some x ∧
        x.val = j + 1 ∧ ∀ d' < D, ∀ y : Usize,
          slots[(H.val + d') % slots.length]? = some y → y.val ≠ 0

/-- The keys of the entries, as `WfKeyTable` compares them. -/
def keysOf (es : List eval.table.KeyEntry) : List (Nat × Nat × Nat) :=
  es.map fun e => (e.key.1.val, e.key.2.1.val, e.key.2.2.val)

/-- A table is well formed exactly when its keys are distinct, it has a slot and at least as many
slots as entries, and its slots index all the entries. -/
theorem wfKeyTable_iff (t : eval.table.KeyTable) :
    WfKeyTable t ↔ (keysOf t.entries.val).Nodup ∧
      (0 < t.slots.val.length ∧ t.entries.val.length ≤ t.slots.val.length) ∧
      SlotsOf t.entries.val t.slots.val t.entries.val.length := by
  constructor
  · rintro ⟨hn, hl, hle, hd, he⟩
    exact ⟨hn, hl, hle, hd, fun j _ e hj => he j e hj⟩
  · rintro ⟨hn, hl, hle, hd, he⟩
    exact ⟨hn, hl, hle, hd, fun j e hj => he j (List.getElem?_eq_some_iff.mp hj).1 e hj⟩

/-- Slots that index the first `i` entries index them in a longer list of entries. -/
theorem slotsOf_append {es : List eval.table.KeyEntry} {slots : List Usize} {i : Nat}
    (hs : SlotsOf es slots i) (hi : i ≤ es.length) (es' : List eval.table.KeyEntry) :
    SlotsOf (es ++ es') slots i := by
  obtain ⟨hle, hd, he⟩ := hs
  refine ⟨hle, hd, fun j hj e hje => he j hj e ?_⟩
  rw [List.getElem?_append_left (by omega)] at hje
  exact hje

/-- The index of the entry `i` plus one placed at the first empty slot from its hash. -/
theorem slotsOf_insert (es : List eval.table.KeyEntry) (slots : List Usize) (i : Nat)
    (hs : SlotsOf es slots i) {e : eval.table.KeyEntry} (he : es[i]? = some e)
    {H : Usize} (hH : eval.table.hash_key e.key = ok H) {k : Nat}
    (hk : EmptyFrom slots H.val k) (u : Usize) (hu : u.val = i + 1) :
    SlotsOf es (slots.set k u) (i + 1) := by
  obtain ⟨hle, hd, hcl⟩ := hs
  obtain ⟨D, hD, rfl, hz, hb⟩ := hk
  have hn : 0 < slots.length := by omega
  have hK : (H.val + D) % slots.length < slots.length := Nat.mod_lt _ hn
  have hset := getElem?_set_eq slots hK u
  have hne : ∀ (j : Nat) (y : Usize), slots[j]? = some y → y.val ≠ 0 →
      (H.val + D) % slots.length ≠ j := by
    intro j y hy hy0 e
    rw [← e, hz] at hy
    cases hy
    exact hy0 rfl
  refine ⟨?_, ?_, ?_⟩
  · intro j x hx
    rw [hset] at hx
    split at hx
    · cases hx; omega
    · have := hle j x hx; omega
  · intro j j' x h1 h2 hx0
    rw [hset] at h1 h2
    split at h1 <;> split at h2
    · rename_i e1 e2; rw [← e1, ← e2]
    · cases h1; have := hle _ _ h2; omega
    · cases h2; have := hle _ _ h1; omega
    · exact hd j j' x h1 h2 hx0
  · intro j hj e' he'
    simp only [List.length_set]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · obtain ⟨H', hH', D', x, hD', hx, hxv, hb'⟩ := hcl j hj e' he'
      refine ⟨H', hH', D', x, hD', ?_, hxv, ?_⟩
      · rw [hset, ite_eq_right (hne _ _ hx (by omega))]; exact hx
      · intro d' hd' y hy
        rw [hset] at hy
        split at hy
        · cases hy; omega
        · exact hb' d' hd' y hy
    · rw [he] at he'
      cases he'
      refine ⟨H, hH, D, u, hD, by rw [hset, ite_eq_left rfl], hu, ?_⟩
      intro d' hd' y hy
      obtain ⟨y', hy', hy0⟩ := hb d' hd'
      rw [hset, ite_eq_right (hne _ _ hy' hy0), hy'] at hy
      cases hy
      exact hy0

/-- Slots that are all empty index no entry. -/
theorem slotsOf_replicate (es : List eval.table.KeyEntry) (n : Nat) :
    SlotsOf es (List.replicate n 0#usize) 0 := by
  refine ⟨?_, ?_, fun j hj => absurd hj (by simp)⟩
  · intro k x hk
    simp only [List.getElem?_replicate] at hk
    split at hk <;> simp at hk
    subst hk; simp
  · intro k k' x hk _ hx0
    simp only [List.getElem?_replicate] at hk
    split at hk <;> simp at hk
    subst hk; simp at hx0

/-! ## A new table -/

/-- `KeyTable::new` is a well formed table with no entries. -/
theorem new_spec : eval.table.KeyTable.new ⦃ t => t.entries.val = [] ∧ WfKeyTable t ⦄ := by
  unfold eval.table.KeyTable.new
  obtain ⟨sl, hsl, hslv, -⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize 16#usize (by rfl))
  rw [hsl, bind_ok, spec_ok]
  refine ⟨rfl, (wfKeyTable_iff _).mpr ⟨by simp [keysOf], ?_, ?_⟩⟩
  · simp [hslv]
  · simp only [hslv]
    exact slotsOf_replicate _ _

/-- The table that `KeyTable::new` makes: no entries and 16 empty slots. -/
def emptyKeyTable : eval.table.KeyTable :=
  ⟨alloc.vec.Vec.new _, alloc.vec.Vec.from (List.replicate 16 0#usize) (by simp; scalar_tac)⟩

theorem emptyKeyTable_entries : emptyKeyTable.entries.val = [] := rfl

theorem wfKeyTable_empty : WfKeyTable emptyKeyTable :=
  (wfKeyTable_iff _).mpr ⟨by simp [keysOf, emptyKeyTable], by simp [emptyKeyTable],
    by simp only [emptyKeyTable, alloc.vec.Vec.from_val]; exact slotsOf_replicate _ _⟩

/-! ## Growing the index -/

theorem grow_loop_spec (es : alloc.vec.Vec eval.table.KeyEntry) (old slots : alloc.vec.Vec Usize)
    (i : Usize) (hi : i.val ≤ es.val.length) (hlen : es.val.length < slots.val.length)
    (hs : SlotsOf es.val slots.val i.val) :
    eval.table.KeyTable.reindex_loop ⟨es,old⟩ slots i ⦃ s =>
      s.1 = es ∧ s.2.val.length = slots.val.length ∧ SlotsOf es.val s.2.val es.val.length ⦄ := by
  unfold eval.table.KeyTable.reindex_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Usize × Usize => es.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ es.val.length ∧ q.1.val.length = slots.val.length ∧
      SlotsOf es.val q.1.val q.2.val)
  · rintro ⟨sl, i⟩ ⟨hi, hl, hs⟩
    dsimp only at hi hl hs ⊢
    unfold eval.table.KeyTable.reindex_loop.body
    by_cases hlt : i < alloc.vec.Vec.len es
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < es.val.length := by scalar_tac
      obtain ⟨e, he⟩ : ∃ e, es.val[i.val]? = some e :=
        ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok he, bind_ok]
      obtain ⟨H, hH⟩ := hash_key_ok e.key
      rw [hH, bind_ok]
      have hz : ∃ j : Nat, (alloc.vec.Vec.deref sl).val[j]? = some 0#usize := by
        rw [deref_val]; exact exists_zero_slot sl.val i.val (by omega) hs.1 hs.2.1
      obtain ⟨k, hk, hkp⟩ := spec_imp_exists (empty_slot_spec (alloc.vec.Vec.deref sl) H hz)
      rw [deref_val] at hkp
      rw [hk, bind_ok]
      obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
      have hi3v' : i3.val = i.val + 1 := by simpa using hi3v
      have hkl : k.val < sl.val.length := by
        obtain ⟨D, -, e, -, -⟩ := hkp; rw [e]; exact Nat.mod_lt _ (by omega)
      obtain ⟨x0, hx0⟩ : ∃ x, sl.val[k.val]? = some x := ⟨_, List.getElem?_eq_getElem hkl⟩
      simp only [hi3, bind_ok, vec_index_mut_ok hx0]
      show (ok (cont (sl.set k i3, i3)) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      dsimp only
      refine ⟨⟨by omega, by simp [hl], ?_⟩, by omega⟩
      simp only [alloc.vec.Vec.set_val_eq]
      rw [hi3v']
      exact slotsOf_insert es.val sl.val i.val hs he hH hkp i3 hi3v'
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = es.val.length := by scalar_tac
      exact ⟨trivial, hl, this ▸ hs⟩
  · exact ⟨hi, rfl, hs⟩

theorem grow_exact (t : eval.table.KeyTable) (hw : WfKeyTable t)
    (hroom : t.entries.val.length + 1 ≤ Usize.max) :
    eval.table.KeyTable.grow t ⦃ t1 => t1.entries = t.entries ∧
      t.entries.val.length + 1 ≤ t1.slots.val.length ∧ WfKeyTable t1 ∧
      t1.slots.val.length = Lemma.Bytes.grownSlots t.slots.val.length ⦄ := by
  have hn := ((wfKeyTable_iff t).mp hw).2.1
  have hnd := ((wfKeyTable_iff t).mp hw).1
  unfold eval.table.KeyTable.grow
  dsimp only
  obtain ⟨size,hsize,hsv⟩ := spec_imp_exists (Lemma.Bytes.grown_count_spec t.slots.len)
  rw [hsize, bind_ok]
  have hgr : t.entries.val.length + 1 ≤ size.val := by
    rw [hsv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]
    unfold Lemma.Bytes.grownSlots
    split <;> omega
  obtain ⟨sl, hsl, hslv, -⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize size (by rfl))
  rw [hsl, bind_ok]
  unfold eval.table.KeyTable.reindex
  have hs0 : SlotsOf t.entries.val sl.val (0#usize : Usize).val := by
    rw [hslv]; exact slotsOf_replicate _ _
  obtain ⟨⟨_,s⟩, hs, rfl, hsl', hsf⟩ := spec_imp_exists (grow_loop_spec t.entries t.slots sl 0#usize
    (by simp) (by rw [hslv]; simp; omega) hs0)
  simp only [hs, bind_ok, uncurry, spec_ok]
  have hsl2 : s.val.length = size.val := by rw [hsl', hslv]; simp
  exact ⟨trivial, by rw [hsl2]; exact hgr, (wfKeyTable_iff _).mpr ⟨hnd, by dsimp only; omega, hsf⟩,
    by rw [hsl2, hsv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]⟩

/-- `KeyTable::grow` keeps the entries and gives an index with at least the slots of the entries and
one more, that indexes them. -/
theorem grow_spec (t : eval.table.KeyTable) (hw : WfKeyTable t)
    (hroom : t.entries.val.length + 1 ≤ Usize.max) :
    eval.table.KeyTable.grow t ⦃ t1 => t1.entries = t.entries ∧
      t.entries.val.length + 1 ≤ t1.slots.val.length ∧ WfKeyTable t1 ⦄ := by
  exact spec_mono (grow_exact t hw hroom) fun _ ok => ⟨ok.1,ok.2.1,ok.2.2.1⟩

/-! ## Adding an entry -/

/-- What `KeyTable::insert` does: a key that no entry has gets an entry after the entries, and
whether it had none; a table with an entry of the key is kept. -/
def Inserted (t : eval.table.KeyTable) (key : Usize × Usize × Usize) (value : Usize) :
    Bool × eval.table.KeyTable → Prop
  | (added, t') =>
    (added = true ∧ (∀ e ∈ t.entries.val, e.key ≠ key) ∧
      t'.entries.val = t.entries.val ++ [{ key := key, value := value }]) ∨
    (added = false ∧ (∃ e ∈ t.entries.val, e.key = key) ∧ t' = t)

/-- `KeyTable::insert` adds the entry of a key that no entry has, after the entries, and keeps the
table well formed; a table with an entry of the key is kept. A new key needs one more entry than
there are to be counted: the table may then have as many entries as a `usize` counts. -/
theorem insert_spec' (t : eval.table.KeyTable) (key : Usize × Usize × Usize) (value : Usize)
    (hw : WfKeyTable t)
    (hroom : (∀ e ∈ t.entries.val, e.key ≠ key) → t.entries.val.length + 1 ≤ Usize.max) :
    eval.table.KeyTable.insert t key value ⦃ p =>
      Inserted t key value p ∧ WfKeyTable p.2 ⦄ := by
  unfold eval.table.KeyTable.insert
  obtain ⟨o, ho, hof⟩ := spec_imp_exists (position_spec t key hw)
  rw [ho, bind_ok]
  cases o with
  | some i =>
    obtain ⟨e, he, hek⟩ := hof
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
      spec_ok]
    exact ⟨Or.inr ⟨rfl, ⟨e, List.mem_of_getElem? he, hek⟩, rfl⟩, hw⟩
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
    obtain ⟨t1, ht1, ht1e, ht1l, ht1w⟩ : ∃ t1, (if i1 > i3 then eval.table.KeyTable.grow t
        else ok t) = ok t1 ∧ t1.entries = t.entries ∧
        t.entries.val.length + 1 ≤ t1.slots.val.length ∧ WfKeyTable t1 := by
      split
      · obtain ⟨t1, h1, h2⟩ := spec_imp_exists (grow_spec t hw hroom)
        exact ⟨t1, h1, h2⟩
      · rename_i hle
        have : i1.val ≤ i3.val := by scalar_tac
        have := hw.2.1.2
        refine ⟨t, rfl, rfl, ?_, hw⟩
        simp only [hlen] at hi1v
        simp only [hslen] at hi3v
        simp at hi1v hi3v
        omega
    rw [ht1, bind_ok]
    unfold eval.table.KeyTable.insert_new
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
    simp only [bind_ok,uncurry]
    rw [spec_ok]
    rw [ht1e] at hvv
    refine ⟨Or.inl ⟨rfl, hnew, hvv⟩, (wfKeyTable_iff _).mpr ⟨?_, ?_, ?_⟩⟩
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
      have hs := slotsOf_append hagr.2.2 (le_refl _) [{ key := key, value := value }]
      exact slotsOf_insert _ _ _ hs (e := { key := key, value := value }) (by simp) hH hkp _ hlv

/-- `KeyTable::insert` adds the entry of a key that no entry has, after the entries, and keeps the
table well formed; a table with an entry of the key is kept. -/
theorem insert_spec (t : eval.table.KeyTable) (key : Usize × Usize × Usize) (value : Usize)
    (hw : WfKeyTable t)
    (hroom : (∀ e ∈ t.entries.val, e.key ≠ key) → t.entries.val.length + 2 ≤ Usize.max) :
    eval.table.KeyTable.insert t key value ⦃ p =>
      Inserted t key value p ∧ WfKeyTable p.2 ⦄ :=
  insert_spec' t key value hw fun h => by have := hroom h; omega

/-- The value of a key in the table that `KeyTable::insert` gives: its value before, and otherwise
the inserted value when the key is the inserted one. The first value of a key is kept. -/
theorem keyGet_inserted {t : eval.table.KeyTable} {key : Usize × Usize × Usize} {value : Usize}
    {p : Bool × eval.table.KeyTable} (h : Inserted t key value p) (a b c : Nat) :
    keyGet p.2 a b c = (keyGet t a b c).or
      (if key.1.val = a ∧ key.2.1.val = b ∧ key.2.2.val = c then some value.val else none) := by
  obtain ⟨added, t'⟩ := p
  rcases h with ⟨-, hnew, he⟩ | ⟨-, ⟨e, he, hek⟩, ht⟩
  · simp only [keyGet_eq, he, List.find?_append, Option.map_or]
    congr 1
    by_cases hk : key.1.val = a ∧ key.2.1.val = b ∧ key.2.2.val = c
    · simp [keyIs, hk]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
      simp only [List.find?_cons, List.find?_nil]
      split
      · rename_i hm
        simp only [keyIs, Bool.and_eq_true, beq_iff_eq] at hm
        exact absurd ⟨hm.1.1, hm.1.2, hm.2⟩ hk
      · rfl
  · show keyGet t' a b c = _
    rw [ht]
    by_cases hk : key.1.val = a ∧ key.2.1.val = b ∧ key.2.2.val = c
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hk)]
      obtain ⟨h1, h2, h3⟩ := hk
      subst h1 h2 h3
      have hf : keyGet t key.1.val key.2.1.val key.2.2.val ≠ none := by
        rw [keyGet_eq]
        intro hn
        rw [Option.map_eq_none_iff, List.find?_eq_none] at hn
        exact hn e he ((keyIs_iff key e).mpr hek)
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hf
      rw [hx]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk), Option.or_none]

end Lemma.Link.TableSpec
