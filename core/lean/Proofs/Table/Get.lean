module
public import Proofs.Heap.Slots

/-! A table of keys (`eval/table.rs`): `hash_key` gives a hash (`hash_key_ok`), `same_key` compares
keys (`same_key_eq`), `KeyTable::position` finds the entry of a key exactly when there is one
(`position_spec`), and `KeyTable::get` gives the value of the entry of the key, `keyGet`, when the
table is well formed (`get_eq`, `get_spec`, `get_rep`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.TableSpec

open Lemma.Link Lemma.Link.HeapSpec

/-! ## The hash and the comparison of keys -/

/-- `hash_key` gives a hash. -/
theorem hash_key_ok (key : Usize × Usize × Usize) : ∃ H, eval.table.hash_key key = ok H := by
  obtain ⟨a, b, c⟩ := key
  simp [eval.table.hash_key, eval.heap.mix, lift]

/-- `same_key` compares the parts of keys. -/
theorem same_key_eq (a b : Usize × Usize × Usize) :
    eval.table.same_key a b = ok (decide (a = b)) := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  unfold eval.table.same_key
  by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> simp [h1, h2]

/-- The entry has the key whose parts are `a`, `b` and `c` (the search of `keyGet`). -/
def keyIs (a b c : Nat) (e : eval.table.KeyEntry) : Bool :=
  e.key.1.val == a && e.key.2.1.val == b && e.key.2.2.val == c

/-- An entry has the key exactly when it has its parts. -/
theorem keyIs_iff (key : Usize × Usize × Usize) (e : eval.table.KeyEntry) :
    keyIs key.1.val key.2.1.val key.2.2.val e = true ↔ e.key = key := by
  obtain ⟨a, b, c⟩ := key
  obtain ⟨⟨a', b', c'⟩, v⟩ := e
  simp only [keyIs, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨usize_ext h1, usize_ext h2, usize_ext h3⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨⟨rfl, rfl⟩, rfl⟩

theorem keyGet_eq (t : eval.table.KeyTable) (a b c : Nat) :
    keyGet t a b c = (t.entries.val.find? (keyIs a b c)).map (·.value.val) := rfl

/-! ## Finding the entry of a key -/

/-- What `KeyTable::position` gives: the index of an entry of the key, or none when no entry has
it. -/
def PositionFinds (t : eval.table.KeyTable) (key : Usize × Usize × Usize) : Option Usize → Prop
  | some i => ∃ e, t.entries.val[i.val]? = some e ∧ e.key = key
  | none => ∀ (i : Nat) (e : eval.table.KeyEntry), t.entries.val[i]? = some e → e.key ≠ key

/-- The slots probed from the slot of the hash `H` before the step `s` hold indices of entries of
other keys. -/
def Probed (t : eval.table.KeyTable) (key : Usize × Usize × Usize) (H s : Nat) : Prop :=
  ∀ u < s, ∃ x : Usize, t.slots.val[(H + u) % t.slots.val.length]? = some x ∧
    x.val ≠ 0 ∧ ∀ e, t.entries.val[x.val - 1]? = some e → e.key ≠ key

/-- No entry has the key when the probe met an empty slot or probed every slot. -/
theorem positionFinds_none {t : eval.table.KeyTable} {key : Usize × Usize × Usize}
    (hw : WfKeyTable t) {H : Usize} (hH : eval.table.hash_key key = ok H) {s : Nat}
    (hp : Probed t key H.val s)
    (hend : s = t.slots.val.length ∨
      t.slots.val[(H.val + s) % t.slots.val.length]? = some 0#usize) :
    PositionFinds t key none := by
  intro i e he hek
  obtain ⟨H', hH', D, x, hD, hxs, hxi, hbefore⟩ := hw.2.2.2.2 i e he
  rw [hek, hH, ok.injEq] at hH'
  subst hH'
  have hfalse : ∀ u < s, u ≠ D := by
    intro u hu h
    subst h
    obtain ⟨y, hy, -, hne⟩ := hp u hu
    rw [hxs] at hy
    cases hy
    exact hne e (by rw [hxi]; simpa using he) hek
  rcases hend with rfl | h0
  · exact hfalse D hD rfl
  · rcases Nat.lt_trichotomy D s with hlt | rfl | hgt
    · exact hfalse D hlt rfl
    · rw [hxs] at h0; cases h0; simp at hxi
    · obtain := hbefore s hgt 0#usize h0
      simp_all

theorem position_loop_spec (t : eval.table.KeyTable) (key : Usize × Usize × Usize)
    (hw : WfKeyTable t) {H : Usize} (hH : eval.table.hash_key key = ok H) (k : Usize)
    (steps : Usize) (hs : steps.val ≤ t.slots.val.length)
    (hk : k.val = (H.val + steps.val) % t.slots.val.length)
    (hp : Probed t key H.val steps.val) :
    eval.table.KeyTable.position_loop t.entries t.slots key (alloc.vec.Vec.len t.slots) k none
      steps ⦃ o => PositionFinds t key o ⦄ := by
  have hn : 0 < t.slots.val.length := by have := hw.2.1; omega
  unfold eval.table.KeyTable.position_loop
  apply loop.spec_decr_nat
    (measure := fun q : Usize × Option Usize × Usize => t.slots.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ t.slots.val.length ∧
      q.1.val = (H.val + q.2.2.val) % t.slots.val.length ∧
      match q.2.1 with
      | none => Probed t key H.val q.2.2.val
      | some i => PositionFinds t key (some i))
  · rintro ⟨k, found, steps⟩ ⟨hs, hk, hf⟩
    unfold eval.table.KeyTable.position_loop.body
    cases found with
    | some i =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      exact hf
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      have hlen : (alloc.vec.Vec.len t.slots).val = t.slots.val.length :=
        alloc.vec.Vec.len_val _
      by_cases hlt : steps < alloc.vec.Vec.len t.slots
      · simp only [hlt, ↓reduceIte]
        have hlt' : steps.val < t.slots.val.length := by scalar_tac
        have hkl : k.val < t.slots.val.length := by rw [hk]; exact Nat.mod_lt _ hn
        obtain ⟨x, hxk⟩ : ∃ x, t.slots.val[k.val]? = some x :=
          ⟨_, List.getElem?_eq_getElem hkl⟩
        rw [vec_index_ok hxk, bind_ok]
        by_cases hx0 : x = 0#usize
        · subst hx0
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, spec_ok]
          exact positionFinds_none hw hH hf (Or.inr (by rw [← hk]; exact hxk))
        · have hx0' : x.val ≠ 0 := fun h => hx0 (usize_ext (by simp [h]))
          simp only [bne_iff_ne, ne_eq, hx0, not_false_eq_true, ↓reduceIte]
          have hxle := hw.2.2.1 _ _ hxk
          obtain ⟨i1, hi1, hi1v⟩ := usize_sub_ok (x := x) (y := 1#usize) (by simp; omega)
          rw [hi1, bind_ok]
          have hi1v' : i1.val = x.val - 1 := by simpa using hi1v
          obtain ⟨e, he⟩ : ∃ e, t.entries.val[i1.val]? = some e :=
            ⟨_, List.getElem?_eq_getElem (by omega)⟩
          rw [vec_index_ok he, bind_ok, same_key_eq, bind_ok]
          obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
          have hi2v' : i2.val = k.val + 1 := by simpa using hi2v
          have ek : (if i2 = alloc.vec.Vec.len t.slots then (0#usize : Usize) else i2).val =
              (H.val + (steps.val + 1)) % t.slots.val.length := by
            rw [← Nat.add_assoc, ← mod_step hn, ← hk]
            by_cases e : i2 = alloc.vec.Vec.len t.slots
            · have : k.val + 1 = t.slots.val.length := by
                have := congrArg UScalar.val e; rw [hlen] at this; omega
              simp [e, this]
            · have : k.val + 1 ≠ t.slots.val.length := by
                intro h'; apply e; apply usize_ext; rw [hlen]; omega
              simp [e, this, hi2v']
          obtain ⟨s1, hs1, hs1v⟩ := usize_add_ok (x := steps) (y := 1#usize) (by simp; scalar_tac)
          have hs1v' : s1.val = steps.val + 1 := by simpa using hs1v
          by_cases hb : e.key = key
          · simp only [hb, decide_true, ↓reduceIte, bind_ok, hi2, hs1]
            split
            · rename_i h; simp only [bind_ok, spec_ok]
              refine ⟨⟨by omega, ?_, ⟨e, he, hb⟩⟩, by omega⟩
              have := ek; rw [ite_eq_left h] at this; rw [this, hs1v']
            · rename_i h; simp only [bind_ok, spec_ok]
              refine ⟨⟨by omega, ?_, ⟨e, he, hb⟩⟩, by omega⟩
              have := ek; rw [ite_eq_right h] at this; rw [this, hs1v']
          · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, hi2, hs1]
            have hp' : Probed t key H.val (steps.val + 1) := by
              intro u hu
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
              · exact hf u hu
              · refine ⟨x, by rw [← hk]; exact hxk, hx0', fun e' he' => ?_⟩
                rw [← hi1v', he] at he'
                cases he'
                exact hb
            split
            · rename_i h; simp only [bind_ok, spec_ok]
              refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
              · have := ek; rw [ite_eq_left h] at this; rw [this, hs1v']
              · simp only [hs1v']; exact hp'
            · rename_i h; simp only [bind_ok, spec_ok]
              refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
              · have := ek; rw [ite_eq_right h] at this; rw [this, hs1v']
              · simp only [hs1v']; exact hp'
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hge : steps.val = t.slots.val.length := by scalar_tac
        exact positionFinds_none hw hH hf (Or.inl hge)
  · exact ⟨hs, hk, hp⟩

/-- `KeyTable::position` gives the index of an entry of the key, or none when no entry has it. -/
theorem position_spec (t : eval.table.KeyTable) (key : Usize × Usize × Usize)
    (hw : WfKeyTable t) :
    eval.table.KeyTable.position t key ⦃ o => PositionFinds t key o ⦄ := by
  have hn : 0 < t.slots.val.length := by have := hw.2.1; omega
  unfold eval.table.KeyTable.position
  obtain ⟨H, hH⟩ := hash_key_ok key
  rw [hH, bind_ok]
  obtain ⟨k, hk, hkv⟩ := usize_rem_ok (x := H) (y := alloc.vec.Vec.len t.slots)
    (by have := alloc.vec.Vec.len_val t.slots; simp only [alloc.vec.Vec.length] at this; omega)
  rw [hk, bind_ok]
  exact position_loop_spec t key hw hH k 0#usize (by simp) (by rw [hkv]; simp)
    (fun u hu => absurd hu (by simp))

/-- The entry that the search of `keyGet` finds, by the index of an entry of the key: the keys of
the entries of a well formed table are distinct. -/
theorem find?_of_position {t : eval.table.KeyTable} (hw : WfKeyTable t)
    {key : Usize × Usize × Usize} {i : Nat} {e : eval.table.KeyEntry}
    (he : t.entries.val[i]? = some e) (hk : e.key = key) :
    t.entries.val.find? (keyIs key.1.val key.2.1.val key.2.2.val) = some e := by
  have hi := (List.getElem?_eq_some_iff.mp he).1
  have hei : t.entries.val[i] = e := (List.getElem?_eq_some_iff.mp he).2
  apply List.find?_eq_some_iff_getElem.mpr
  refine ⟨(keyIs_iff key e).mpr hk, i, hi, hei, ?_⟩
  intro j hj
  rw [Bool.not_eq_true']
  by_contra hpj
  have hjk : t.entries.val[j].key = key := (keyIs_iff key _).mp (by simpa using hpj)
  have hl : j < (t.entries.val.map fun e => (e.key.1.val, e.key.2.1.val, e.key.2.2.val)).length :=
    by simp; omega
  have := (List.Nodup.getElem_inj_iff hw.1 (i := j) (j := i) (hi := hl) (hj := by simp; omega)).mp
    (by simp [hjk, hk, hei])
  omega

/-- No entry is found by the search of `keyGet` when no entry has the key. -/
theorem find?_of_none {t : eval.table.KeyTable} {key : Usize × Usize × Usize}
    (h : PositionFinds t key none) :
    t.entries.val.find? (keyIs key.1.val key.2.1.val key.2.2.val) = none := by
  rw [List.find?_eq_none]
  intro x hx hp
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  exact h i x hi ((keyIs_iff key x).mp hp)

/-! ## The value of a key -/

/-- `KeyTable::get` of a well formed table gives the value of the entry of the key. -/
theorem get_eq (t : eval.table.KeyTable) (key : Usize × Usize × Usize) (hw : WfKeyTable t) :
    eval.table.KeyTable.get t key =
      ok ((t.entries.val.find? (keyIs key.1.val key.2.1.val key.2.2.val)).map (·.value)) := by
  unfold eval.table.KeyTable.get
  obtain ⟨o, ho, hof⟩ := spec_imp_exists (position_spec t key hw)
  rw [ho, bind_ok]
  cases o with
  | none => simp [find?_of_none hof]
  | some i =>
    obtain ⟨e, he, hek⟩ := hof
    dsimp only
    rw [vec_index_ok he, bind_ok, find?_of_position hw he hek]
    rfl

/-- `KeyTable::get` of a well formed table gives `keyGet`. -/
theorem get_spec (t : eval.table.KeyTable) (key : Usize × Usize × Usize) (hw : WfKeyTable t) :
    eval.table.KeyTable.get t key ⦃ r =>
      r.map (·.val) = keyGet t key.1.val key.2.1.val key.2.2.val ⦄ := by
  rw [get_eq t key hw, spec_ok, keyGet_eq, Option.map_map]
  rfl

/-- `KeyTable::get` of a table that holds the function `f` of keys gives `f`. -/
theorem get_rep {t : eval.table.KeyTable} {f : Nat → Nat → Nat → Option Nat}
    (h : KeyTableRep t f) (a b c : Usize) :
    eval.table.KeyTable.get t (a, b, c) ⦃ r => r.map (·.val) = f a.val b.val c.val ⦄ := by
  have := get_spec t (a, b, c) h.1
  rw [h.2] at this
  exact this

end Lemma.Link.TableSpec
