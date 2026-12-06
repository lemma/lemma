module
public import Proofs.Heap.Slots

/-! The index of the memo: `hash_place` gives a hash (`hash_place_ok`), `Memo::new` is an empty memo
whose index agrees (`new_spec`), `Memo::index_of` finds the entry of a place exactly when there is
one (`index_of_spec`), and `Memo::push` adds the entry of a place that has none and keeps the index
(`push_spec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.MemoSpec

open Lemma.Link Lemma.Link.HeapSpec

/-! ## The hash and the comparison of places -/

/-- `hash_place` gives a hash. -/
theorem hash_place_ok (p : eval.outcome.Place) : ∃ H, eval.outcome.hash_place p = ok H := by
  simp [eval.outcome.hash_place, eval.heap.mix, lift]

/-- `same_place` compares the frames and the expressions of places. -/
theorem same_place_eq (a b : eval.outcome.Place) :
    eval.outcome.same_place a b = ok (decide (a.frame = b.frame ∧ a.expr = b.expr)) := by
  unfold eval.outcome.same_place
  by_cases hf : a.frame = b.frame <;> simp [hf]

/-- Places are equal exactly when their frames and their expressions are. -/
theorem place_eq_iff (a b : eval.outcome.Place) :
    a = b ↔ a.frame = b.frame ∧ a.expr = b.expr := by
  obtain ⟨af, ae⟩ := a
  obtain ⟨bf, be⟩ := b
  simp

/-! ## The slots of entries -/

/-- The slots `slots` index the first `i` entries as `MemoIndexAgrees` says. -/
def SlotsOf (es : List eval.outcome.Entry) (slots : List Usize) (i : Nat) : Prop :=
  (∀ (k : Nat) (x : Usize), slots[k]? = some x → x.val ≤ i) ∧
  (∀ (k k' : Nat) (x : Usize), slots[k]? = some x → slots[k']? = some x → x.val ≠ 0 → k = k') ∧
  ∀ j < i, ∀ (e : eval.outcome.Entry), es[j]? = some e →
    ∃ H : Usize, eval.outcome.hash_place e.place = ok H ∧
      ∃ (D : Nat) (x : Usize), D < slots.length ∧ slots[(H.val + D) % slots.length]? = some x ∧
        x.val = j + 1 ∧ ∀ d' < D, ∀ y : Usize,
          slots[(H.val + d') % slots.length]? = some y → y.val ≠ 0

/-- The index of a memo agrees with its entries exactly when it has more slots than entries and its
slots index all the entries. -/
theorem memoIndexAgrees_iff (m : eval.outcome.Memo) :
    MemoIndexAgrees m ↔ m.entries.val.length < m.slots.val.length ∧
      SlotsOf m.entries.val m.slots.val m.entries.val.length := by
  constructor
  · rintro ⟨hl, hle, hd, he⟩
    exact ⟨hl, hle, hd, fun j _ e hj => he j e hj⟩
  · rintro ⟨hl, hle, hd, he⟩
    exact ⟨hl, hle, hd, fun j e hj => he j (List.getElem?_eq_some_iff.mp hj).1 e hj⟩

/-- Slots that index the first `i` entries index them in a longer list of entries. -/
theorem slotsOf_append {es : List eval.outcome.Entry} {slots : List Usize} {i : Nat}
    (hs : SlotsOf es slots i) (hi : i ≤ es.length) (es' : List eval.outcome.Entry) :
    SlotsOf (es ++ es') slots i := by
  obtain ⟨hle, hd, he⟩ := hs
  refine ⟨hle, hd, fun j hj e hje => he j hj e ?_⟩
  rw [List.getElem?_append_left (by omega)] at hje
  exact hje

/-- The index of the entry `i` plus one placed at the first empty slot from its hash. -/
theorem slotsOf_insert (es : List eval.outcome.Entry) (slots : List Usize) (i : Nat)
    (hs : SlotsOf es slots i) {e : eval.outcome.Entry} (he : es[i]? = some e)
    {H : Usize} (hH : eval.outcome.hash_place e.place = ok H) {k : Nat}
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
theorem slotsOf_replicate (es : List eval.outcome.Entry) (n : Nat) :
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

/-! ## A new memo -/

/-- `Memo::new` is a memo with no entries whose index agrees. -/
theorem new_spec : eval.outcome.Memo.new ⦃ m => m.entries.val = [] ∧ MemoIndexAgrees m ⦄ := by
  unfold eval.outcome.Memo.new
  obtain ⟨sl, hsl, hslv, -⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize 16#usize (by rfl))
  rw [hsl, bind_ok, spec_ok]
  refine ⟨rfl, (memoIndexAgrees_iff _).mpr ⟨?_, ?_⟩⟩
  · simp [hslv]
  · simp only [hslv]
    exact slotsOf_replicate _ _

/-! ## Finding the entry of a place -/

/-- What `Memo::index_of` gives: the index of an entry of the place, or none when no entry has it. -/
def IndexFinds (m : eval.outcome.Memo) (p : eval.outcome.Place) : Option Usize → Prop
  | some i => ∃ e, m.entries.val[i.val]? = some e ∧ e.place = p
  | none => ∀ (i : Nat) (e : eval.outcome.Entry), m.entries.val[i]? = some e → e.place ≠ p

/-- The slots probed from the slot of the hash `H` before the step `s` hold indices of entries of
other places. -/
def Probed (m : eval.outcome.Memo) (p : eval.outcome.Place) (H s : Nat) : Prop :=
  ∀ t < s, ∃ x : Usize, m.slots.val[(H + t) % m.slots.val.length]? = some x ∧
    x.val ≠ 0 ∧ ∀ e, m.entries.val[x.val - 1]? = some e → e.place ≠ p

/-- No entry has the place when the probe met an empty slot or probed every slot. -/
theorem indexFinds_none {m : eval.outcome.Memo} {p : eval.outcome.Place} (hx : MemoIndexAgrees m)
    {H : Usize} (hH : eval.outcome.hash_place p = ok H) {s : Nat} (hp : Probed m p H.val s)
    (hend : s = m.slots.val.length ∨
      m.slots.val[(H.val + s) % m.slots.val.length]? = some 0#usize) :
    IndexFinds m p none := by
  intro i e he hep
  obtain ⟨H', hH', D, x, hD, hxs, hxi, hbefore⟩ := hx.2.2.2 i e he
  rw [hep, hH, ok.injEq] at hH'
  subst hH'
  have hfalse : ∀ t < s, t ≠ D := by
    intro t ht h
    subst h
    obtain ⟨y, hy, -, hne⟩ := hp t ht
    rw [hxs] at hy
    cases hy
    exact hne e (by rw [hxi]; simpa using he) hep
  rcases hend with rfl | h0
  · exact hfalse D hD rfl
  · rcases Nat.lt_trichotomy D s with hlt | rfl | hgt
    · exact hfalse D hlt rfl
    · rw [hxs] at h0; cases h0; simp at hxi
    · obtain := hbefore s hgt 0#usize h0
      simp_all

theorem index_of_loop_spec (m : eval.outcome.Memo) (p : eval.outcome.Place)
    (hx : MemoIndexAgrees m) {H : Usize} (hH : eval.outcome.hash_place p = ok H) (k : Usize)
    (steps : Usize) (hs : steps.val ≤ m.slots.val.length)
    (hk : k.val = (H.val + steps.val) % m.slots.val.length)
    (hp : Probed m p H.val steps.val) :
    eval.outcome.Memo.index_of_loop m.entries m.slots p (alloc.vec.Vec.len m.slots) k none
      steps ⦃ o => IndexFinds m p o ⦄ := by
  have hn : 0 < m.slots.val.length := by have := hx.1; omega
  unfold eval.outcome.Memo.index_of_loop
  apply loop.spec_decr_nat
    (measure := fun q : Usize × Option Usize × Usize => m.slots.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ m.slots.val.length ∧
      q.1.val = (H.val + q.2.2.val) % m.slots.val.length ∧
      match q.2.1 with
      | none => Probed m p H.val q.2.2.val
      | some i => IndexFinds m p (some i))
  · rintro ⟨k, found, steps⟩ ⟨hs, hk, hf⟩
    unfold eval.outcome.Memo.index_of_loop.body
    cases found with
    | some i =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      exact hf
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      have hlen : (alloc.vec.Vec.len m.slots).val = m.slots.val.length :=
        alloc.vec.Vec.len_val _
      by_cases hlt : steps < alloc.vec.Vec.len m.slots
      · simp only [hlt, ↓reduceIte]
        have hlt' : steps.val < m.slots.val.length := by scalar_tac
        have hkl : k.val < m.slots.val.length := by rw [hk]; exact Nat.mod_lt _ hn
        obtain ⟨x, hxk⟩ : ∃ x, m.slots.val[k.val]? = some x :=
          ⟨_, List.getElem?_eq_getElem hkl⟩
        rw [vec_index_ok hxk, bind_ok]
        by_cases hx0 : x = 0#usize
        · subst hx0
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, spec_ok]
          exact indexFinds_none hx hH hf (Or.inr (by rw [← hk]; exact hxk))
        · have hx0' : x.val ≠ 0 := fun h => hx0 (usize_ext (by simp [h]))
          simp only [bne_iff_ne, ne_eq, hx0, not_false_eq_true, ↓reduceIte]
          have hxle := hx.2.1 _ _ hxk
          obtain ⟨i1, hi1, hi1v⟩ := usize_sub_ok (x := x) (y := 1#usize) (by simp; omega)
          rw [hi1, bind_ok]
          have hi1v' : i1.val = x.val - 1 := by simpa using hi1v
          obtain ⟨e, he⟩ : ∃ e, m.entries.val[i1.val]? = some e :=
            ⟨_, List.getElem?_eq_getElem (by omega)⟩
          rw [vec_index_ok he, bind_ok, same_place_eq, bind_ok]
          obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
          have hi2v' : i2.val = k.val + 1 := by simpa using hi2v
          have ek : (if i2 = alloc.vec.Vec.len m.slots then (0#usize : Usize) else i2).val =
              (H.val + (steps.val + 1)) % m.slots.val.length := by
            rw [← Nat.add_assoc, ← mod_step hn, ← hk]
            by_cases e : i2 = alloc.vec.Vec.len m.slots
            · have : k.val + 1 = m.slots.val.length := by
                have := congrArg UScalar.val e; rw [hlen] at this; omega
              simp [e, this]
            · have : k.val + 1 ≠ m.slots.val.length := by
                intro h'; apply e; apply usize_ext; rw [hlen]; omega
              simp [e, this, hi2v']
          obtain ⟨s1, hs1, hs1v⟩ := usize_add_ok (x := steps) (y := 1#usize) (by simp; scalar_tac)
          have hs1v' : s1.val = steps.val + 1 := by simpa using hs1v
          by_cases hb : e.place.frame = p.frame ∧ e.place.expr = p.expr
          · have hb' : e.place = p := (place_eq_iff _ _).mpr hb
            simp only [hb, and_self, decide_true, ↓reduceIte, bind_ok, hi2, hs1]
            split
            · rename_i h; simp only [bind_ok, spec_ok]
              refine ⟨⟨by omega, ?_, ⟨e, he, hb'⟩⟩, by omega⟩
              have := ek; rw [ite_eq_left h] at this; rw [this, hs1v']
            · rename_i h; simp only [bind_ok, spec_ok]
              refine ⟨⟨by omega, ?_, ⟨e, he, hb'⟩⟩, by omega⟩
              have := ek; rw [ite_eq_right h] at this; rw [this, hs1v']
          · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, hi2, hs1]
            have hp' : Probed m p H.val (steps.val + 1) := by
              intro t ht
              rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
              · exact hf t ht
              · refine ⟨x, by rw [← hk]; exact hxk, hx0', fun e' he' => ?_⟩
                rw [← hi1v', he] at he'
                cases he'
                exact fun h => hb ((place_eq_iff _ _).mp h)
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
        have hge : steps.val = m.slots.val.length := by scalar_tac
        exact indexFinds_none hx hH hf (Or.inl hge)
  · exact ⟨hs, hk, hp⟩

/-- `Memo::index_of` gives the index of an entry of the place, or none when no entry has it. -/
theorem index_of_spec (m : eval.outcome.Memo) (p : eval.outcome.Place) (hx : MemoIndexAgrees m) :
    eval.outcome.Memo.index_of m p ⦃ o => IndexFinds m p o ⦄ := by
  have hn : 0 < m.slots.val.length := by have := hx.1; omega
  unfold eval.outcome.Memo.index_of
  obtain ⟨H, hH⟩ := hash_place_ok p
  rw [hH, bind_ok]
  obtain ⟨k, hk, hkv⟩ := usize_rem_ok (x := H) (y := alloc.vec.Vec.len m.slots)
    (by have := alloc.vec.Vec.len_val m.slots; simp only [alloc.vec.Vec.length] at this; omega)
  rw [hk, bind_ok]
  exact index_of_loop_spec m p hx hH k 0#usize (by simp) (by rw [hkv]; simp)
    (fun t ht => absurd ht (by simp))

/-- When the places of the entries are distinct, `Memo::index_of` gives the index of the entry of
the place exactly. -/
theorem index_of_exact (m : eval.outcome.Memo) (p : eval.outcome.Place) (hx : MemoIndexAgrees m)
    (hd : (m.entries.val.map (·.place)).Nodup) :
    eval.outcome.Memo.index_of m p ⦃ o => ∀ (i : Nat),
      o.map (·.val) = some i ↔ ∃ e, m.entries.val[i]? = some e ∧ e.place = p ⦄ := by
  refine spec_mono (index_of_spec m p hx) ?_
  intro o ho i
  cases o with
  | none =>
    simp only [Option.map_none, reduceCtorEq, false_iff]
    rintro ⟨e, he, hep⟩
    exact ho i e he hep
  | some j =>
    obtain ⟨e, he, hep⟩ := ho
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨e, he, hep⟩
    · rintro ⟨e', he', hep'⟩
      have h1 : (m.entries.val.map (·.place))[j.val]? = some p := by simp [he, hep]
      have h2 : (m.entries.val.map (·.place))[i]? = some p := by simp [he', hep']
      exact List.Nodup.eq_of_getElem?_eq hd (List.getElem?_eq_some_iff.mp h1).1
        (h1.trans h2.symm)

/-! ## Adding an entry -/

theorem grow_loop_spec (es : alloc.vec.Vec eval.outcome.Entry) (slots : alloc.vec.Vec Usize)
    (i : Usize) (hi : i.val ≤ es.val.length) (hlen : es.val.length < slots.val.length)
    (hs : SlotsOf es.val slots.val i.val) :
    eval.outcome.Memo.grow_loop es slots i ⦃ s =>
      s.val.length = slots.val.length ∧ SlotsOf es.val s.val es.val.length ⦄ := by
  unfold eval.outcome.Memo.grow_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Usize × Usize => es.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ es.val.length ∧ q.1.val.length = slots.val.length ∧
      SlotsOf es.val q.1.val q.2.val)
  · rintro ⟨sl, i⟩ ⟨hi, hl, hs⟩
    dsimp only at hi hl hs ⊢
    unfold eval.outcome.Memo.grow_loop.body
    by_cases hlt : i < alloc.vec.Vec.len es
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < es.val.length := by scalar_tac
      obtain ⟨e, he⟩ : ∃ e, es.val[i.val]? = some e :=
        ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok he, bind_ok]
      obtain ⟨H, hH⟩ := hash_place_ok e.place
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
      exact ⟨hl, this ▸ hs⟩
  · exact ⟨hi, rfl, hs⟩

/-- `Memo::grow` keeps the entries and gives an index with more slots than the entries and one
more, that agrees with them. -/
theorem grow_spec (m : eval.outcome.Memo) (hx : MemoIndexAgrees m)
    (hroom : m.entries.val.length + 2 ≤ Usize.max) :
    eval.outcome.Memo.grow m ⦃ m1 => m1.entries = m.entries ∧
      m.entries.val.length + 1 < m1.slots.val.length ∧ MemoIndexAgrees m1 ⦄ := by
  have hn := hx.1
  unfold eval.outcome.Memo.grow
  obtain ⟨half, hhalf, hhv⟩ := UScalar.div_spec core.num.Usize.MAX (y := 2#usize) (by simp)
  rw [hhalf, bind_ok]
  obtain ⟨size, hsize, hsv⟩ : ∃ size : Usize,
      (if alloc.vec.Vec.len m.slots ≤ half then alloc.vec.Vec.len m.slots * 2#usize
        else ok core.num.Usize.MAX) = ok size ∧ m.entries.val.length + 1 < size.val := by
    split
    · rename_i hle
      have hle' : m.slots.val.length ≤ Usize.max / 2 := by
        have : half.val ≤ Usize.max / 2 := by rw [hhv]; simp [core.num.Usize.MAX]
        scalar_tac
      obtain ⟨z, hz, hv⟩ := spec_imp_exists (UScalar.mul_spec (x := alloc.vec.Vec.len m.slots)
        (y := 2#usize) (by scalar_tac))
      exact ⟨z, hz, by simp at hv; omega⟩
    · exact ⟨_, rfl, by simp [core.num.Usize.MAX]; omega⟩
  rw [hsize, bind_ok]
  obtain ⟨sl, hsl, hslv, -⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize size (by rfl))
  rw [hsl, bind_ok]
  have hs0 : SlotsOf m.entries.val sl.val (0#usize : Usize).val := by
    rw [hslv]; exact slotsOf_replicate _ _
  obtain ⟨s, hs, hsl', hsf⟩ := spec_imp_exists (grow_loop_spec m.entries sl 0#usize (by simp)
    (by rw [hslv]; simp; omega) hs0)
  rw [hs, bind_ok, spec_ok]
  have hsl2 : m.entries.val.length + 1 < s.val.length := by rw [hsl', hslv]; simp; omega
  exact ⟨rfl, hsl2, (memoIndexAgrees_iff _).mpr ⟨by dsimp only; omega, hsf⟩⟩

/-- `Memo::push` adds the entry of a place that no entry has, after the entries, and keeps the index
agreeing with them. -/
theorem push_spec (m : eval.outcome.Memo) (entry : eval.outcome.Entry) (hx : MemoIndexAgrees m)
    (hnew : ∀ (i : Nat) (e : eval.outcome.Entry), m.entries.val[i]? = some e →
      e.place ≠ entry.place)
    (hroom : m.entries.val.length + 2 ≤ Usize.max) :
    eval.outcome.Memo.push m entry ⦃ m' => m'.entries.val = m.entries.val ++ [entry] ∧
      MemoIndexAgrees m' ⦄ := by
  unfold eval.outcome.Memo.push
  obtain ⟨o, ho, hof⟩ := spec_imp_exists (index_of_spec m entry.place hx)
  rw [ho, bind_ok]
  have hon : o = none := by
    cases o with
    | none => rfl
    | some i =>
      obtain ⟨e, he, hep⟩ := hof
      exact absurd hep (hnew _ e he)
  subst hon
  simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
    not_false_eq_true, massert_True, bind_ok]
  have hlen : (alloc.vec.Vec.len m.entries).val = m.entries.val.length := alloc.vec.Vec.len_val _
  have hslen : (alloc.vec.Vec.len m.slots).val = m.slots.val.length := alloc.vec.Vec.len_val _
  obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := alloc.vec.Vec.len m.entries) (y := 1#usize)
    (by simp only [hlen]; simp; omega)
  rw [hi1, bind_ok]
  obtain ⟨i3, hi3, hi3v⟩ := UScalar.div_spec (alloc.vec.Vec.len m.slots) (y := 2#usize) (by simp)
  rw [hi3, bind_ok]
  obtain ⟨m1, hm1, hm1e, hm1l, hm1x⟩ : ∃ m1, (if i1 > i3 then eval.outcome.Memo.grow m
      else ok m) = ok m1 ∧ m1.entries = m.entries ∧
      m.entries.val.length + 1 < m1.slots.val.length ∧ MemoIndexAgrees m1 := by
    split
    · obtain ⟨m1, h1, h2⟩ := spec_imp_exists (grow_spec m hx hroom)
      exact ⟨m1, h1, h2⟩
    · rename_i hle
      have : i1.val ≤ i3.val := by scalar_tac
      have := hx.1
      refine ⟨m, rfl, rfl, ?_, hx⟩
      simp only [hlen] at hi1v
      simp only [hslen] at hi3v
      simp at hi1v hi3v
      omega
  rw [hm1, bind_ok]
  obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec m1.entries entry
    (by rw [hm1e]; omega))
  rw [hv, bind_ok]
  obtain ⟨H, hH⟩ := hash_place_ok entry.place
  rw [hH, bind_ok]
  have hagr := (memoIndexAgrees_iff m1).mp hm1x
  rw [hm1e] at hagr
  have hz : ∃ j : Nat, (alloc.vec.Vec.deref m1.slots).val[j]? = some 0#usize := by
    rw [deref_val]
    exact exists_zero_slot m1.slots.val m.entries.val.length hagr.1 hagr.2.1 hagr.2.2.1
  obtain ⟨k, hk, hkp⟩ := spec_imp_exists (empty_slot_spec (alloc.vec.Vec.deref m1.slots) H hz)
  rw [deref_val] at hkp
  rw [hk, bind_ok]
  have hkl : k.val < m1.slots.val.length := by
    obtain ⟨D, -, e, -, -⟩ := hkp; rw [e]; exact Nat.mod_lt _ (by omega)
  obtain ⟨x0, hx0⟩ : ∃ x, m1.slots.val[k.val]? = some x := ⟨_, List.getElem?_eq_getElem hkl⟩
  rw [vec_index_mut_ok hx0, bind_ok]
  show (ok _ : Result _) ⦃ _ ⦄
  rw [spec_ok]
  rw [hm1e] at hvv
  refine ⟨hvv, (memoIndexAgrees_iff _).mpr ⟨?_, ?_⟩⟩
  · simp only [alloc.vec.Vec.set_val_eq, List.length_set, hvv, List.length_append,
      List.length_singleton]
    omega
  · simp only [alloc.vec.Vec.set_val_eq, hvv, List.length_append, List.length_singleton]
    have hlv : (alloc.vec.Vec.len v).val = m.entries.val.length + 1 := by
      rw [alloc.vec.Vec.len_val]; simp [alloc.vec.Vec.length, hvv]
    have hs := slotsOf_append hagr.2 (le_refl _) [entry]
    exact slotsOf_insert _ _ _ hs (by simp) hH hkp _ hlv

end Lemma.Link.MemoSpec
