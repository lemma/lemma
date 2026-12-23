module
public import Proofs.Memo.Index
import all Aeneas.Data.List.List

/-! The memo of the search as a stack: `Memo::pop` gives back the memo before the last
`Memo::push`.

`MemoIndexAgrees` does not say enough for `pop`: emptying the slot of the last entry keeps every
other entry found only when no other entry's probe run passes through that slot. The order of the
pushes gives it: an entry is put at the first empty slot from its hash, so the slots before it on
its run hold entries pushed before it (`SlotsOrd`). `grow` puts the entries back in their order, so
it keeps the order too.

* `SlotsOrd`, `MemoOrd`: the slots before the slot of an entry on its run hold earlier entries.
* `slotsOrd_insert`, `reindex_loop_ord_spec`, `grow_ord_spec`, `push_ord_spec`: `push` keeps it.
* `new_ord_spec`: a new memo has it.
* `pop_loop_spec`, `pop_spec`: `pop` gives the last entry and the memo of the entries before it,
  with the order kept. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.MemoSpec

open Lemma.Link Lemma.Link.HeapSpec

/-- The slots on the run of an entry before its slot hold earlier entries (indices at most the
entry's). -/
def SlotsOrd (es : List eval.outcome.Entry) (slots : List Usize) (i : Nat) : Prop :=
  ∀ j < i, ∀ (e : eval.outcome.Entry), es[j]? = some e → ∀ H : Usize,
    eval.outcome.hash_place e.place = ok H → ∀ D < slots.length, ∀ x : Usize,
      slots[(H.val + D) % slots.length]? = some x → x.val = j + 1 →
      ∀ d' < D, ∀ y : Usize, slots[(H.val + d') % slots.length]? = some y → y.val ≤ j

/-- A memo whose index agrees with its entries in the order they were pushed. -/
def MemoOrd (m : eval.outcome.Memo) : Prop :=
  MemoIndexAgrees m ∧ SlotsOrd m.entries.val m.slots.val m.entries.val.length

/-- The probe index depends only on the sequence of places. Replacing a
witness keeps every slot, including collision chains, in the same position. -/
theorem MemoOrd.same_places {m : eval.outcome.Memo} (ord : MemoOrd m)
    {es : alloc.vec.Vec eval.outcome.Entry}
    (same : es.val.map (·.place) = m.entries.val.map (·.place)) :
    MemoOrd {m with entries := es} := by
  have len : es.val.length = m.entries.val.length := by simpa using congrArg List.length same
  have before (i : Nat) (e : eval.outcome.Entry) (atIndex : es.val[i]? = some e) :
      ∃ old, m.entries.val[i]? = some old ∧ old.place = e.place := by
    have eq := congrArg (fun xs => xs[i]?) same
    simp only [List.getElem?_map,atIndex,Option.map_some] at eq
    exact Option.map_eq_some_iff.mp eq.symm
  obtain ⟨⟨size,slots,unique,found⟩,ordered⟩ := ord
  exact ⟨⟨by simpa only [len] using size,
    fun k x hk => by simpa only [len] using slots k x hk,unique,by
      intro i e atIndex
      obtain ⟨old,atOld,place⟩ := before i e atIndex
      rw [← place]
      exact found i old atOld⟩, by
    intro i hi e atIndex
    obtain ⟨old,atOld,place⟩ := before i e atIndex
    rw [← place]
    exact ordered i (by rwa [← len]) old atOld⟩

theorem mod_add_inj {H a b n : Nat} (ha : a < n) (hb : b < n)
    (h : (H + a) % n = (H + b) % n) : a = b := by
  rcases Nat.le_total a b with hab | hab
  · have := Nat.sub_mod_eq_zero_of_mod_eq h.symm
    rw [show H + b - (H + a) = b - a by omega, Nat.mod_eq_of_lt (by omega)] at this
    omega
  · have := Nat.sub_mod_eq_zero_of_mod_eq h
    rw [show H + a - (H + b) = a - b by omega, Nat.mod_eq_of_lt (by omega)] at this
    omega

/-- The slots before the slot of an entry on its run are not empty. -/
theorem slotsOf_path {es : List eval.outcome.Entry} {slots : List Usize} {i : Nat}
    (hs : SlotsOf es slots i) {j : Nat} (hj : j < i) {e : eval.outcome.Entry}
    (he : es[j]? = some e) {H : Usize} (hH : eval.outcome.hash_place e.place = ok H) {D : Nat}
    (hD : D < slots.length) {x : Usize} (hx : slots[(H.val + D) % slots.length]? = some x)
    (hxv : x.val = j + 1) :
    ∀ d' < D, ∀ y : Usize, slots[(H.val + d') % slots.length]? = some y → y.val ≠ 0 := by
  obtain ⟨H', hH', D', x', hD', hx', hxv', hb⟩ := hs.2.2 j hj e he
  rw [hH] at hH'
  obtain rfl := Result.ok_injective hH'
  have hxx : x' = x := Lemma.Link.HeapSpec.usize_ext (by omega)
  subst hxx
  have hp := hs.2.1 _ _ x' hx hx' (by omega)
  have hDD : D = D' := mod_add_inj hD hD' hp
  subst hDD
  exact hb

/-- Slots in order index them in a longer list of entries. -/
theorem slotsOrd_append {es : List eval.outcome.Entry} {slots : List Usize} {i : Nat}
    (hs : SlotsOrd es slots i) (hi : i ≤ es.length) (es' : List eval.outcome.Entry) :
    SlotsOrd (es ++ es') slots i := by
  intro j hj e hje
  rw [List.getElem?_append_left (by omega)] at hje
  exact hs j hj e hje

/-- Slots that are all empty are in order. -/
theorem slotsOrd_zero (es : List eval.outcome.Entry) (slots : List Usize) : SlotsOrd es slots 0 :=
  fun j hj => absurd hj (Nat.not_lt_zero j)

/-- The entry `i` put at the first empty slot from its hash keeps the slots in order. -/
theorem slotsOrd_insert (es : List eval.outcome.Entry) (slots : List Usize) (i : Nat)
    (hs : SlotsOf es slots i) (ho : SlotsOrd es slots i) {e : eval.outcome.Entry}
    (he : es[i]? = some e) {H : Usize} (hH : eval.outcome.hash_place e.place = ok H) {k : Nat}
    (hk : EmptyFrom slots H.val k) (u : Usize) (hu : u.val = i + 1) :
    SlotsOrd es (slots.set k u) (i + 1) := by
  have hs' := slotsOf_insert es slots i hs he hH hk u hu
  obtain ⟨D, hD, rfl, hz, hb⟩ := hk
  have hn : 0 < slots.length := by omega
  have hK : (H.val + D) % slots.length < slots.length := Nat.mod_lt _ hn
  have hset := getElem?_set_eq slots hK u
  intro j hj e' he' H' hH' D' hD' x hx hxv d' hd' y hy
  simp only [List.length_set] at hD' hx hy
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · -- an earlier entry: its run does not reach the new slot
    have hP : (H.val + D) % slots.length ≠ (H'.val + D') % slots.length := by
      intro hP
      rw [hset, ite_eq_left hP] at hx
      cases hx
      omega
    rw [hset, ite_eq_right hP] at hx
    have hpath := slotsOf_path hs hj he' hH' hD' hx hxv
    rw [hset] at hy
    split at hy
    · rename_i hQ
      have hQ0 : slots[(H'.val + d') % slots.length]? = some 0#usize := by rw [← hQ]; exact hz
      exact absurd rfl (hpath d' hd' _ hQ0)
    · exact ho j hj e' he' H' hH' D' hD' x hx hxv d' hd' y hy
  · -- the new entry: its run is the run to the empty slot
    rw [he] at he'
    cases he'
    rw [hH] at hH'
    obtain rfl := Result.ok_injective hH'
    have hxu : x = u := Lemma.Link.HeapSpec.usize_ext (by omega)
    subst hxu
    have hP := hs'.2.1 _ _ x hx
      (by rw [hset, ite_eq_left rfl]) (by omega)
    have hDD : D' = D := mod_add_inj hD' hD hP
    subst hDD
    obtain ⟨y0, hy0, hy00⟩ := hb d' hd'
    have hQ : (H.val + D') % slots.length ≠ (H.val + d') % slots.length := by
      intro hQ
      rw [← hQ, hz] at hy0
      cases hy0
      exact hy00 rfl
    rw [hset, ite_eq_right hQ, hy0] at hy
    cases hy
    exact hs.1 _ _ hy0

/-! ## `new`, `grow` and `push` keep the order -/

/-- `Memo::new` is a memo with no entries, in order. -/
theorem new_ord_spec : eval.outcome.Memo.new ⦃ m => m.entries.val = [] ∧ MemoOrd m ⦄ :=
  spec_mono new_spec fun m ⟨he, hx⟩ => ⟨he, hx, by rw [he]; exact slotsOrd_zero _ _⟩

theorem reindex_loop_ord_spec (es : alloc.vec.Vec eval.outcome.Entry) (old slots : alloc.vec.Vec Usize)
    (i : Usize) (hi : i.val ≤ es.val.length) (hlen : es.val.length < slots.val.length)
    (hs : SlotsOf es.val slots.val i.val) (ho : SlotsOrd es.val slots.val i.val) :
    eval.outcome.Memo.reindex_loop ⟨es,old⟩ slots i ⦃ s =>
      s.1 = es ∧ s.2.val.length = slots.val.length ∧ SlotsOf es.val s.2.val es.val.length ∧
        SlotsOrd es.val s.2.val es.val.length ⦄ := by
  unfold eval.outcome.Memo.reindex_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Usize × Usize => es.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ es.val.length ∧ q.1.val.length = slots.val.length ∧
      SlotsOf es.val q.1.val q.2.val ∧ SlotsOrd es.val q.1.val q.2.val)
  · rintro ⟨sl, i⟩ ⟨hi, hl, hs, ho⟩
    dsimp only at hi hl hs ho ⊢
    unfold eval.outcome.Memo.reindex_loop.body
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
      refine ⟨⟨by omega, by simp [hl], ?_, ?_⟩, by omega⟩
      · simp only [alloc.vec.Vec.set_val_eq]
        rw [hi3v']
        exact slotsOf_insert es.val sl.val i.val hs he hH hkp i3 hi3v'
      · simp only [alloc.vec.Vec.set_val_eq]
        rw [hi3v']
        exact slotsOrd_insert es.val sl.val i.val hs ho he hH hkp i3 hi3v'
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = es.val.length := by scalar_tac
      exact ⟨trivial, hl, this ▸ hs, this ▸ ho⟩
  · exact ⟨hi, rfl, hs, ho⟩

/-- `Memo::grow` keeps the entries and their order. -/
theorem grow_ord_spec (m : eval.outcome.Memo) (hx : MemoOrd m)
    (hroom : m.entries.val.length + 2 ≤ Usize.max) :
    eval.outcome.Memo.grow m ⦃ m1 => m1.entries = m.entries ∧
      m.entries.val.length + 1 < m1.slots.val.length ∧ MemoOrd m1 ⦄ := by
  have hn := hx.1.1
  unfold eval.outcome.Memo.grow
  dsimp only
  obtain ⟨size,hsize,hsv⟩ := spec_imp_exists (Lemma.Bytes.grown_count_spec m.slots.len)
  rw [hsize, bind_ok]
  rw [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hsv
  have hgr : m.entries.val.length + 1 < size.val := by
    rw [hsv]
    unfold Lemma.Bytes.grownSlots
    split <;> omega
  obtain ⟨sl, hsl, hslv, -⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize size (by rfl))
  rw [hsl, bind_ok]
  unfold eval.outcome.Memo.reindex
  have hs0 : SlotsOf m.entries.val sl.val (0#usize : Usize).val := by
    rw [hslv]; exact slotsOf_replicate _ _
  obtain ⟨⟨_,s⟩, hs, rfl, hsl', hsf, hso⟩ := spec_imp_exists (reindex_loop_ord_spec m.entries m.slots sl 0#usize
    (by simp) (by rw [hslv]; simp; omega) hs0 (slotsOrd_zero _ _))
  simp only [hs, bind_ok, uncurry, spec_ok]
  have hsl2 : m.entries.val.length + 1 < s.val.length := by rw [hsl', hslv]; simp; omega
  exact ⟨trivial, hsl2, (memoIndexAgrees_iff _).mpr ⟨by dsimp only; omega, hsf⟩, hso⟩

/-- `Memo::push` adds the entry of a place that no entry has, after the entries, in order. -/
theorem push_ord_spec (m : eval.outcome.Memo) (entry : eval.outcome.Entry) (hx : MemoOrd m)
    (hnew : ∀ (i : Nat) (e : eval.outcome.Entry), m.entries.val[i]? = some e →
      e.place ≠ entry.place)
    (hroom : m.entries.val.length + 2 ≤ Usize.max) :
    eval.outcome.Memo.push m entry ⦃ m' => m'.entries.val = m.entries.val ++ [entry] ∧
      MemoOrd m' ⦄ := by
  unfold eval.outcome.Memo.push
  obtain ⟨o, ho, hof⟩ := spec_imp_exists (index_of_spec m entry.place hx.1)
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
      m.entries.val.length + 1 < m1.slots.val.length ∧ MemoOrd m1 := by
    split
    · obtain ⟨m1, h1, h2⟩ := spec_imp_exists (grow_ord_spec m hx hroom)
      exact ⟨m1, h1, h2⟩
    · rename_i hle
      have : i1.val ≤ i3.val := by scalar_tac
      have := hx.1.1
      refine ⟨m, rfl, rfl, ?_, hx⟩
      simp only [hlen] at hi1v
      simp only [hslen] at hi3v
      simp at hi1v hi3v
      omega
  rw [hm1, bind_ok]
  unfold eval.outcome.Memo.insert_new
  obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec m1.entries entry
    (by rw [hm1e]; omega))
  rw [hv, bind_ok]
  obtain ⟨H, hH⟩ := hash_place_ok entry.place
  rw [hH, bind_ok]
  have hagr := (memoIndexAgrees_iff m1).mp hm1x.1
  have hord := hm1x.2
  rw [hm1e] at hagr hord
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
  have hlv : (alloc.vec.Vec.len v).val = m.entries.val.length + 1 := by
    rw [alloc.vec.Vec.len_val]; simp [alloc.vec.Vec.length, hvv]
  have hs := slotsOf_append hagr.2 (le_refl _) [entry]
  have ho := slotsOrd_append hord (le_refl _) [entry]
  refine ⟨hvv, (memoIndexAgrees_iff _).mpr ⟨?_, ?_⟩, ?_⟩
  · simp only [alloc.vec.Vec.set_val_eq, List.length_set, hvv, List.length_append,
      List.length_singleton]
    omega
  · simp only [alloc.vec.Vec.set_val_eq, hvv, List.length_append, List.length_singleton]
    exact slotsOf_insert _ _ _ hs (by simp) hH hkp _ hlv
  · simp only [alloc.vec.Vec.set_val_eq, hvv, List.length_append, List.length_singleton]
    exact slotsOrd_insert _ _ _ hs ho (by simp) hH hkp _ hlv

/-! ## `pop` -/

theorem mod_succ_step {a n : Nat} (hn : 0 < n) :
    (a + 1) % n = if a % n + 1 = n then 0 else a % n + 1 := by
  have hr : a % n < n := Nat.mod_lt _ hn
  rw [Nat.add_mod]
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · rw [Nat.mod_eq_of_lt h1]
    split
    · rename_i h; rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  · have : n = 1 := by omega
    subst this
    simp [Nat.mod_one]

/-- The loop of `pop` walks the run from the hash to the slot that holds `n`. -/
theorem pop_loop_spec (v : alloc.vec.Vec Usize) (n size : Usize) (hs : size.val = v.val.length)
    {H D : Nat} (hD : D < v.val.length) (hn : v.val[(H + D) % v.val.length]? = some n)
    (hb : ∀ t < D, ∀ y : Usize, v.val[(H + t) % v.val.length]? = some y → y ≠ n)
    (k : Usize) (hk : k.val = H % v.val.length) :
    eval.outcome.Memo.pop_loop v n size k 0#usize ⦃ r => r.val = (H + D) % v.val.length ⦄ := by
  have hpos : 0 < v.val.length := by omega
  unfold eval.outcome.Memo.pop_loop
  apply loop.spec_decr_nat
    (measure := fun q : Usize × Usize => D - q.2.val)
    (inv := fun q => q.2.val ≤ D ∧ q.1.val = (H + q.2.val) % v.val.length)
  · rintro ⟨k, st⟩ ⟨hst, hkv⟩
    dsimp only at hst hkv ⊢
    unfold eval.outcome.Memo.pop_loop.body
    have hlt : st < size := by scalar_tac
    simp only [hlt, ↓reduceIte]
    have hkl : k.val < v.val.length := by rw [hkv]; exact Nat.mod_lt _ hpos
    obtain ⟨y, hy⟩ : ∃ y, v.val[k.val]? = some y := ⟨_, List.getElem?_eq_getElem hkl⟩
    rw [vec_index_ok hy, bind_ok]
    by_cases hyn : y = n
    · subst hyn
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, spec_ok]
      rcases Nat.lt_or_ge st.val D with hlt' | hge
      · exact absurd rfl (hb st.val hlt' y (by rw [← hkv]; exact hy))
      · rw [hkv, show st.val = D by omega]
    · have hne : (y != n) = true := by simpa [bne_iff_ne] using hyn
      simp only [hne, ↓reduceIte]
      have hlt' : st.val < D := by
        rcases Nat.lt_or_ge st.val D with h | h
        · exact h
        · have : st.val = D := by omega
          rw [this] at hkv
          rw [← hkv, hy] at hn
          exact absurd (Option.some.inj hn) hyn
      obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
      rw [hi1, bind_ok]
      have hi1' : i1.val = k.val + 1 := by simpa using hi1v
      obtain ⟨k1, hk1, hk1v⟩ : ∃ k1 : Usize, (if i1 = size then ok 0#usize else ok i1) = ok k1 ∧
          k1.val = (H + (st.val + 1)) % v.val.length := by
        rw [show H + (st.val + 1) = (H + st.val) + 1 by omega, mod_succ_step hpos, ← hkv]
        by_cases he : i1 = size
        · refine ⟨0#usize, by simp [he], ?_⟩
          have : k.val + 1 = v.val.length := by rw [← hi1', he, hs]
          simp [this]
        · refine ⟨i1, by simp [he], ?_⟩
          have : k.val + 1 ≠ v.val.length := by
            intro h; apply he; apply Lemma.Link.HeapSpec.usize_ext; rw [hi1', hs, h]
          simp [this, hi1']
      rw [hk1, bind_ok]
      obtain ⟨s1, hs1, hs1v⟩ := usize_add_ok (x := st) (y := 1#usize) (by simp; scalar_tac)
      rw [hs1, bind_ok, spec_ok]
      have hs1' : s1.val = st.val + 1 := by simpa using hs1v
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show s1.val ≤ D
        omega
      · show k1.val = _
        rw [hk1v, hs1']
      · show D - s1.val < D - st.val
        omega
  · exact ⟨by simp, by simp [hk]⟩

/-- **`Memo::pop`**: the last entry, and the memo of the entries before it, in order; the slots
keep their number. -/
theorem pop_spec (m : eval.outcome.Memo) (hx : MemoOrd m) (hne : m.entries.val ≠ []) :
    eval.outcome.Memo.pop m ⦃ r => m.entries.val = r.2.entries.val ++ [r.1] ∧ MemoOrd r.2 ∧
      r.2.slots.val.length = m.slots.val.length ⦄ := by
  obtain ⟨⟨hl, hle, hd, he⟩, ho⟩ := hx
  have hlen : (alloc.vec.Vec.len m.entries).val = m.entries.val.length := alloc.vec.Vec.len_val _
  have hslen : (alloc.vec.Vec.len m.slots).val = m.slots.val.length := alloc.vec.Vec.len_val _
  have hpos : 0 < m.entries.val.length := List.length_pos_iff.mpr hne
  unfold eval.outcome.Memo.pop
  have hn0 : ¬ (alloc.vec.Vec.len m.entries = 0#usize) := by
    intro h; rw [h] at hlen; have : (0#usize : Usize).val = 0 := by simp
    omega
  simp only [hn0, not_false_eq_true, massert_True, bind_ok]
  obtain ⟨i, hi, hiv⟩ := usize_sub_ok (x := alloc.vec.Vec.len m.entries) (y := 1#usize)
    (by simp only [hlen]; simp; omega)
  rw [hi, bind_ok]
  have hiv' : i.val = m.entries.val.length - 1 := by simp only [hlen] at hiv; simpa using hiv
  obtain ⟨entry, hentry⟩ : ∃ e, m.entries.val[i.val]? = some e :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rw [vec_index_ok hentry, bind_ok]
  obtain ⟨H, hH⟩ := hash_place_ok entry.place
  rw [hH, bind_ok]
  obtain ⟨k, hk, hkv⟩ := usize_rem_ok (x := H) (y := alloc.vec.Vec.len m.slots)
    (by rw [hslen]; omega)
  rw [hk, bind_ok]
  obtain ⟨H', hH', D, x, hD, hx, hxv, hb⟩ := he i.val entry hentry
  rw [hH] at hH'
  obtain rfl := Result.ok_injective hH'
  have hxn : x = alloc.vec.Vec.len m.entries := Lemma.Link.HeapSpec.usize_ext (by rw [hxv, hiv', hlen]; omega)
  have hb' : ∀ t < D, ∀ y : Usize, m.slots.val[(H.val + t) % m.slots.val.length]? = some y →
      y ≠ alloc.vec.Vec.len m.entries := by
    intro t ht y hy hyx
    rw [← hxn] at hyx
    subst hyx
    have hp := hd _ _ y hy hx (by rw [hxv]; omega)
    have := mod_add_inj (by omega) hD hp
    omega
  obtain ⟨k1, hk1, hk1v⟩ := spec_imp_exists (pop_loop_spec m.slots (alloc.vec.Vec.len m.entries)
    (alloc.vec.Vec.len m.slots) hslen hD (hxn ▸ hx) hb' k (by rw [hkv, hslen]))
  rw [hk1, bind_ok]
  rw [← hk1v] at hx
  rw [vec_index_ok hx, bind_ok, ← hxn]
  simp only [bne_self_eq_false, Bool.false_eq_true, not_false_eq_true, massert_True, bind_ok]
  rw [vec_index_mut_ok hx, bind_ok]
  show (do
    let v ← alloc.vec.Vec.resize eval.outcome.Entry.Insts.CoreCloneClone m.entries i entry
    ok (entry, ({ entries := v, slots := m.slots.set k1 0#usize } : eval.outcome.Memo))) ⦃ _ ⦄
  obtain ⟨es, hes, hesv⟩ := spec_imp_exists
    (alloc.vec.Vec.resize_spec eval.outcome.Entry.Insts.CoreCloneClone m.entries i entry (by rfl))
  rw [hes, bind_ok, spec_ok]
  have hesv' : es.val = m.entries.val.take i.val := by
    rw [hesv]
    simp [List.resize, Nat.sub_eq_zero_of_le (show i.val ≤ m.entries.val.length by omega)]
  have hsplit : m.entries.val = es.val ++ [entry] := by
    obtain ⟨hlt', heq⟩ := List.getElem?_eq_some_iff.mp hentry
    have h1 : m.entries.val.take (i.val + 1) = m.entries.val := List.take_of_length_le (by omega)
    rw [← List.take_append_getElem hlt', heq] at h1
    rw [hesv']
    exact h1.symm
  have hK : k1.val < m.slots.val.length := by rw [hk1v]; exact Nat.mod_lt _ (by omega)
  have hset := getElem?_set_eq m.slots.val hK 0#usize
  have hesl : es.val.length = m.entries.val.length - 1 := by
    rw [hesv', List.length_take]; omega
  have hesj : ∀ j < es.val.length, es.val[j]? = m.entries.val[j]? := by
    intro j hj; rw [hsplit, List.getElem?_append_left hj]
  -- a slot that holds another value than `n` is not the slot emptied
  have hother : ∀ (p : Nat) (y : Usize), m.slots.val[p]? = some y → y.val ≠ x.val → k1.val ≠ p := by
    intro p y hy hyx hp
    rw [← hp, hx] at hy
    cases hy
    exact hyx rfl
  refine ⟨hsplit, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, by simp⟩
  · simp only [alloc.vec.Vec.set_val_eq, List.length_set]; omega
  · intro p y hy
    simp only [alloc.vec.Vec.set_val_eq] at hy
    rw [hset] at hy
    split at hy
    · cases hy; simp
    · rename_i hp
      have h1 := hle p y hy
      have h2 : y.val ≠ x.val := by
        intro hyx
        exact hp (hd _ _ x hx (by rw [← Lemma.Link.HeapSpec.usize_ext hyx]; exact hy) (by rw [hxv]; omega))
      rw [hesl]
      have : x.val = m.entries.val.length := by rw [hxv, hiv']; omega
      omega
  · intro p p' y h1 h2 hy0
    simp only [alloc.vec.Vec.set_val_eq] at h1 h2
    rw [hset] at h1 h2
    split at h1
    · cases h1; exact absurd rfl hy0
    · split at h2
      · cases h2; exact absurd rfl hy0
      · exact hd p p' y h1 h2 hy0
  · intro j e hj
    simp only [alloc.vec.Vec.set_val_eq, List.length_set]
    have hjl : j < es.val.length := (List.getElem?_eq_some_iff.mp hj).1
    rw [hesj j hjl] at hj
    obtain ⟨H2, hH2, D2, x2, hD2, hx2, hxv2, hb2⟩ := he j e hj
    have hx2n : x2.val ≠ x.val := by rw [hxv2, hxv, hiv']; omega
    refine ⟨H2, hH2, D2, x2, hD2, ?_, hxv2, ?_⟩
    · rw [hset, ite_eq_right (hother _ _ hx2 hx2n)]; exact hx2
    · intro d' hd' y hy
      rw [hset] at hy
      split at hy
      · rename_i hq
        have hord := ho j (by omega) e hj H2 hH2 D2 hD2 x2 hx2 hxv2 d' hd'
        rw [← hq, hx] at hord
        have := hord x rfl
        rw [hxv, hiv'] at this
        omega
      · exact hb2 d' hd' y hy
  · intro j hj e hje H2 hH2 D2 hD2 x2 hx2 hxv2 d' hd' y hy
    simp only [alloc.vec.Vec.set_val_eq, List.length_set] at hD2 hx2 hy
    rw [hesj j (by omega)] at hje
    rw [hesl] at hj
    rw [hset] at hx2
    split at hx2
    · cases hx2; simp at hxv2
    · rw [hset] at hy
      split at hy
      · cases hy; simp
      · exact ho j (by omega) e hje H2 hH2 D2 hD2 x2 hx2 hxv2 d' hd' y hy

end Lemma.Link.MemoSpec
