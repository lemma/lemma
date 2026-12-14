module
public import Proofs.Memo.Index
public import Proofs.Bytes.Grow

/-! The slots of the index of a memo (`eval/outcome.rs`): `Memo::new` has 16, `Memo::grow` makes
`grownSlots` of them (`grow_slots_spec`), and `Memo::push` adds as `SlotsAdd` says
(`push_slots_spec`, `push_spec` with the slots). A memo that only pushes keeps `Doubled`
(`MemoDoubled`, `MemoDoubled.push`). `Memo::pop` (the query only) empties a slot and keeps them all:
a memo that pops is not `Doubled` in general. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Bytes

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.MemoSpec

/-- `Memo::new` has 16 slots. -/
theorem memo_new_slots_spec :
    eval.outcome.Memo.new ⦃ m => m.entries.val = [] ∧ MemoIndexAgrees m ∧
      m.slots.val.length = 16 ⦄ := by
  unfold eval.outcome.Memo.new eval.outcome.Memo.with_capacity alloc.vec.Vec.with_capacity
  obtain ⟨sl, hsl, hslv, -⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize 16#usize (by rfl))
  rw [hsl, bind_ok, spec_ok]
  refine ⟨rfl, (memoIndexAgrees_iff _).mpr ⟨?_, ?_⟩, by simp [hslv]⟩
  · simp [hslv]
  · simp only [hslv]
    exact slotsOf_replicate _ _

/-- `Memo::grow` keeps the entries and gives an index of `grownSlots` slots that agrees with them
(`grow_spec` with the number of slots). -/
theorem grow_slots_spec (m : eval.outcome.Memo) (hx : MemoIndexAgrees m)
    (hroom : m.entries.val.length + 2 ≤ Usize.max) :
    eval.outcome.Memo.grow m ⦃ m1 => m1.entries = m.entries ∧
      m.entries.val.length + 1 < m1.slots.val.length ∧ MemoIndexAgrees m1 ∧
      m1.slots.val.length = grownSlots m.slots.val.length ⦄ := by
  have hn := hx.1
  unfold eval.outcome.Memo.grow
  obtain ⟨half, hhalf, hhv⟩ := UScalar.div_spec core.num.Usize.MAX (y := 2#usize) (by simp)
  rw [hhalf, bind_ok]
  obtain ⟨size, hsize, hsv⟩ : ∃ size : Usize,
      (if alloc.vec.Vec.len m.slots ≤ half then alloc.vec.Vec.len m.slots * 2#usize
        else ok core.num.Usize.MAX) = ok size ∧ size.val = grownSlots m.slots.val.length := by
    have hlen : (alloc.vec.Vec.len m.slots).val = m.slots.val.length := alloc.vec.Vec.len_val _
    have hhv' : half.val = Usize.max / 2 := by rw [hhv]; simp [core.num.Usize.MAX]
    split
    · rename_i hle
      have hle' : m.slots.val.length ≤ Usize.max / 2 := by
        have : (alloc.vec.Vec.len m.slots).val ≤ half.val := hle
        omega
      obtain ⟨z, hz, hv⟩ := spec_imp_exists (UScalar.mul_spec (x := alloc.vec.Vec.len m.slots)
        (y := 2#usize) (by scalar_tac))
      refine ⟨z, hz, ?_⟩
      rw [grownSlots_of_le hle']
      simp at hv
      omega
    · rename_i hle
      have hle' : ¬ m.slots.val.length ≤ Usize.max / 2 := by
        intro h
        apply hle
        show (alloc.vec.Vec.len m.slots).val ≤ half.val
        omega
      refine ⟨_, rfl, ?_⟩
      unfold grownSlots
      simp [hle', core.num.Usize.MAX]
  rw [hsize, bind_ok]
  have hgr : m.entries.val.length + 1 < size.val := by
    rw [hsv]
    unfold grownSlots
    split <;> omega
  obtain ⟨sl, hsl, hslv, -⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize size (by rfl))
  rw [hsl, bind_ok]
  have hs0 : SlotsOf m.entries.val sl.val (0#usize : Usize).val := by
    rw [hslv]; exact slotsOf_replicate _ _
  obtain ⟨s, hs, hsl', hsf⟩ := spec_imp_exists (grow_loop_spec m.entries sl 0#usize (by simp)
    (by rw [hslv]; simp; omega) hs0)
  rw [hs, bind_ok, spec_ok]
  have hsl2 : s.val.length = size.val := by rw [hsl', hslv]; simp
  exact ⟨rfl, by rw [hsl2]; exact hgr, (memoIndexAgrees_iff _).mpr ⟨by dsimp only; omega, hsf⟩,
    by rw [hsl2, hsv]⟩

/-- `Memo::push` adds the entry of a place that no entry has, after the entries, keeps the index
agreeing with them, and adds to the slots as `SlotsAdd` says (`push_spec` with the slots). -/
theorem push_slots_spec (m : eval.outcome.Memo) (entry : eval.outcome.Entry)
    (hx : MemoIndexAgrees m)
    (hnew : ∀ (i : Nat) (e : eval.outcome.Entry), m.entries.val[i]? = some e →
      e.place ≠ entry.place)
    (hroom : m.entries.val.length + 2 ≤ Usize.max) :
    eval.outcome.Memo.push m entry ⦃ m' => m'.entries.val = m.entries.val ++ [entry] ∧
      MemoIndexAgrees m' ∧
      SlotsAdd m.entries.val.length m.slots.val.length m'.slots.val.length ⦄ := by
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
  simp only [hlen] at hi1v
  simp only [hslen] at hi3v
  simp at hi1v hi3v
  obtain ⟨m1, hm1, hm1e, hm1l, hm1x, hm1s⟩ : ∃ m1, (if i1 > i3 then eval.outcome.Memo.grow m
      else ok m) = ok m1 ∧ m1.entries = m.entries ∧
      m.entries.val.length + 1 < m1.slots.val.length ∧ MemoIndexAgrees m1 ∧
      SlotsAdd m.entries.val.length m.slots.val.length m1.slots.val.length := by
    split
    · rename_i hgt
      have hgt' : i3.val < i1.val := hgt
      obtain ⟨m1, h1, h2, h3, h4, h5⟩ := spec_imp_exists (grow_slots_spec m hx hroom)
      exact ⟨m1, h1, h2, h3, h4, Or.inr ⟨by omega, h5⟩⟩
    · rename_i hle
      have : i1.val ≤ i3.val := by scalar_tac
      have := hx.1
      exact ⟨m, rfl, rfl, by omega, hx, Or.inl ⟨by omega, rfl⟩⟩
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
  refine ⟨hvv, (memoIndexAgrees_iff _).mpr ⟨?_, ?_⟩, ?_⟩
  · simp only [alloc.vec.Vec.set_val_eq, List.length_set, hvv, List.length_append,
      List.length_singleton]
    omega
  · simp only [alloc.vec.Vec.set_val_eq, hvv, List.length_append, List.length_singleton]
    have hlv : (alloc.vec.Vec.len v).val = m.entries.val.length + 1 := by
      rw [alloc.vec.Vec.len_val]; simp [alloc.vec.Vec.length, hvv]
    have hs := slotsOf_append hagr.2 (le_refl _) [entry]
    exact slotsOf_insert _ _ _ hs (by simp) hH hkp _ hlv
  · simp only [alloc.vec.Vec.set_val_eq, List.length_set]
    exact hm1s

/-- The index of a memo that only pushes: `Doubled` of its entries and slots. -/
def MemoDoubled (m : eval.outcome.Memo) : Prop := Doubled m.entries.val.length m.slots.val.length

/-- A push keeps `MemoDoubled` while twice the entries are at most half of what a `usize` counts. -/
theorem MemoDoubled.push {m m' : eval.outcome.Memo} {entry : eval.outcome.Entry}
    (hd : MemoDoubled m) (hx : MemoIndexAgrees m)
    (he : m'.entries.val = m.entries.val ++ [entry])
    (hs : SlotsAdd m.entries.val.length m.slots.val.length m'.slots.val.length)
    (hn : 2 * m.entries.val.length + 1 ≤ Usize.max / 2) : MemoDoubled m' := by
  unfold MemoDoubled
  rw [he, List.length_append, List.length_singleton]
  exact Doubled.add hd (by have := hx.1; omega) hs hn

/-- The slots of a memo of at most `2^56` entries whose index is `Doubled` fit in bytes. -/
theorem MemoDoubled.bytes {m : eval.outcome.Memo} (hd : MemoDoubled m)
    (hn : m.entries.val.length ≤ 2 ^ 56) : VecFits m.slots.val.length slotBytes :=
  vecFits_slots hd.2 hn

end Lemma.Bytes
