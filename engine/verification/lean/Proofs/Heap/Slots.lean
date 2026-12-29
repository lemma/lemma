module
import all Init.Data.Nat.Power2.Basic
public import Proofs.Math.Basic
public import Specification.Link.Heap

/-! Generic facts about the slots of an open-addressing index (`empty_slot` finds the first empty
slot from the slot of a hash, `empty_slot_spec`) and about the results of the operations of the
Rust that the probes use. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.HeapSpec

open Lemma.Ir Lemma.Link

theorem vec_index_usize_eq_ok_iff {α : Type} (v : alloc.vec.Vec α) (u : Usize) (t : α) :
    v.index_usize u = ok t ↔ v.val[u.val]? = some t := by
  simp only [alloc.vec.Vec.index_usize]
  cases h : v.val[u.val]? <;> simp

theorem usize_ext {a b : Usize} (h : a.val = b.val) : a = b := UScalar.eq_of_val_eq h

theorem vec_index_ok {α : Type} {v : alloc.vec.Vec α} {u : Usize} {x : α}
    (h : v.val[u.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v u = ok x := by
  rw [alloc.vec.Vec.index_slice_index]
  exact (vec_index_usize_eq_ok_iff _ _ _).mpr h

theorem slice_index_ok {α : Type} {v : Slice α} {u : Usize} {x : α}
    (h : v.val[u.val]? = some x) : Slice.index_usize v u = ok x := by
  have hl := (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨y, hy, e⟩ := spec_imp_exists (Slice.index_usize_spec v u (by simpa using hl))
  rw [hy, e]
  simp [List.getElem?_eq_getElem hl] at h
  rw [h]

theorem vec_index_mut_ok {α : Type} {v : alloc.vec.Vec α} {u : Usize} {x : α}
    (h : v.val[u.val]? = some x) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v u =
      ok (x, alloc.vec.Vec.set v u) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  simp only [alloc.vec.Vec.index_mut_usize]
  rw [(vec_index_usize_eq_ok_iff _ _ _).mpr h]
  simp

theorem usize_add_ok {x y : Usize} (h : x.val + y.val ≤ Usize.max) :
    ∃ z : Usize, x + y = ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, hv⟩ := spec_imp_exists (UScalar.add_spec (x := x) (y := y) (by scalar_tac))
  exact ⟨z, hz, hv⟩

theorem usize_sub_ok {x y : Usize} (h : y.val ≤ x.val) :
    ∃ z : Usize, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hv, -⟩ := spec_imp_exists (UScalar.sub_spec (x := x) (y := y) h)
  exact ⟨z, hz, hv⟩

theorem usize_rem_ok {x y : Usize} (h : y.val ≠ 0) :
    ∃ z : Usize, x % y = ok z ∧ z.val = x.val % y.val := by
  obtain ⟨z, hz, hv⟩ := spec_imp_exists (UScalar.rem_spec x h)
  exact ⟨z, hz, hv⟩

/-- For every positive table size, including a saturated index, the probe
starts at precisely the residue used by the index invariant. -/
theorem hash_slot_ok {x y : Usize} (h : y.val ≠ 0) :
    ∃ z : Usize, eval.heap.hash_slot x y = ok z ∧ z.val = x.val % y.val := by
  obtain ⟨pred,sub,val⟩ := usize_sub_ok (x := y) (y := 1#usize) (by simp; omega)
  have hp : pred.val = y.val - 1 := by simpa using val
  unfold eval.heap.hash_slot
  simp only [sub, lift, bind_ok]
  split
  · rename_i hz
    have low : y.val &&& (y.val - 1) = 0 := by
      rw [← hp, ← UScalar.val_and,hz]
      rfl
    obtain ⟨k,eq⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo h).mp low
    refine ⟨_,rfl,?_⟩
    rw [UScalar.val_and,hp,eq,Nat.and_two_pow_sub_one_eq_mod]
  · exact usize_rem_ok h

/-- A probe of the index moves to the next slot, cyclically. -/
theorem mod_step {a n : Nat} (hn : 0 < n) :
    (if a % n + 1 = n then 0 else a % n + 1) = (a + 1) % n := by
  have h1 := Nat.mod_lt a hn
  rw [Nat.add_mod a 1 n]
  by_cases hn1 : n = 1
  · subst hn1; simp [Nat.mod_one]
  · rw [Nat.mod_eq_of_lt (show 1 < n by omega)]
    split
    · rename_i h; rw [h, Nat.mod_self]
    · rename_i h; exact (Nat.mod_eq_of_lt (by omega)).symm

theorem probe_reach {h k N : Nat} (hk : k < N) : (h + (k + N - h % N) % N) % N = k := by
  have hr : h % N < N := Nat.mod_lt _ (by omega)
  rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod, show h % N + (k + N - h % N) = k + N by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hk]

/-- An index whose slots that are not empty hold distinct numbers of at most `m`, with fewer than
its slots, has an empty slot. -/
theorem exists_zero_slot (l : List Usize) (m : Nat) (hm : m < l.length)
    (hle : ∀ (k : Nat) (x : Usize), l[k]? = some x → x.val ≤ m)
    (hd : ∀ (k k' : Nat) (x : Usize), l[k]? = some x → l[k']? = some x → x.val ≠ 0 → k = k') :
    ∃ j : Nat, l[j]? = some 0#usize := by
  by_contra hne
  push Not at hne
  have hnz : ∀ k (hk : k < l.length), l[k].val ≠ 0 := by
    intro k hk h0
    apply hne k
    rw [List.getElem?_eq_getElem hk]
    congr 1
    exact usize_ext (by simp [h0])
  let f : Nat → Nat := fun k => (l[k]?.getD 0#usize).val
  have hf : ∀ k (hk : k < l.length), f k = l[k].val := by
    intro k hk; simp [f, List.getElem?_eq_getElem hk]
  have hinj : Set.InjOn f (Finset.range l.length) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    rw [hf a ha, hf b hb] at hab
    have e : l[a] = l[b] := usize_ext hab
    exact hd a b l[a] (List.getElem?_eq_getElem ha) (by rw [List.getElem?_eq_getElem hb, e])
      (hnz a ha)
  have hsub : (Finset.range l.length).image f ⊆ Finset.Icc 1 m := by
    intro y hy
    simp only [Finset.mem_image, Finset.mem_range] at hy
    obtain ⟨k, hk, rfl⟩ := hy
    rw [hf k hk]
    simp only [Finset.mem_Icc]
    exact ⟨Nat.pos_of_ne_zero (hnz k hk), hle k _ (List.getElem?_eq_getElem hk)⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range, Nat.card_Icc] at this
  omega

/-- The slot `k` is empty and the first empty slot from the slot of the hash `h`, cyclically. -/
def EmptyFrom (slots : List Usize) (h k : Nat) : Prop :=
  ∃ D < slots.length, k = (h + D) % slots.length ∧ slots[k]? = some 0#usize ∧
    ∀ t < D, ∃ y : Usize, slots[(h + t) % slots.length]? = some y ∧ y.val ≠ 0

/-- `empty_slot` finds the first empty slot from the slot of the hash, when there is one. -/
theorem empty_slot_spec (slots : Slice Usize) (h : Usize)
    (hz : ∃ j : Nat, slots.val[j]? = some 0#usize) :
    eval.heap.empty_slot slots h ⦃ k => EmptyFrom slots.val h.val k.val ⦄ := by
  have hn : 0 < slots.val.length := by
    obtain ⟨j, hj⟩ := hz; have := (List.getElem?_eq_some_iff.mp hj).1; omega
  have hlen : (Slice.len slots).val = slots.val.length := Slice.len_val slots
  unfold eval.heap.empty_slot
  obtain ⟨k, hk, hkv⟩ := hash_slot_ok (x := h) (y := Slice.len slots) (by omega)
  dsimp only
  rw [hk, bind_ok]
  have hloop : eval.heap.empty_slot_loop slots (Slice.len slots) k 0#usize ⦃ k1 =>
      EmptyFrom slots.val h.val k1.val ⦄ := by
    unfold eval.heap.empty_slot_loop
    apply loop.spec_decr_nat (measure := fun q : Usize × Usize => slots.val.length - q.2.val)
      (inv := fun q => q.2.val ≤ slots.val.length ∧
        q.1.val = (h.val + q.2.val) % slots.val.length ∧
        ∀ t < q.2.val, ∃ y : Usize, slots.val[(h.val + t) % slots.val.length]? = some y ∧
          y.val ≠ 0)
    · rintro ⟨k, steps⟩ ⟨hs, hk, hp⟩
      unfold eval.heap.empty_slot_loop.body
      by_cases hlt : steps < Slice.len slots
      · simp only [hlt, ↓reduceIte]
        have hlt' : steps.val < slots.val.length := by scalar_tac
        have hkl : k.val < slots.val.length := by rw [hk]; exact Nat.mod_lt _ hn
        obtain ⟨x, hxk⟩ : ∃ x, slots.val[k.val]? = some x :=
          ⟨_, List.getElem?_eq_getElem hkl⟩
        rw [slice_index_ok hxk, bind_ok]
        by_cases hx0 : x = 0#usize
        · subst hx0
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, spec_ok]
          exact ⟨steps.val, hlt', hk, hxk, hp⟩
        · simp only [bne_iff_ne, ne_eq, hx0, not_false_eq_true, ↓reduceIte]
          obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
          have hi1v' : i1.val = k.val + 1 := by simpa using hi1v
          obtain ⟨s1, hs1, hs1v⟩ := usize_add_ok (x := steps) (y := 1#usize)
            (by simp; scalar_tac)
          have hs1v' : s1.val = steps.val + 1 := by simpa using hs1v
          have ek : (if i1 = Slice.len slots then (0#usize : Usize) else i1).val =
              (h.val + (steps.val + 1)) % slots.val.length := by
            rw [← Nat.add_assoc, ← mod_step hn, ← hk]
            by_cases e : i1 = Slice.len slots
            · have : k.val + 1 = slots.val.length := by
                have := congrArg UScalar.val e; rw [hlen] at this; omega
              simp [e, this]
            · have : k.val + 1 ≠ slots.val.length := by
                intro h'; apply e; apply usize_ext; rw [hlen]; omega
              simp [e, this, hi1v']
          have hp' : ∀ t < steps.val + 1, ∃ y : Usize,
              slots.val[(h.val + t) % slots.val.length]? = some y ∧ y.val ≠ 0 := by
            intro t ht
            rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
            · exact hp t ht
            · exact ⟨x, by rw [← hk]; exact hxk, fun h0 => hx0 (usize_ext (by simp [h0]))⟩
          simp only [hi1, hs1, bind_ok]
          split
          · rename_i e
            simp only [bind_ok, spec_ok]
            refine ⟨⟨by omega, ?_, by rw [hs1v']; exact hp'⟩, by omega⟩
            have := ek; rw [ite_eq_left e] at this; rw [this, hs1v']
          · rename_i e
            simp only [bind_ok, spec_ok]
            refine ⟨⟨by omega, ?_, by rw [hs1v']; exact hp'⟩, by omega⟩
            have := ek; rw [ite_eq_right e] at this; rw [this, hs1v']
      · simp only [hlt, ↓reduceIte, spec_ok]
        exfalso
        have hge : steps.val = slots.val.length := by scalar_tac
        obtain ⟨j, hj⟩ := hz
        have hjl := (List.getElem?_eq_some_iff.mp hj).1
        obtain ⟨y, hy, hy0⟩ := hp ((j + slots.val.length - h.val % slots.val.length) %
          slots.val.length) (by rw [hge]; exact Nat.mod_lt _ hn)
        rw [probe_reach hjl, hj] at hy
        cases hy
        simp at hy0
    · exact ⟨by simp, by rw [hkv]; simp, fun t ht => absurd ht (by simp)⟩
  apply spec_bind hloop
  rintro k1 ⟨D, hD, hk1, hz1, hb⟩
  rw [slice_index_ok hz1, bind_ok]
  simp only [bne_self_eq_false, Bool.false_eq_true, not_false_eq_true, massert_True, bind_ok,
    spec_ok]
  exact ⟨D, hD, hk1, hz1, hb⟩

theorem getElem?_set_eq {α : Type} (l : List α) {k : Nat} (hk : k < l.length) (a : α) (j : Nat) :
    (l.set k a)[j]? = if k = j then some a else l[j]? := by
  split
  · rename_i h; subst h; exact List.getElem?_set_self hk
  · rename_i h; exact List.getElem?_set_ne h

end Lemma.Link.HeapSpec
