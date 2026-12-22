module
public import Proofs.Heap.Slots

/-! `order_by_keys` gives the positions of a list of keys ordered by their
keys (`order_by_keys_spec`): a merge sort from runs of one, without recursion. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine.OrderKeys

open Lemma.Link.HeapSpec

/-! ## Segments, keys and blocks -/

/-- The key of a position. -/
def keyOf (keys : List Usize) (x : Usize) : Nat := (keys[x.val]?.getD 0#usize).val

/-- A position comes before another by their keys. -/
def KeyLe (keys : List Usize) (x y : Usize) : Prop := keyOf keys x ≤ keyOf keys y

/-- The elements of a list from the position `i` to the position `j`. -/
def seg {α : Type} (l : List α) (i j : Nat) : List α := (l.drop i).take (j - i)

/-- Every block of `w` elements of the list, from the start, is ordered by the keys. -/
def Blocks (keys : List Usize) (w : Nat) (l : List Usize) : Prop :=
  ∀ j : Nat, ((l.drop (j * w)).take w).Pairwise (KeyLe keys)

theorem seg_cons {α : Type} (l : List α) {a j : Nat} (ha : a < j) (hj : j ≤ l.length) :
    seg l a j = l[a]'(by omega) :: seg l (a + 1) j := by
  unfold seg
  rw [List.drop_eq_getElem_cons (by omega), show j - a = (j - (a + 1)) + 1 by omega,
    List.take_succ_cons]

theorem seg_self {α : Type} (l : List α) (a : Nat) : seg l a a = [] := by simp [seg]

theorem seg_append {α : Type} (l : List α) {i j k : Nat} (hij : i ≤ j) (hjk : j ≤ k) :
    seg l i j ++ seg l j k = seg l i k := by
  unfold seg
  rw [show k - i = (j - i) + (k - j) by omega, List.take_add, List.drop_drop,
    show i + (j - i) = j by omega]

theorem seg_single {α : Type} (l : List α) {a : Nat} (ha : a < l.length) :
    seg l a (a + 1) = [l[a]] := by
  rw [seg_cons l (by omega) ha, seg_self]

theorem seg_zero {α : Type} (l : List α) : seg l 0 l.length = l := by simp [seg]

theorem seg_length {α : Type} (l : List α) {i j : Nat} (hj : j ≤ l.length) :
    (seg l i j).length = j - i := by
  simp [seg]; omega

/-- A later segment to the same end is a part of a segment. -/
theorem seg_drop {α : Type} (l : List α) {i a j : Nat} (hia : i ≤ a) :
    seg l a j = (seg l i j).drop (a - i) := by
  unfold seg
  rw [List.drop_take, List.drop_drop, show i + (a - i) = a by omega,
    show j - i - (a - i) = j - a by omega]

theorem keyLe_trans {keys : List Usize} {x y z : Usize} (h1 : KeyLe keys x y)
    (h2 : KeyLe keys y z) : KeyLe keys x z := by
  unfold KeyLe at *; omega

/-- An element before the head of an ordered list is before all its elements. -/
theorem le_all_of_head {keys : List Usize} {x y : Usize} {l : List Usize}
    (hs : (x :: l).Pairwise (KeyLe keys)) (hy : KeyLe keys y x) :
    ∀ z ∈ x :: l, KeyLe keys y z := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact hy
  · exact keyLe_trans hy (List.rel_of_pairwise_cons hs hz)

/-- An ordered list has every block ordered. -/
theorem blocks_of_sorted {keys : List Usize} {l : List Usize} (h : l.Pairwise (KeyLe keys))
    (w : Nat) : Blocks keys w l := by
  intro j
  exact h.sublist ((List.take_sublist w (l.drop (j * w))).trans (List.drop_sublist _ _))

/-- A list within one block is ordered. -/
theorem sorted_of_blocks {keys : List Usize} {l : List Usize} {w : Nat} (h : Blocks keys w l)
    (hl : l.length ≤ w) : l.Pairwise (KeyLe keys) := by
  have := h 0
  simpa [List.take_of_length_le hl] using this

/-- Blocks of `k` that are ordered, and a list of at most `k` that is ordered after them. -/
theorem blocks_append {keys : List Usize} {k : Nat} (hk : 0 < k) {l m : List Usize}
    (hl : l.length % k = 0) (hB : Blocks keys k l) (hm : m.length ≤ k)
    (hs : m.Pairwise (KeyLe keys)) : Blocks keys k (l ++ m) := by
  intro j
  obtain ⟨q, hq⟩ : ∃ q, l.length = q * k := ⟨l.length / k, (Nat.div_mul_cancel
    (Nat.dvd_of_mod_eq_zero hl)).symm⟩
  rcases Nat.lt_trichotomy j q with hlt | rfl | hgt
  · have h1 : (j + 1) * k ≤ l.length := by rw [hq]; exact Nat.mul_le_mul_right _ hlt
    have h2 : j * k ≤ l.length := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ j)) h1
    rw [List.drop_append_of_le_length h2, List.take_append_of_le_length
      (by simp; rw [Nat.succ_mul] at h1; omega)]
    exact hB j
  · rw [← hq, List.drop_left, List.take_of_length_le hm]
    exact hs
  · have h1 : (q + 1) * k ≤ j * k := Nat.mul_le_mul_right _ hgt
    rw [Nat.succ_mul] at h1
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega : l.length ≤ j * k),
      List.drop_eq_nil_of_le (by rw [hq]; omega)]
    simp

/-! ## Merging two ordered runs -/

/-- The merge so far: the elements taken from the runs `[start, a)` and `[mid, b)`, ordered, each
before every element not yet taken. -/
def Merged (keys o : List Usize) (start a mid b e : Nat) (m : List Usize) : Prop :=
  m.Perm (seg o start a ++ seg o mid b) ∧ m.Pairwise (KeyLe keys) ∧
    ∀ x ∈ m, ∀ y ∈ seg o a mid ++ seg o b e, KeyLe keys x y

theorem merged_takeA {keys o : List Usize} {start a mid b e : Nat} {m : List Usize}
    (hsa : start ≤ a) (ha : a < mid) (hme : mid ≤ e) (he : e ≤ o.length)
    (hr1 : (seg o start mid).Pairwise (KeyLe keys)) (h : Merged keys o start a mid b e m)
    (hpick : ∀ z ∈ seg o b e, KeyLe keys (o[a]'(by omega)) z) :
    Merged keys o start (a + 1) mid b e (m ++ [o[a]'(by omega)]) := by
  obtain ⟨hp, hs, hle⟩ := h
  have hcons := seg_cons o ha (by omega)
  have hrun : (seg o a mid).Pairwise (KeyLe keys) := by
    rw [seg_drop o hsa]; exact hr1.sublist (List.drop_sublist _ _)
  rw [hcons] at hrun
  refine ⟨?_, ?_, ?_⟩
  · rw [← seg_append o hsa (Nat.le_succ a), seg_single o (by omega), List.append_assoc]
    refine (hp.append_right _).trans ?_
    rw [List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  · refine List.pairwise_append.mpr ⟨hs, List.pairwise_singleton _ _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst hy
    exact hle x hx _ (List.mem_append_left _ (by rw [hcons]; exact List.mem_cons_self))
  · intro x hx y hy
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hy with hy | hy
      · exact hle x hx y (List.mem_append_left _ (by rw [hcons]; exact List.mem_cons_of_mem _ hy))
      · exact hle x hx y (List.mem_append_right _ hy)
    · rw [List.mem_singleton] at hx
      subst hx
      rcases List.mem_append.mp hy with hy | hy
      · exact List.rel_of_pairwise_cons hrun hy
      · exact hpick y hy

theorem merged_takeB {keys o : List Usize} {start a mid b e : Nat} {m : List Usize}
    (hmb : mid ≤ b) (hb : b < e) (he : e ≤ o.length)
    (hr2 : (seg o mid e).Pairwise (KeyLe keys)) (h : Merged keys o start a mid b e m)
    (hpick : ∀ z ∈ seg o a mid, KeyLe keys (o[b]'(by omega)) z) :
    Merged keys o start a mid (b + 1) e (m ++ [o[b]'(by omega)]) := by
  obtain ⟨hp, hs, hle⟩ := h
  have hcons := seg_cons o hb he
  have hrun : (seg o b e).Pairwise (KeyLe keys) := by
    rw [seg_drop o hmb]; exact hr2.sublist (List.drop_sublist _ _)
  rw [hcons] at hrun
  refine ⟨?_, ?_, ?_⟩
  · rw [← seg_append o hmb (Nat.le_succ b), seg_single o (by omega), ← List.append_assoc]
    exact hp.append_right _
  · refine List.pairwise_append.mpr ⟨hs, List.pairwise_singleton _ _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst hy
    exact hle x hx _ (List.mem_append_right _ (by rw [hcons]; exact List.mem_cons_self))
  · intro x hx y hy
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hy with hy | hy
      · exact hle x hx y (List.mem_append_left _ hy)
      · exact hle x hx y (List.mem_append_right _ (by rw [hcons]; exact List.mem_cons_of_mem _ hy))
    · rw [List.mem_singleton] at hx
      subst hx
      rcases List.mem_append.mp hy with hy | hy
      · exact hpick y hy
      · exact List.rel_of_pairwise_cons hrun hy

theorem key_index {keys : Slice Usize} {x : Usize} (hx : x.val < keys.val.length) :
    ∃ k : Usize, Slice.index_usize keys x = ok k ∧ keyOf keys.val x = k.val := by
  refine ⟨keys.val[x.val], slice_index_ok (List.getElem?_eq_getElem hx), ?_⟩
  simp [keyOf, List.getElem?_eq_getElem hx]

theorem merge_loop_spec (keys : Slice Usize) (order : alloc.vec.Vec Usize) (mid e : Usize)
    (start : Nat) (hsm : start ≤ mid.val) (hme : mid.val ≤ e.val) (he : e.val ≤ order.val.length)
    (hkeys : ∀ x ∈ order.val, x.val < keys.val.length)
    (hr1 : (seg order.val start mid.val).Pairwise (KeyLe keys.val))
    (hr2 : (seg order.val mid.val e.val).Pairwise (KeyLe keys.val))
    (M0 : List Usize) (hroom : M0.length + (e.val - start) ≤ Usize.max)
    (merged : alloc.vec.Vec Usize) (a b : Usize) (hsa : start ≤ a.val) (ham : a.val ≤ mid.val)
    (hmb : mid.val ≤ b.val) (hbe : b.val ≤ e.val)
    (hm : ∃ m, merged.val = M0 ++ m ∧ Merged keys.val order.val start a.val mid.val b.val e.val m) :
    eval.machine.order_by_keys_loop1_loop0_loop0 keys order merged mid e a b ⦃ r =>
      ∃ m, r.val = M0 ++ m ∧ m.Perm (seg order.val start e.val) ∧
        m.Pairwise (KeyLe keys.val) ⦄ := by
  unfold eval.machine.order_by_keys_loop1_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Usize × Usize × Usize =>
      (mid.val - q.2.1.val) + (e.val - q.2.2.val))
    (inv := fun q => start ≤ q.2.1.val ∧ q.2.1.val ≤ mid.val ∧ mid.val ≤ q.2.2.val ∧
      q.2.2.val ≤ e.val ∧ ∃ m, q.1.val = M0 ++ m ∧
        Merged keys.val order.val start q.2.1.val mid.val q.2.2.val e.val m)
  · rintro ⟨mg, a, b⟩ ⟨hsa, ham, hmb, hbe, m, hmg, hM⟩
    dsimp only at hsa ham hmb hbe hmg hM ⊢
    have hmlen : m.length = (a.val - start) + (b.val - mid.val) := by
      rw [hM.1.length_eq, List.length_append, seg_length _ (by omega), seg_length _ (by omega)]
    have hroomA : a.val < mid.val ∨ b.val < e.val → mg.val.length < Usize.max := by
      intro h; rw [hmg]; simp; omega
    -- taking the element `a` of the first run
    have postA : ∀ (ha : a.val < mid.val),
        (∀ z ∈ seg order.val b.val e.val, KeyLe keys.val (order.val[a.val]'(by omega)) z) →
        ∀ (v : alloc.vec.Vec Usize) (a1 : Usize),
        v.val = mg.val ++ [order.val[a.val]'(by omega)] → a1.val = a.val + 1 →
        (start ≤ a1.val ∧ a1.val ≤ mid.val ∧ mid.val ≤ b.val ∧ b.val ≤ e.val ∧
          ∃ m, v.val = M0 ++ m ∧ Merged keys.val order.val start a1.val mid.val b.val e.val m) ∧
        (mid.val - a1.val) + (e.val - b.val) < (mid.val - a.val) + (e.val - b.val) := by
      intro ha hpick v a1 hv ha1
      refine ⟨⟨by omega, by omega, hmb, hbe, m ++ [order.val[a.val]'(by omega)], ?_, ?_⟩,
        by omega⟩
      · rw [hv, hmg, List.append_assoc]
      · rw [ha1]
        exact merged_takeA hsa ha hme he hr1 hM hpick
    -- taking the element `b` of the second run
    have postB : ∀ (hb : b.val < e.val),
        (∀ z ∈ seg order.val a.val mid.val, KeyLe keys.val (order.val[b.val]'(by omega)) z) →
        ∀ (v : alloc.vec.Vec Usize) (b1 : Usize),
        v.val = mg.val ++ [order.val[b.val]'(by omega)] → b1.val = b.val + 1 →
        (start ≤ a.val ∧ a.val ≤ mid.val ∧ mid.val ≤ b1.val ∧ b1.val ≤ e.val ∧
          ∃ m, v.val = M0 ++ m ∧ Merged keys.val order.val start a.val mid.val b1.val e.val m) ∧
        (mid.val - a.val) + (e.val - b1.val) < (mid.val - a.val) + (e.val - b.val) := by
      intro hb hpick v b1 hv hb1
      refine ⟨⟨hsa, ham, by omega, by omega, m ++ [order.val[b.val]'(by omega)], ?_, ?_⟩,
        by omega⟩
      · rw [hv, hmg, List.append_assoc]
      · rw [hb1]
        exact merged_takeB hmb hb he hr2 hM hpick
    have hrunA : ∀ ha : a.val < mid.val,
        (order.val[a.val]'(by omega) :: seg order.val (a.val + 1) mid.val).Pairwise
          (KeyLe keys.val) := by
      intro ha
      rw [← seg_cons order.val ha (by omega), seg_drop order.val hsa]
      exact hr1.sublist (List.drop_sublist _ _)
    have hrunB : ∀ hb : b.val < e.val,
        (order.val[b.val]'(by omega) :: seg order.val (b.val + 1) e.val).Pairwise
          (KeyLe keys.val) := by
      intro hb
      rw [← seg_cons order.val hb he, seg_drop order.val hmb]
      exact hr2.sublist (List.drop_sublist _ _)
    unfold eval.machine.order_by_keys_loop1_loop0_loop0.body
    by_cases ha : a < mid
    · have ha' : a.val < mid.val := ha
      have hal : a.val < order.val.length := by omega
      simp only [ha, ↓reduceIte]
      by_cases hb : b = e
      · simp only [hb, ↓reduceIte]
        rw [vec_index_ok (List.getElem?_eq_getElem hal), bind_ok]
        obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec mg _ (hroomA (Or.inl ha')))
        rw [hv, bind_ok]
        obtain ⟨a1, ha1, ha1v⟩ := usize_add_ok (x := a) (y := 1#usize) (by simp; scalar_tac)
        rw [ha1, bind_ok, spec_ok]
        dsimp only
        have := postA ha' (by rw [hb, seg_self]; simp) v a1 hvv (by simpa using ha1v)
        rw [hb] at this
        exact this
      · have hb' : b.val < e.val := by
          have : b.val ≠ e.val := fun h => hb (usize_ext h)
          omega
        have hbl : b.val < order.val.length := by omega
        simp only [hb, ↓reduceIte]
        obtain ⟨k1, hk1, hk1v⟩ := key_index (hkeys _ (List.getElem_mem hal))
        obtain ⟨k3, hk3, hk3v⟩ := key_index (hkeys _ (List.getElem_mem hbl))
        rw [vec_index_ok (List.getElem?_eq_getElem hal), bind_ok, hk1, bind_ok,
          vec_index_ok (List.getElem?_eq_getElem hbl), bind_ok, hk3, bind_ok]
        by_cases hlt : k1 < k3
        · have hlt' : k1.val < k3.val := hlt
          simp only [hlt, ↓reduceIte]
          obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec mg _ (hroomA (Or.inl ha')))
          rw [hv, bind_ok]
          obtain ⟨a1, ha1, ha1v⟩ := usize_add_ok (x := a) (y := 1#usize) (by simp; scalar_tac)
          rw [ha1, bind_ok, spec_ok]
          dsimp only
          refine postA ha' ?_ v a1 hvv (by simpa using ha1v)
          rw [seg_cons order.val hb' he]
          refine le_all_of_head (hrunB hb') ?_
          unfold KeyLe; omega
        · have hle' : k3.val ≤ k1.val := by
            have : ¬ k1.val < k3.val := hlt
            omega
          simp only [hlt, ↓reduceIte]
          obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec mg _ (hroomA (Or.inl ha')))
          rw [hv, bind_ok]
          obtain ⟨b1, hb1, hb1v⟩ := usize_add_ok (x := b) (y := 1#usize) (by simp; scalar_tac)
          rw [hb1, bind_ok, spec_ok]
          dsimp only
          refine postB hb' ?_ v b1 hvv (by simpa using hb1v)
          rw [seg_cons order.val ha' (by omega)]
          refine le_all_of_head (hrunA ha') ?_
          unfold KeyLe; omega
    · have ha' : a.val = mid.val := by
        have : ¬ a.val < mid.val := ha
        omega
      simp only [ha, ↓reduceIte]
      by_cases hb : b < e
      · have hb' : b.val < e.val := hb
        have hbl : b.val < order.val.length := by omega
        have hbe' : b ≠ e := fun h => by rw [h] at hb'; omega
        simp only [hb, hbe', ↓reduceIte]
        rw [vec_index_ok (List.getElem?_eq_getElem hbl), bind_ok]
        obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec mg _ (hroomA (Or.inr hb')))
        rw [hv, bind_ok]
        obtain ⟨b1, hb1, hb1v⟩ := usize_add_ok (x := b) (y := 1#usize) (by simp; scalar_tac)
        rw [hb1, bind_ok, spec_ok]
        dsimp only
        exact postB hb' (by rw [ha', seg_self]; simp) v b1 hvv (by simpa using hb1v)
      · have hb' : b.val = e.val := by
          have : ¬ b.val < e.val := hb
          omega
        simp only [hb, ↓reduceIte, spec_ok]
        refine ⟨m, hmg, ?_, hM.2.1⟩
        have := hM.1
        rw [ha', hb', seg_append order.val hsm hme] at this
        exact this
  · exact ⟨hsa, ham, hmb, hbe, hm⟩

/-! ## A pass: merging the runs of a width two by two -/

/-- The segment of an ordered block, from a start that is a multiple of the width. -/
theorem seg_block {o : List Usize} {w q s j : Nat} (hs : s = q * w)
    (hj : j - s = min w (o.length - s)) : seg o s j = (o.drop (q * w)).take w := by
  unfold seg
  rw [← hs, List.take_eq_take_iff]
  simp only [List.length_drop]
  omega

theorem pass_loop_spec (keys : Slice Usize) (n : Usize) (order : alloc.vec.Vec Usize) (w : Usize)
    (hn : n.val = order.val.length) (hw : 0 < w.val)
    (hkeys : ∀ x ∈ order.val, x.val < keys.val.length) (hB : Blocks keys.val w.val order.val)
    (merged : alloc.vec.Vec Usize) (start : Usize) (hs : start.val ≤ n.val)
    (hal : start.val = n.val ∨ start.val % (2 * w.val) = 0)
    (hp : merged.val.Perm (seg order.val 0 start.val))
    (hbl : Blocks keys.val (2 * w.val) merged.val) (hlen : merged.val.length = start.val) :
    eval.machine.order_by_keys_loop1_loop0 keys order merged n w start ⦃ r =>
      r.val.Perm order.val ∧ Blocks keys.val (2 * w.val) r.val ⦄ := by
  have hnmax : n.val ≤ Usize.max := by scalar_tac
  unfold eval.machine.order_by_keys_loop1_loop0
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Usize × Usize => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ (q.2.val = n.val ∨ q.2.val % (2 * w.val) = 0) ∧
      q.1.val.Perm (seg order.val 0 q.2.val) ∧ Blocks keys.val (2 * w.val) q.1.val ∧
      q.1.val.length = q.2.val)
  · rintro ⟨mg, st⟩ ⟨hs, hal, hp, hbl, hlen⟩
    dsimp only at hs hal hp hbl hlen ⊢
    unfold eval.machine.order_by_keys_loop1_loop0.body
    by_cases hlt : st < n
    · have hlt' : st.val < n.val := hlt
      simp only [hlt, ↓reduceIte]
      have hmod : st.val % (2 * w.val) = 0 := by
        rcases hal with h | h
        · omega
        · exact h
      obtain ⟨q, hq⟩ : ∃ q, st.val = (2 * q) * w.val :=
        ⟨st.val / (2 * w.val), by
          have := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
          rw [Nat.mul_comm 2 (st.val / (2 * w.val)), Nat.mul_assoc]; exact this.symm⟩
      obtain ⟨i, hi, hiv⟩ := usize_sub_ok (x := n) (y := st) (by omega)
      rw [hi, bind_ok]
      obtain ⟨mid, hmid, hmidv⟩ : ∃ mid : Usize, (if i > w then st + w else ok n) = ok mid ∧
          ((w.val < n.val - st.val ∧ mid.val = st.val + w.val) ∨
            (n.val - st.val ≤ w.val ∧ mid.val = n.val)) := by
        by_cases h : i > w
        · have h' : w.val < i.val := h
          obtain ⟨z, hz, hzv⟩ := usize_add_ok (x := st) (y := w) (by omega)
          exact ⟨z, by simp only [h, ↓reduceIte]; exact hz, Or.inl ⟨by omega, hzv⟩⟩
        · have h' : ¬ w.val < i.val := h
          exact ⟨n, by simp only [h, ↓reduceIte], Or.inr ⟨by omega, rfl⟩⟩
      rw [hmid, bind_ok]
      have hmn : mid.val ≤ n.val := by omega
      obtain ⟨i1, hi1, hi1v⟩ := usize_sub_ok (x := n) (y := mid) hmn
      rw [hi1, bind_ok]
      obtain ⟨e, he, hev⟩ : ∃ e : Usize, (if i1 > w then mid + w else ok n) = ok e ∧
          ((w.val < n.val - mid.val ∧ e.val = mid.val + w.val) ∨
            (n.val - mid.val ≤ w.val ∧ e.val = n.val)) := by
        by_cases h : i1 > w
        · have h' : w.val < i1.val := h
          obtain ⟨z, hz, hzv⟩ := usize_add_ok (x := mid) (y := w) (by omega)
          exact ⟨z, by simp only [h, ↓reduceIte]; exact hz, Or.inl ⟨by omega, hzv⟩⟩
        · have h' : ¬ w.val < i1.val := h
          exact ⟨n, by simp only [h, ↓reduceIte], Or.inr ⟨by omega, rfl⟩⟩
      rw [he, bind_ok]
      have hen : e.val ≤ n.val := by omega
      have hsm : st.val ≤ mid.val := by omega
      have hme : mid.val ≤ e.val := by omega
      have hr1 : (seg order.val st.val mid.val).Pairwise (KeyLe keys.val) := by
        rw [seg_block hq (by rw [← hn]; omega)]
        exact hB (2 * q)
      have hr2 : (seg order.val mid.val e.val).Pairwise (KeyLe keys.val) := by
        rcases hmidv with ⟨hm, hmv⟩ | ⟨hm, hmv⟩
        · rw [seg_block (w := w.val) (q := 2 * q + 1) (by rw [hmv, hq]; ring) (by rw [← hn]; omega)]
          exact hB (2 * q + 1)
        · have : e.val = n.val := by omega
          rw [hmv, this, seg_self]
          exact List.Pairwise.nil
      have hm0 : Merged keys.val order.val st.val st.val mid.val mid.val e.val [] :=
        ⟨by simp [seg_self], List.Pairwise.nil, fun x hx => by simp at hx⟩
      obtain ⟨r, hr, m, hrm, hmp, hms⟩ := spec_imp_exists (merge_loop_spec keys order mid e st.val
        hsm hme (by omega) hkeys hr1 hr2 mg.val (by omega) mg st mid (le_refl _) hsm (le_refl _) hme
        ⟨[], by simp, hm0⟩)
      rw [hr, bind_ok, spec_ok]
      dsimp only
      have hml : m.length = e.val - st.val := by
        rw [hmp.length_eq, seg_length _ (by omega)]
      refine ⟨⟨hen, ?_, ?_, ?_, ?_⟩, by omega⟩
      · rcases hmidv with ⟨hm, hmv⟩ | ⟨hm, hmv⟩
        · rcases hev with ⟨hm2, hev⟩ | ⟨hm2, hev⟩
          · right
            rw [hev, hmv, hq]
            rw [show 2 * q * w.val + w.val + w.val = (q + 1) * (2 * w.val) by ring]
            exact Nat.mul_mod_left _ _
          · left; exact hev
        · left; omega
      · rw [hrm, ← seg_append order.val (Nat.zero_le _) (show st.val ≤ e.val by omega)]
        exact List.Perm.append hp hmp
      · rw [hrm]
        exact blocks_append (by omega) (by rw [hlen]; exact hmod) hbl (by
          rw [hml]; omega) hms
      · rw [hrm, List.length_append, hlen, hml]; omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hst : st.val = n.val := by
        have : ¬ st.val < n.val := hlt
        omega
      refine ⟨?_, hbl⟩
      rw [hst, hn, seg_zero] at hp
      exact hp
  · exact ⟨hs, hal, hp, hbl, hlen⟩

/-! ## The passes, with widths that double -/

theorem sort_loop_spec (keys : Slice Usize) (order : alloc.vec.Vec Usize) (w : Usize)
    (hperm : (order.val.map (·.val)).Perm (List.range keys.val.length)) (hw : 0 < w.val)
    (hB : Blocks keys.val w.val order.val) :
    eval.machine.order_by_keys_loop1 keys order (alloc.vec.Vec.new Usize) (Slice.len keys) w ⦃ r =>
      (r.val.map (·.val)).Perm (List.range keys.val.length) ∧
        r.val.Pairwise (KeyLe keys.val) ⦄ := by
  have hlen : (Slice.len keys).val = keys.val.length := Slice.len_val keys
  unfold eval.machine.order_by_keys_loop1
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Usize × alloc.vec.Vec Usize × Usize =>
      keys.val.length - q.2.2.val)
    (inv := fun q => q.2.1 = alloc.vec.Vec.new Usize ∧
      (q.1.val.map (·.val)).Perm (List.range keys.val.length) ∧ 0 < q.2.2.val ∧
      Blocks keys.val q.2.2.val q.1.val)
  · rintro ⟨o, _, w⟩ ⟨rfl, hperm, hw, hB⟩
    dsimp only at hperm hw hB ⊢
    have hol : o.val.length = keys.val.length := by
      have := hperm.length_eq; simpa using this
    have hkeys : ∀ x ∈ o.val, x.val < keys.val.length := by
      intro x hx
      have := hperm.mem_iff.mp (List.mem_map_of_mem (f := (·.val)) hx)
      simpa using this
    unfold eval.machine.order_by_keys_loop1.body
    by_cases hlt : w < Slice.len keys
    · have hlt' : w.val < keys.val.length := by rw [← hlen]; exact hlt
      simp only [hlt, ↓reduceIte]
      obtain ⟨mg, hmg, hmp, hmb⟩ := spec_imp_exists (pass_loop_spec keys (Slice.len keys) o w
        (by rw [hlen, hol]) hw hkeys hB (alloc.vec.Vec.new Usize) 0#usize (by simp) (by simp)
        (by simp [seg]) (blocks_of_sorted List.Pairwise.nil _) (by simp))
      rw [hmg, bind_ok]
      obtain ⟨empty,reset,eq⟩ := spec_imp_exists
        (alloc.vec.Vec.resize_spec core.clone.CloneUsize o 0#usize 0#usize (by rfl))
      have clear : empty = alloc.vec.Vec.new Usize := by
        apply alloc.vec.Vec.ext
        apply List.eq_nil_of_length_eq_zero
        simp [eq,List.resize_length]
      simp only [core.mem.swap, uncurry, plan.scope.reset, reset, clear, bind_ok]
      obtain ⟨half, hhalf, hhv⟩ := UScalar.div_spec (Slice.len keys) (y := 2#usize) (by simp)
      rw [hhalf, bind_ok]
      have hperm' : (mg.val.map (·.val)).Perm (List.range keys.val.length) :=
        (hmp.map _).trans hperm
      have hh : half.val = keys.val.length / 2 := by rw [hhv, hlen]; simp
      by_cases hle : w ≤ half
      · have hle' : w.val ≤ keys.val.length / 2 := by
          have : w.val ≤ half.val := hle
          omega
        simp only [hle, ↓reduceIte]
        have hkm : keys.val.length ≤ Usize.max := by rw [← hlen]; scalar_tac
        obtain ⟨w1, hw1, hw1v⟩ := spec_imp_exists (UScalar.mul_spec (x := w) (y := 2#usize)
          (by simp; scalar_tac))
        rw [hw1, bind_ok, spec_ok]
        dsimp only
        have hw1' : w1.val = 2 * w.val := by simp at hw1v; omega
        refine ⟨⟨rfl, hperm', by omega, by rw [hw1']; exact hmb⟩, by omega⟩
      · have hgt : keys.val.length < 2 * w.val := by
          have : ¬ w.val ≤ half.val := hle
          omega
        simp only [hle, ↓reduceIte, spec_ok]
        refine ⟨⟨trivial, hperm', by omega, ?_⟩, by omega⟩
        exact blocks_of_sorted (sorted_of_blocks hmb (by rw [hmp.length_eq, hol]; omega)) _
    · have hge : keys.val.length ≤ w.val := by
        have : ¬ w.val < (Slice.len keys).val := hlt
        omega
      simp only [hlt, ↓reduceIte, spec_ok]
      exact ⟨hperm, sorted_of_blocks hB (by omega)⟩
  · exact ⟨rfl, hperm, hw, hB⟩

theorem range_loop_spec (n : Usize) (order : alloc.vec.Vec Usize) (i : Usize)
    (hi : i.val ≤ n.val) (ho : order.val.map (·.val) = List.range i.val) :
    eval.machine.order_by_keys_loop0 order n i ⦃ r => r.val.map (·.val) = List.range n.val ⦄ := by
  have hnmax : n.val ≤ Usize.max := by scalar_tac
  unfold eval.machine.order_by_keys_loop0
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Usize × Usize => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ q.1.val.map (·.val) = List.range q.2.val)
  · rintro ⟨o, i⟩ ⟨hi, ho⟩
    dsimp only at hi ho ⊢
    unfold eval.machine.order_by_keys_loop0.body
    by_cases hlt : i < n
    · have hlt' : i.val < n.val := hlt
      simp only [hlt, ↓reduceIte]
      have hol : o.val.length = i.val := by
        have := congrArg List.length ho; simpa using this
      obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec o i (by omega))
      rw [hv, bind_ok]
      obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      rw [hi1, bind_ok, spec_ok]
      dsimp only
      have hi1' : i1.val = i.val + 1 := by simpa using hi1v
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hvv, hi1', List.map_append, ho, List.range_succ]
      rfl
    · have hge : i.val = n.val := by
        have : ¬ i.val < n.val := hlt
        omega
      simp only [hlt, ↓reduceIte, spec_ok]
      rw [← hge]; exact ho
  · exact ⟨hi, ho⟩

/-- `order_by_keys` gives the positions of the keys, each once, ordered by their keys. -/
theorem order_by_keys_spec (keys : Slice Usize) :
    eval.machine.order_by_keys keys (alloc.vec.Vec.new Usize) (alloc.vec.Vec.new Usize) ⦃ r =>
      (r.val.map (·.val)).Perm (List.range keys.val.length) ∧
        r.val.Pairwise (KeyLe keys.val) ⦄ := by
  have hlen : (Slice.len keys).val = keys.val.length := Slice.len_val keys
  unfold eval.machine.order_by_keys
  dsimp only
  obtain ⟨o, ho, hov⟩ := spec_imp_exists (range_loop_spec (Slice.len keys)
    (alloc.vec.Vec.new Usize) 0#usize (by simp) (by simp))
  rw [ho, bind_ok]
  refine sort_loop_spec keys o 1#usize (by rw [hov, hlen]) (by simp) ?_
  intro j
  have hle := List.length_take_le (1#usize : Usize).val (o.val.drop (j * (1#usize : Usize).val))
  generalize (o.val.drop (j * (1#usize : Usize).val)).take (1#usize : Usize).val = l at hle ⊢
  match l, hle with
  | [], _ => exact List.Pairwise.nil
  | [x], _ => exact List.pairwise_singleton _ x
  | _ :: _ :: _, h => simp at h

end Lemma.Machine.OrderKeys
