import Proofs.Basic
import Specification.Core

/-! Place sets (`core/src/evaluation/key_sets.rs`): the union of two ascending lists. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer Specification

/-- The order of keys. -/
def Before (a b : Place) : Prop :=
  a.frame.val < b.frame.val ∨ a.frame.val = b.frame.val ∧ a.term.val < b.term.val

theorem Before.trans {a b c : Place} (h : Before a b) (h' : Before b c) : Before a c := by
  unfold Before at *; omega

theorem Before.irrefl (a : Place) : ¬ Before a a := by unfold Before; omega

theorem Before.total {a b : Place} (h : ¬ Before a b) (h' : ¬ Before b a) : a = b := by
  obtain ⟨af, ap⟩ := a
  obtain ⟨bf, bp⟩ := b
  simp only [Before] at *
  have h1 : af = bf := by scalar_tac
  have h2 : ap = bp := by scalar_tac
  rw [h1, h2]

/-- An ascending list of keys. -/
def Ascending (l : List Place) : Prop := l.Pairwise Before

theorem Ascending.nodup {l : List Place} (h : Ascending l) : l.Nodup :=
  List.Pairwise.imp (by intro a b hab he; subst he; exact Before.irrefl _ hab) h

@[step]
theorem before_spec (a b : Place) : evaluation.key_sets.before a b ⦃ r => r = true ↔ Before a b ⦄ := by
  unfold evaluation.key_sets.before
  split_ifs with h h'
  · simp only [spec_ok, true_iff]
    left; scalar_tac
  · simp only [spec_ok, decide_eq_true_eq]
    unfold Before
    constructor
    · intro h2; right; scalar_tac
    · intro h2; scalar_tac
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    unfold Before
    have : a.frame.val ≠ b.frame.val := by scalar_tac
    scalar_tac

/-- The finite set of keys that all keys are drawn from. -/
abbrev Universe := Finset Place

theorem length_le_card {l : List Place} (U : Universe) (hl : Ascending l) (h : ∀ k ∈ l, k ∈ U) :
    l.length ≤ U.card := by
  classical
  rw [← List.toFinset_card_of_nodup hl.nodup]
  exact Finset.card_le_card (fun k hk => h k (List.mem_toFinset.mp hk))

/-- Cloning keys gives the same keys. -/
theorem key_clone (k : Place) : Place.Insts.CoreCloneClone.clone k = ok k := rfl

@[step]
theorem one_spec (k : Place) : evaluation.key_sets.one k ⦃ r => r.val = [k] ⦄ := by
  unfold evaluation.key_sets.one vectors.pushed
  step*

/-- How `next` chooses. -/
@[step]
theorem next_spec (a b : Slice Place) (i j : Usize) (hi : i.val ≤ a.length) (hj : j.val ≤ b.length)
    (h : i.val < a.length ∨ j.val < b.length) :
    evaluation.key_sets.next a b i j ⦃ r =>
      match r with
      | .Left => ∃ hi : i.val < a.val.length, ∀ hj : j.val < b.val.length,
          Before a.val[i.val] b.val[j.val]
      | .Right => ∃ hj : j.val < b.val.length, ∀ hi : i.val < a.val.length,
          Before b.val[j.val] a.val[i.val]
      | .Both => ∃ hi : i.val < a.val.length, ∃ hj : j.val < b.val.length,
          a.val[i.val] = b.val[j.val] ⦄ := by
  unfold evaluation.key_sets.next
  step*
  refine ⟨by scalar_tac, by scalar_tac, ?_⟩
  simp_all
  exact Before.total ‹_› ‹_›

@[step]
theorem more_spec (a b : Slice Place) (i j : Usize) :
    evaluation.key_sets.more a b i j ⦃ r => r = true ↔ i.val < a.length ∨ j.val < b.length ⦄ := by
  unfold evaluation.key_sets.more
  step*

/-- Where the union of two lists stands. -/
structure Merging (a b : List Place) (all : List Place) (i j : Nat) : Prop where
  iLe : i ≤ a.length
  jLe : j ≤ b.length
  ascending : Ascending all
  mem : ∀ k, k ∈ all ↔ k ∈ a.take i ∨ k ∈ b.take j
  left : ∀ x ∈ all, ∀ y ∈ a.drop i, Before x y
  right : ∀ x ∈ all, ∀ y ∈ b.drop j, Before x y

theorem Merging.swap {a b all : List Place} {i j : Nat} (h : Merging a b all i j) :
    Merging b a all j i :=
  ⟨h.jLe, h.iLe, h.ascending, fun k => (h.mem k).trans Or.comm, h.right, h.left⟩

theorem Ascending.push {l : List Place} (h : Ascending l) {k : Place} (hk : ∀ x ∈ l, Before x k) :
    Ascending (l ++ [k]) := by
  simp only [Ascending, List.pairwise_append]
  exact ⟨h, by simp, by simpa using hk⟩

theorem Ascending.drop {l : List Place} (h : Ascending l) {i : Nat} (hi : i < l.length) :
    ∀ y ∈ l.drop (i + 1), Before l[i] y := by
  have h' : Ascending (l.drop i) := List.Pairwise.sublist (List.drop_sublist i l) h
  rw [List.drop_eq_getElem_cons hi] at h'
  exact (List.pairwise_cons.mp h').1

/-- Everything from a position on is after what is before the element there. -/
theorem Ascending.after {l : List Place} (h : Ascending l) {j : Nat} {k : Place}
    (hk : ∀ hj : j < l.length, Before k l[j]) : ∀ y ∈ l.drop j, Before k y := by
  by_cases hj : j < l.length
  · rw [List.drop_eq_getElem_cons hj]
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hk hj
    · exact (hk hj).trans (h.drop hj y hy)
  · simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt hj)]

theorem Merging.takeLeft {a b all : List Place} {i j : Nat} (h : Merging a b all i j)
    (ha : Ascending a) (hb : Ascending b) (hi : i < a.length)
    (hk : ∀ hj : j < b.length, Before a[i] b[j]) :
    Merging a b (all ++ [a[i]]) (i + 1) j where
  iLe := hi
  jLe := h.jLe
  ascending := h.ascending.push fun x hx =>
    h.left x hx _ (by rw [List.drop_eq_getElem_cons hi]; exact List.mem_cons_self)
  mem k := by
    rw [List.take_succ_eq_append_getElem hi]
    simp only [List.mem_append, List.mem_singleton, h.mem]
    tauto
  left x hx y hy := by
    rcases List.mem_append.mp hx with hx | hx
    · refine h.left x hx y ?_
      rw [List.drop_eq_getElem_cons hi]
      exact List.mem_cons_of_mem _ hy
    · rw [List.mem_singleton.mp hx]
      exact ha.drop hi y hy
  right x hx y hy := by
    rcases List.mem_append.mp hx with hx | hx
    · exact h.right x hx y hy
    · rw [List.mem_singleton.mp hx]
      exact hb.after hk y hy

theorem Merging.takeBoth {a b all : List Place} {i j : Nat} (h : Merging a b all i j)
    (ha : Ascending a) (hb : Ascending b) (hi : i < a.length) (hj : j < b.length)
    (he : a[i] = b[j]) : Merging a b (all ++ [a[i]]) (i + 1) (j + 1) where
  iLe := hi
  jLe := hj
  ascending := h.ascending.push fun x hx =>
    h.left x hx _ (by rw [List.drop_eq_getElem_cons hi]; exact List.mem_cons_self)
  mem k := by
    rw [List.take_succ_eq_append_getElem hi, List.take_succ_eq_append_getElem hj]
    simp only [List.mem_append, List.mem_singleton, h.mem, he]
    tauto
  left x hx y hy := by
    rcases List.mem_append.mp hx with hx | hx
    · refine h.left x hx y ?_
      rw [List.drop_eq_getElem_cons hi]
      exact List.mem_cons_of_mem _ hy
    · rw [List.mem_singleton.mp hx]
      exact ha.drop hi y hy
  right x hx y hy := by
    rcases List.mem_append.mp hx with hx | hx
    · refine h.right x hx y ?_
      rw [List.drop_eq_getElem_cons hj]
      exact List.mem_cons_of_mem _ hy
    · rw [List.mem_singleton.mp hx, he]
      exact hb.drop hj y hy

/-- The keys of an analysis are from a set, not larger than a list can be. -/
structure Bounded (U : Universe) (l : List Place) : Prop where
  ascending : Ascending l
  mem : ∀ k ∈ l, k ∈ U

@[step]
theorem union_loop_spec (U : Universe) (hU : U.card ≤ Usize.max) (a b : Slice Place)
    (ha : Bounded U a.val) (hb : Bounded U b.val) (all : alloc.vec.Vec Place) (i j : Usize)
    (h : Merging a.val b.val all.val i.val j.val) :
    evaluation.key_sets.union_loop a b all i j ⦃ r => Bounded U r.val ∧
      ∀ k, k ∈ r.val ↔ k ∈ a.val ∨ k ∈ b.val ⦄ := by
  unfold evaluation.key_sets.union_loop
  apply loop.spec_decr_nat
    (measure := fun (p : alloc.vec.Vec Place × Usize × Usize) =>
      (a.length - p.2.1.val) + (b.length - p.2.2.val))
    (inv := fun p => Merging a.val b.val p.1.val p.2.1.val p.2.2.val)
  · rintro ⟨all, i, j⟩ h
    have hin : ∀ k ∈ all.val, k ∈ U := fun k hk => by
      rcases (h.mem k).mp hk with hk | hk
      · exact ha.mem k (List.mem_of_mem_take hk)
      · exact hb.mem k (List.mem_of_mem_take hk)
    have h1 := h.iLe
    have h2 := h.jLe
    simp only at h h1 h2 ⊢
    have room : ∀ k : Place, Ascending (all.val ++ [k]) → k ∈ U → all.length < Usize.max := by
      intro k hk hkU
      have := length_le_card U hk (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hin x hx
        · rw [List.mem_singleton.mp hx]; exact hkU)
      simp at this
      scalar_tac
    unfold evaluation.key_sets.union_loop.body
    step as ⟨m, hm'⟩
    split_ifs with hm
    · rw [hm'] at hm
      step as ⟨f, hf⟩
      cases f with
      | Left =>
        obtain ⟨hi, hk⟩ := hf
        have m := h.takeLeft ha.ascending hb.ascending hi hk
        have := room _ m.ascending (ha.mem _ (List.getElem_mem hi))
        step*
      | Right =>
        obtain ⟨hj, hk⟩ := hf
        have m := (h.swap.takeLeft hb.ascending ha.ascending hj hk).swap
        have := room _ m.ascending (hb.mem _ (List.getElem_mem hj))
        step*
      | Both =>
        obtain ⟨hi, hj, hk⟩ := hf
        have m := h.takeBoth ha.ascending hb.ascending hi hj hk
        have := room _ m.ascending (ha.mem _ (List.getElem_mem hi))
        step*
    · have hi : i.val = a.val.length := by scalar_tac
      have hj : j.val = b.val.length := by scalar_tac
      simp only [spec_ok]
      refine ⟨⟨h.ascending, hin⟩, fun k => ?_⟩
      rw [h.mem, hi, hj, List.take_length, List.take_length]
  · exact h

@[step]
theorem union_spec (U : Universe) (hU : U.card ≤ Usize.max) (a b : Slice Place)
    (ha : Bounded U a.val) (hb : Bounded U b.val) :
    evaluation.key_sets.union a b ⦃ r => Bounded U r.val ∧
      ∀ k, k ∈ r.val ↔ k ∈ a.val ∨ k ∈ b.val ⦄ := by
  unfold evaluation.key_sets.union
  exact union_loop_spec U hU a b ha hb _ _ _
    ⟨by simp, by simp, by simp [Ascending], by simp, by simp, by simp⟩

end Lemma.Proofs
