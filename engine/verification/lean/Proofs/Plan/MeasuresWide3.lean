module
public import Proofs.Plan.MeasuresWide2

/-! Package PM-B: the pure facts about sorted lists of measures and exponents that the merge loop
`wide_dim_axpy` (`engine/src/core/plan/measures.rs`) needs. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

/-- The measures of a list strictly increase. -/
def Srt (l : List (Usize × plan.measures.Wide)) : Prop := (l.map (·.1.val)).Pairwise (· < ·)

/-- The measure at a position, infinity past the end. -/
def kk (l : List (Usize × plan.measures.Wide)) (i : Nat) : WithTop Nat :=
  match l[i]? with
  | some p => ((p.1.val : Nat) : WithTop Nat)
  | none => ⊤

theorem kk_of_lt {l : List (Usize × plan.measures.Wide)} {i : Nat} (h : i < l.length) :
    kk l i = ((l[i].1.val : Nat) : WithTop Nat) := by
  simp [kk, h]

theorem kk_of_entry {l : List (Usize × plan.measures.Wide)} {i : Nat} (h : i < l.length)
    {p : Usize} {w : plan.measures.Wide} (e : l[i] = (p, w)) : kk l i = ((p.val : Nat) : WithTop Nat) := by
  rw [kk_of_lt h, e]

theorem kk_of_le {l : List (Usize × plan.measures.Wide)} {i : Nat} (h : l.length ≤ i) :
    kk l i = ⊤ := by
  simp [kk, List.getElem?_eq_none h]

theorem Srt.drop {l : List (Usize × plan.measures.Wide)} (h : Srt l) (i : Nat) : Srt (l.drop i) := by
  unfold Srt
  rw [List.map_drop]
  exact h.sublist (List.drop_sublist _ _)

theorem Srt.head_lt {l : List (Usize × plan.measures.Wide)} (h : Srt l) {i : Nat}
    (hi : i < l.length) {r : Usize × plan.measures.Wide} (hr : r ∈ l.drop (i + 1)) :
    l[i].1.val < r.1.val := by
  have := h.drop i
  rw [List.drop_eq_getElem_cons hi] at this
  unfold Srt at this
  simp only [List.map_cons, List.pairwise_cons] at this
  exact this.1 _ (List.mem_map_of_mem hr)

theorem lt_of_mem_drop {l : List (Usize × plan.measures.Wide)} {i : Nat}
    {r : Usize × plan.measures.Wide} (hr : r ∈ l.drop i) : i < l.length := by
  by_contra hn
  rw [List.drop_of_length_le (by omega)] at hr
  simp at hr

theorem kk_le_of_mem {l : List (Usize × plan.measures.Wide)} (h : Srt l) {i : Nat}
    {r : Usize × plan.measures.Wide} (hr : r ∈ l.drop i) :
    kk l i ≤ ((r.1.val : Nat) : WithTop Nat) := by
  have hi := lt_of_mem_drop hr
  rw [kk_of_lt hi]
  rw [List.drop_eq_getElem_cons hi, List.mem_cons] at hr
  rcases hr with rfl | hr
  · exact le_rfl
  · exact WithTop.coe_le_coe.mpr (h.head_lt hi hr).le

theorem kk_lt_of_mem {l : List (Usize × plan.measures.Wide)} (h : Srt l) {i : Nat}
    {r : Usize × plan.measures.Wide} (hr : r ∈ l.drop (i + 1)) :
    kk l i < ((r.1.val : Nat) : WithTop Nat) := by
  have hi : i < l.length := by have := lt_of_mem_drop hr; omega
  rw [kk_of_lt hi]
  exact WithTop.coe_lt_coe.mpr (h.head_lt hi hr)

theorem Srt.length_le {l : List (Usize × plan.measures.Wide)} (h : Srt l) {n : Nat}
    (hn : ∀ p ∈ l, p.1.val < n) : l.length ≤ n := by
  have hnd : (l.map (·.1.val)).Nodup := h.imp (fun {a b} h => ne_of_lt h)
  have hsub : (l.map (·.1.val)).toFinset ⊆ Finset.range n := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    simpa using hn p hp
  have := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hnd, List.length_map, Finset.card_range] at this

theorem wval_nil (m : Nat) : wval [] m = 0 := by simp [wval]

theorem wval_append (l1 l2 : List (Usize × plan.measures.Wide)) (m : Nat) :
    wval (l1 ++ l2) m = wval l1 m + wval l2 m := by
  simp [wval, List.filter_append, List.map_append, List.sum_append]

theorem wval_single (p : Usize × plan.measures.Wide) (m : Nat) :
    wval [p] m = if p.1.val = m then wint p.2 else 0 := by
  by_cases h : p.1.val = m <;> simp [wval, h]

theorem wval_take_succ (l : List (Usize × plan.measures.Wide)) {i : Nat} (h : i < l.length)
    (m : Nat) : wval (l.take (i + 1)) m =
      wval (l.take i) m + if l[i].1.val = m then wint l[i].2 else 0 := by
  rw [List.take_succ_eq_append_getElem h, wval_append, wval_single]

end Lemma.Link.Meas
