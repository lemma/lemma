module
public import Proofs.Reasons.TypingWalkReach

/-! The queue of the walk (`TBInv`): it starts with the root, a step appends the children of the item
at `next`, and it is no longer than the evidence of the root. -/

@[expose] public section

open Lemma.Ir

namespace Lemma.Link

open Classical

theorem kidItems_size (P : Program) (it : TItem × List Nat) :
    (((TItem.kidItems P it).map fun x => x.1.a.size).sum) + 1 ≤ it.1.a.size := by
  have : (TItem.kidItems P it).map (fun x => x.1.a.size) = (it.1.kids P).map fun k => k.2.a.size := by
    unfold TItem.kidItems
    simp only [List.map_map]
    rfl
  rw [this]
  exact kids_size P it.1

theorem kidItems_length_le (P : Program) (it : TItem × List Nat) :
    (TItem.kidItems P it).length + 1 ≤ it.1.a.size := by
  have h1 : ∀ l : List Nat, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      have := h a List.mem_cons_self
      have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.length_cons, List.sum_cons]
      omega
  have h2 := h1 ((TItem.kidItems P it).map fun x => x.1.a.size) (by
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact Lemma.Ir.Typing.Ann.size_pos _)
  simp only [List.length_map] at h2
  have := kidItems_size P it
  omega

theorem kidItems_paths (P : Program) (it : TItem × List Nat) :
    (TItem.kidItems P it).Pairwise (fun a b => a.2 ≠ b.2) := by
  unfold TItem.kidItems
  rw [List.pairwise_map]
  have h := kids_sorted P it.1
  rw [List.pairwise_map] at h
  refine h.imp (fun {a b} hab h' => ?_)
  have := List.append_cancel_left h'
  simp at this
  omega

theorem kidItems_mem (P : Program) (it x : TItem × List Nat) (h : x ∈ TItem.kidItems P it) :
    ∃ i k, (i, k) ∈ it.1.kids P ∧ x = (k, it.2 ++ [i]) := by
  unfold TItem.kidItems at h
  obtain ⟨⟨i, k⟩, hk, rfl⟩ := List.mem_map.mp h
  exact ⟨i, k, hk, rfl⟩

theorem tbinv_init (P : Program) (root : TItem) : TBInv P root [(root, [])] 0 :=
  ⟨by simp, by simp, by simp, by simp⟩

theorem tbinv_step {P : Program} {root : TItem} {L : List (TItem × List Nat)} {next : Nat}
    (h : TBInv P root L next) {it : TItem × List Nat} (hit : L[next]? = some it) :
    TBInv P root (L ++ TItem.kidItems P it) (next + 1) := by
  have hnext : next < L.length := (List.getElem?_eq_some_iff.mp hit).1
  have hdrop : L.drop next = it :: L.drop (next + 1) := by
    rw [List.drop_eq_getElem_cons hnext]
    have : L[next] = it := (List.getElem?_eq_some_iff.mp hit).2
    rw [this]
  have htake : L.take (next + 1) = L.take next ++ [it] := by
    rw [List.take_add_one, hit]; rfl
  have htake' : (L ++ TItem.kidItems P it).take (next + 1) = L.take (next + 1) :=
    List.take_append_of_le_length (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [htake', htake, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    conv_lhs => rw [h.eq]
    simp only [List.cons_append]
  · simp only [List.length_append]; omega
  · have hdrop2 : (L ++ TItem.kidItems P it).drop (next + 1) =
        L.drop (next + 1) ++ TItem.kidItems P it :=
      List.drop_append_of_le_length (by omega)
    rw [hdrop2, List.map_append, List.sum_append]
    have h1 := h.size
    rw [hdrop] at h1
    simp only [List.map_cons, List.sum_cons] at h1
    have h2 := kidItems_size P it
    omega
  · rw [List.pairwise_append]
    refine ⟨h.paths, kidItems_paths P it, fun a ha b hb hab => ?_⟩
    obtain ⟨i, k, hk, rfl⟩ := kidItems_mem P it b hb
    simp only at hab
    have haeq := h.eq
    have ha' : a ∈ (L.take next).flatMap (TItem.kidItems P) ∨ a = (root, []) := by
      conv at ha => rw [haeq]
      rcases List.mem_cons.mp ha with h1 | h1
      · exact Or.inr h1
      · exact Or.inl h1
    rcases ha' with ha' | rfl
    · obtain ⟨a', ha'mem, ha'kid⟩ := List.mem_flatMap.mp ha'
      obtain ⟨j, k', hk', rfl⟩ := kidItems_mem P a' a ha'kid
      simp only at hab
      have h1 := List.append_inj' hab (by simp)
      have hpa : a'.2 = it.2 := h1.1
      have hP : (L.take next ++ it :: L.drop (next + 1)).Pairwise (fun a b => a.2 ≠ b.2) := by
        rw [← hdrop, List.take_append_drop]; exact h.paths
      exact (List.pairwise_append.mp hP).2.2 a' ha'mem it List.mem_cons_self hpa
    · simp at hab

theorem tbinv_room {P : Program} {root : TItem} {L : List (TItem × List Nat)} {next : Nat}
    (h : TBInv P root L next) {it : TItem × List Nat} (hit : L[next]? = some it) :
    L.length + (TItem.kidItems P it).length ≤ root.a.size := by
  have hnext : next < L.length := (List.getElem?_eq_some_iff.mp hit).1
  have hdrop : L.drop next = it :: L.drop (next + 1) := by
    rw [List.drop_eq_getElem_cons hnext]
    have : L[next] = it := (List.getElem?_eq_some_iff.mp hit).2
    rw [this]
  have h1 := h.size
  rw [hdrop] at h1
  simp only [List.map_cons, List.sum_cons] at h1
  have h2 : (L.drop (next + 1)).length ≤ ((L.drop (next + 1)).map fun x => x.1.a.size).sum := by
    have key : ∀ l : List (TItem × List Nat), l.length ≤ (l.map fun x => x.1.a.size).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        have := Lemma.Ir.Typing.Ann.size_pos a.1.a
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
    exact key _
  simp only [List.length_drop] at h2
  have h3 := kidItems_length_le P it
  omega

theorem tbinv_length {P : Program} {root : TItem} {L : List (TItem × List Nat)}
    (h : TBInv P root L L.length) : L.length ≤ root.a.size := by
  have h1 := h.size
  simp only [List.drop_length, List.map_nil, List.sum_nil] at h1
  omega

end Lemma.Link
