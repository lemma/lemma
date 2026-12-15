module
public import Proofs.Reasons.SizeWalk
public import Proofs.Plan.Pl2Tree
public import Proofs.Plan.BoundWithin

/-! The queue of the walk of `size_reasons`: the nodes in it, each with its path, are the nodes that
the paths of the root lead to, each once. -/

@[expose] public section

open Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RS

/-- A node of the walk with its path. -/
abbrev Item := Expr × Ann × List Nat

/-- The nodes that a step of the walk goes to from a node, each with its path. -/
def kidItems (ao : Bool) (it : Item) : List Item :=
  ((sizeKidsOf ao (it.1, it.2.1)).zipIdx).map fun p => (p.1.1, p.1.2, it.2.2 ++ [p.2])

theorem kidItems_length (ao : Bool) (it : Item) :
    (kidItems ao it).length = (sizeKidsOf ao (it.1, it.2.1)).length := by
  simp [kidItems]

theorem kidItems_getElem? (ao : Bool) (it : Item) (i : Nat) (k : Expr × Ann)
    (h : (sizeKidsOf ao (it.1, it.2.1))[i]? = some k) :
    (kidItems ao it)[i]? = some (k.1, k.2, it.2.2 ++ [i]) := by
  simp only [kidItems, List.getElem?_map, List.getElem?_zipIdx, h]
  simp

theorem kidItems_mem (ao : Bool) (it x : Item) (h : x ∈ kidItems ao it) :
    ∃ i k, (sizeKidsOf ao (it.1, it.2.1))[i]? = some k ∧ x = (k.1, k.2, it.2.2 ++ [i]) := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
  simp only [kidItems, List.getElem?_map, List.getElem?_zipIdx] at hj
  cases hk : (sizeKidsOf ao (it.1, it.2.1))[j]? with
  | none => rw [hk] at hj; simp at hj
  | some k =>
    rw [hk] at hj
    simp at hj
    exact ⟨j, k, hk, hj.symm⟩

theorem kidItems_paths (ao : Bool) (it : Item) :
    (kidItems ao it).Pairwise (fun a b => a.2.2 ≠ b.2.2) := by
  unfold kidItems
  rw [List.pairwise_map]
  have h1 : ((sizeKidsOf ao (it.1, it.2.1)).zipIdx 0).map Prod.snd =
      List.range' 0 (sizeKidsOf ao (it.1, it.2.1)).length := by
    rw [List.zipIdx_map_snd]
  have h2 : (List.range' 0 (sizeKidsOf ao (it.1, it.2.1)).length).Pairwise (· < ·) :=
    List.pairwise_lt_range'
  rw [← h1, List.pairwise_map] at h2
  refine h2.imp (fun {a b} hab h => ?_)
  have := List.append_cancel_left h
  simp at this
  omega

theorem map_snd_zip_take {α β : Type} :
    ∀ (l : List α) (m : List β), ∃ k, (l.zip m).map Prod.snd = m.take k
  | [], m => ⟨0, by simp⟩
  | a :: l, [] => ⟨0, by simp⟩
  | a :: l, b :: m => by
    obtain ⟨k, hk⟩ := map_snd_zip_take l m
    exact ⟨k + 1, by simp [hk]⟩

theorem sizeKidsOf_snd_take (ao : Bool) (n : Expr × Ann) :
    ∃ k, (sizeKidsOf ao n).map Prod.snd = n.2.parts.take k := by
  cases ao
  · simpa [sizeKidsOf] using map_snd_zip_take n.1.parts n.2.parts
  · exact ⟨n.2.parts.length, by simp [sizeKidsOf, Function.comp_def]⟩

theorem annSizes_take_le (ps : List Ann) (k : Nat) : annSizes (ps.take k) ≤ annSizes ps := by
  have := annSizes_append (ps.take k) (ps.drop k)
  rw [List.take_append_drop] at this
  omega

theorem kidItems_anns (ao : Bool) (it : Item) :
    (kidItems ao it).map (fun x => x.2.1) = (sizeKidsOf ao (it.1, it.2.1)).map Prod.snd := by
  have h := List.zipIdx_map_fst 0 (sizeKidsOf ao (it.1, it.2.1))
  have : (kidItems ao it).map (fun x => x.2.1) =
      (((sizeKidsOf ao (it.1, it.2.1)).zipIdx 0).map Prod.fst).map Prod.snd := by
    simp only [kidItems, List.map_map, Function.comp_def]
  rw [this, h]

/-- The evidence of the nodes that a step goes to is smaller than that of the node. -/
theorem kidItems_size (ao : Bool) (it : Item) :
    annSizes ((kidItems ao it).map (fun x => x.2.1)) + 1 ≤ annSize it.2.1 := by
  rw [kidItems_anns]
  obtain ⟨k, hk⟩ := sizeKidsOf_snd_take ao (it.1, it.2.1)
  dsimp only at hk
  rw [hk]
  have h1 := annSizes_take_le it.2.1.parts k
  have h2 : annSize it.2.1 = 1 + annSizes it.2.1.parts := by rw [annSize_eq, annSizes_eq]
  omega

theorem kidItems_length_le (ao : Bool) (it : Item) :
    (kidItems ao it).length + 1 ≤ annSize it.2.1 := by
  have h1 := annSizes_ge_length ((kidItems ao it).map (fun x => x.2.1))
  have h2 := kidItems_size ao it
  simp only [List.length_map] at h1
  omega

/-- What the queue of the walk holds after `next` nodes are done: the root and the nodes that the done
ones go to, each at its path, the paths distinct, and the evidence of the nodes that are not done no
larger than what the root has left. -/
structure WalkInv (ao : Bool) (root : Expr × Ann) (L : List Item) (next : Nat) : Prop where
  eq : L = (root.1, root.2, []) :: (L.take next).flatMap (kidItems ao)
  sound : ∀ it ∈ L, followKids ao it.2.2 root = some (it.1, it.2.1)
  paths : L.Pairwise (fun a b => a.2.2 ≠ b.2.2)
  le : next ≤ L.length
  size : next + annSizes ((L.drop next).map (fun x => x.2.1)) ≤ annSize root.2

theorem WalkInv.init (ao : Bool) (root : Expr × Ann) :
    WalkInv ao root [(root.1, root.2, [])] 0 :=
  ⟨by simp, by simp [followKids], by simp, by simp, by simp [annSizes_eq]⟩

theorem WalkInv.step {ao : Bool} {root : Expr × Ann} {L : List Item} {next : Nat}
    (h : WalkInv ao root L next) {it : Item} (hit : L[next]? = some it) :
    WalkInv ao root (L ++ kidItems ao it) (next + 1) := by
  have hnext : next < L.length := (List.getElem?_eq_some_iff.mp hit).1
  have hdrop : L.drop next = it :: L.drop (next + 1) := by
    rw [List.drop_eq_getElem_cons hnext]
    have : L[next] = it := (List.getElem?_eq_some_iff.mp hit).2
    rw [this]
  have htake : L.take (next + 1) = L.take next ++ [it] := by
    rw [List.take_add_one, hit]; rfl
  have htake' : (L ++ kidItems ao it).take (next + 1) = L.take (next + 1) :=
    List.take_append_of_le_length (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [htake', htake, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    conv_lhs => rw [h.eq]
    simp only [List.cons_append]
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.sound x hx
    · obtain ⟨i, k, hk, rfl⟩ := kidItems_mem ao it x hx
      have hs := h.sound it (List.mem_of_getElem? hit)
      simp only [followKids_append, hs, Option.bind_some, followKids, hk]
  · rw [List.pairwise_append]
    refine ⟨h.paths, kidItems_paths ao it, fun a ha b hb hab => ?_⟩
    obtain ⟨i, k, hk, rfl⟩ := kidItems_mem ao it b hb
    simp only at hab
    -- `a` is the root or a node that a done node goes to, and `it` is not done
    have haeq := h.eq
    have ha' : a ∈ (L.take next).flatMap (kidItems ao) ∨ a = (root.1, root.2, []) := by
      conv at ha => rw [haeq]
      rcases List.mem_cons.mp ha with h1 | h1
      · exact Or.inr h1
      · exact Or.inl h1
    rcases ha' with ha' | rfl
    · obtain ⟨a', ha'mem, ha'kid⟩ := List.mem_flatMap.mp ha'
      obtain ⟨j, k', hk', rfl⟩ := kidItems_mem ao a' a ha'kid
      simp only at hab
      have h1 := List.append_inj' hab (by simp)
      have hpa : a'.2.2 = it.2.2 := h1.1
      have hP : (L.take next ++ it :: L.drop (next + 1)).Pairwise (fun a b => a.2.2 ≠ b.2.2) := by
        rw [← hdrop, List.take_append_drop]; exact h.paths
      exact (List.pairwise_append.mp hP).2.2 a' ha'mem it List.mem_cons_self hpa
    · simp at hab
  · simp only [List.length_append]; omega
  · have hdrop2 : (L ++ kidItems ao it).drop (next + 1) = L.drop (next + 1) ++ kidItems ao it :=
      List.drop_append_of_le_length (by omega)
    rw [hdrop2, List.map_append, annSizes_append]
    have h1 := h.size
    rw [hdrop] at h1
    simp only [List.map_cons, annSizes] at h1
    have h2 := kidItems_size ao it
    omega

theorem WalkInv.closed {ao : Bool} {root : Expr × Ann} {L : List Item} (h : WalkInv ao root L L.length)
    {it : Item} (hit : it ∈ L) {k : Item} (hk : k ∈ kidItems ao it) : k ∈ L := by
  have heq := h.eq
  rw [List.take_length] at heq
  rw [heq]
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨it, hit, hk⟩)

theorem WalkInv.complete {ao : Bool} {root : Expr × Ann} {L : List Item}
    (h : WalkInv ao root L L.length) :
    ∀ (ns : List Nat) (it : Item), it ∈ L → ∀ x, followKids ao ns (it.1, it.2.1) = some x →
      (x.1, x.2, it.2.2 ++ ns) ∈ L
  | [], it, hit, x, hx => by
    simp only [followKids] at hx
    cases hx
    simpa using hit
  | i :: ns, it, hit, x, hx => by
    simp only [followKids] at hx
    cases hk : (sizeKidsOf ao (it.1, it.2.1))[i]? with
    | none => rw [hk] at hx; simp at hx
    | some k =>
      rw [hk] at hx
      have hmem : (k.1, k.2, it.2.2 ++ [i]) ∈ kidItems ao it :=
        List.mem_of_getElem? (kidItems_getElem? ao it i k hk)
      have hL := h.closed hit hmem
      have := WalkInv.complete h ns (k.1, k.2, it.2.2 ++ [i]) hL x hx
      simpa [List.append_assoc] using this

theorem WalkInv.final {ao : Bool} {root : Expr × Ann} {L : List Item}
    (h : WalkInv ao root L L.length) :
    (∀ (x : Expr × Ann) (ns : List Nat), followKids ao ns root = some x ↔
      (x.1, x.2, ns) ∈ L) ∧ L.Pairwise (fun a b => a.2.2 ≠ b.2.2) := by
  refine ⟨fun x ns => ⟨fun hx => ?_, fun hx => ?_⟩, h.paths⟩
  · have hroot : (root.1, root.2, ([] : List Nat)) ∈ L := by
      have heq := h.eq
      rw [heq]
      exact List.mem_cons_self
    have := h.complete ns _ hroot x hx
    simpa using this
  · have := h.sound _ hx
    simpa using this

theorem annSize_part_lt (a p : Ann) (h : p ∈ a.parts) : annSize p + 1 ≤ annSize a := by
  rw [annSize_eq a]
  have : annSize p ≤ (a.parts.map annSize).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem h)
  omega

theorem followKids_size (ao : Bool) :
    ∀ (ns : List Nat) (n x : Expr × Ann), followKids ao ns n = some x →
      ns.length + annSize x.2 ≤ annSize n.2
  | [], n, x, h => by cases h; simp
  | i :: ns, n, x, h => by
    simp only [followKids] at h
    cases hk : (sizeKidsOf ao n)[i]? with
    | none => rw [hk] at h; simp at h
    | some k =>
      rw [hk] at h
      have h1 := followKids_size ao ns k x h
      have h2 : annSize k.2 + 1 ≤ annSize n.2 := by
        apply annSize_part_lt
        cases ao
        · exact List.mem_of_getElem? ((sizeKidsOf_false_getElem? n i k).mp hk).2
        · exact List.mem_of_getElem? ((sizeKidsOf_true_getElem? n i k).mp hk).2
      simp only [List.length_cons]
      omega

theorem WalkInv.room {ao : Bool} {root : Expr × Ann} {L : List Item} {next : Nat}
    (h : WalkInv ao root L next) {it : Item} (hit : L[next]? = some it) :
    L.length + (kidItems ao it).length ≤ annSize root.2 := by
  have hnext : next < L.length := (List.getElem?_eq_some_iff.mp hit).1
  have hdrop : L.drop next = it :: L.drop (next + 1) := by
    rw [List.drop_eq_getElem_cons hnext]
    have : L[next] = it := (List.getElem?_eq_some_iff.mp hit).2
    rw [this]
  have h1 := h.size
  rw [hdrop] at h1
  simp only [List.map_cons, annSizes] at h1
  have h2 := annSizes_ge_length ((L.drop (next + 1)).map (fun x => x.2.1))
  simp only [List.length_map, List.length_drop] at h2
  have h3 := kidItems_length_le ao it
  omega

end Lemma.Link.RS
