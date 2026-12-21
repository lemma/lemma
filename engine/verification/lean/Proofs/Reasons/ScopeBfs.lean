module
public import Specification.Link.Plan

/-! A walk by a queue (`ann_positions` of `engine/src/core/plan/scope_reasons.rs`) over any nodes with a
function of their parts: the queue holds the nodes that the paths of the root lead to, each once with
its path. The invariant has a function of the parts and a weight that falls from a node to its parts. -/

@[expose] public section

namespace Lemma.Link.SC

variable {N : Type}

/-- The nodes that a step of the walk goes to from a node, each with its path. -/
def kidItems (K : N → List N) (it : N × List Nat) : List (N × List Nat) :=
  ((K it.1).zipIdx).map fun p => (p.1, it.2 ++ [p.2])

/-- The node that a path leads to. -/
def follow (K : N → List N) : List Nat → N → Option N
  | [], n => some n
  | i :: ns, n => ((K n)[i]?).bind (follow K ns)

theorem follow_append (K : N → List N) :
    ∀ (ns ms : List Nat) (n : N), follow K (ns ++ ms) n = (follow K ns n).bind (follow K ms)
  | [], ms, n => by simp [follow]
  | i :: ns, ms, n => by
    simp only [List.cons_append, follow]
    cases (K n)[i]? with
    | none => rfl
    | some k => exact follow_append K ns ms k

theorem kidItems_length (K : N → List N) (it : N × List Nat) :
    (kidItems K it).length = (K it.1).length := by
  simp [kidItems]

theorem kidItems_getElem? (K : N → List N) (it : N × List Nat) (i : Nat) (k : N)
    (h : (K it.1)[i]? = some k) : (kidItems K it)[i]? = some (k, it.2 ++ [i]) := by
  simp only [kidItems, List.getElem?_map, List.getElem?_zipIdx, h]
  simp

theorem kidItems_mem (K : N → List N) (it x : N × List Nat) (h : x ∈ kidItems K it) :
    ∃ i k, (K it.1)[i]? = some k ∧ x = (k, it.2 ++ [i]) := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
  simp only [kidItems, List.getElem?_map, List.getElem?_zipIdx] at hj
  cases hk : (K it.1)[j]? with
  | none => rw [hk] at hj; simp at hj
  | some k =>
    rw [hk] at hj
    simp at hj
    exact ⟨j, k, hk, hj.symm⟩

theorem kidItems_paths (K : N → List N) (it : N × List Nat) :
    (kidItems K it).Pairwise (fun a b => a.2 ≠ b.2) := by
  unfold kidItems
  rw [List.pairwise_map]
  have h1 : ((K it.1).zipIdx 0).map Prod.snd = List.range' 0 (K it.1).length := by
    rw [List.zipIdx_map_snd]
  have h2 : (List.range' 0 (K it.1).length).Pairwise (· < ·) := List.pairwise_lt_range'
  rw [← h1, List.pairwise_map] at h2
  refine h2.imp (fun {a b} hab h => ?_)
  have := List.append_cancel_left h
  simp at this
  omega

theorem sum_ge_length (l : List Nat) (h : ∀ x ∈ l, 1 ≤ x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a List.mem_cons_self
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.sum_cons]
    omega

/-- The weight of the nodes that a step goes to is less than that of the node. -/
structure Weigh (K : N → List N) (w : N → Nat) : Prop where
  pos : ∀ n, 1 ≤ w n
  kids : ∀ n, ((K n).map w).sum + 1 ≤ w n

theorem Weigh.kidItems_size {K : N → List N} {w : N → Nat} (hw : Weigh K w) (it : N × List Nat) :
    (((kidItems K it).map fun x => w x.1).sum) + 1 ≤ w it.1 := by
  have : (kidItems K it).map (fun x => w x.1) = (K it.1).map w := by
    have h := List.zipIdx_map_fst 0 (K it.1)
    simp only [kidItems, List.map_map]
    conv_rhs => rw [← h, List.map_map]
    rfl
  rw [this]
  exact hw.kids it.1

theorem Weigh.kidItems_length_le {K : N → List N} {w : N → Nat} (hw : Weigh K w)
    (it : N × List Nat) : (kidItems K it).length + 1 ≤ w it.1 := by
  have h1 := sum_ge_length ((kidItems K it).map fun x => w x.1) (by
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact hw.pos _)
  have h2 := hw.kidItems_size it
  simp only [List.length_map] at h1
  omega

/-- What the queue of the walk holds after `next` nodes are done: the root and the nodes that the
done ones go to, each at its path, the paths distinct, and the weight of the nodes that are not done
no larger than what the root has left. -/
structure BInv (K : N → List N) (w : N → Nat) (root : N) (L : List (N × List Nat))
    (next : Nat) : Prop where
  later : ∀ i < next, i < 1 + ((L.take i).flatMap (kidItems K)).length
  eq : L = (root, []) :: (L.take next).flatMap (kidItems K)
  sound : ∀ it ∈ L, follow K it.2 root = some it.1
  paths : L.Pairwise (fun a b => a.2 ≠ b.2)
  le : next ≤ L.length
  size : next + ((L.drop next).map (fun x => w x.1)).sum ≤ w root

theorem BInv.init (K : N → List N) (w : N → Nat) (root : N) :
    BInv K w root [(root, [])] 0 :=
  ⟨by simp, by simp, by simp [follow], by simp, by simp, by simp⟩

theorem BInv.step {K : N → List N} {w : N → Nat} (hw : Weigh K w) {root : N}
    {L : List (N × List Nat)} {next : Nat} (h : BInv K w root L next) {it : N × List Nat}
    (hit : L[next]? = some it) : BInv K w root (L ++ kidItems K it) (next + 1) := by
  have hnext : next < L.length := (List.getElem?_eq_some_iff.mp hit).1
  have hdrop : L.drop next = it :: L.drop (next + 1) := by
    rw [List.drop_eq_getElem_cons hnext]
    have : L[next] = it := (List.getElem?_eq_some_iff.mp hit).2
    rw [this]
  have htake : L.take (next + 1) = L.take next ++ [it] := by
    rw [List.take_add_one, hit]; rfl
  have htake' : (L ++ kidItems K it).take (next + 1) = L.take (next + 1) :=
    List.take_append_of_le_length (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [List.take_append_of_le_length (by omega : i ≤ L.length)]
    by_cases earlier : i < next
    · exact h.later i earlier
    · have eq := congrArg List.length h.eq
      rw [List.length_cons] at eq
      rw [show i = next by omega]
      omega
  · rw [htake', htake, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    conv_lhs => rw [h.eq]
    simp only [List.cons_append]
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.sound x hx
    · obtain ⟨i, k, hk, rfl⟩ := kidItems_mem K it x hx
      have hs := h.sound it (List.mem_of_getElem? hit)
      simp only [follow_append, hs, Option.bind_some, follow, hk]
  · rw [List.pairwise_append]
    refine ⟨h.paths, kidItems_paths K it, fun a ha b hb hab => ?_⟩
    obtain ⟨i, k, hk, rfl⟩ := kidItems_mem K it b hb
    simp only at hab
    have haeq := h.eq
    have ha' : a ∈ (L.take next).flatMap (kidItems K) ∨ a = (root, []) := by
      conv at ha => rw [haeq]
      rcases List.mem_cons.mp ha with h1 | h1
      · exact Or.inr h1
      · exact Or.inl h1
    rcases ha' with ha' | rfl
    · obtain ⟨a', ha'mem, ha'kid⟩ := List.mem_flatMap.mp ha'
      obtain ⟨j, k', hk', rfl⟩ := kidItems_mem K a' a ha'kid
      simp only at hab
      have h1 := List.append_inj' hab (by simp)
      have hpa : a'.2 = it.2 := h1.1
      have hP : (L.take next ++ it :: L.drop (next + 1)).Pairwise (fun a b => a.2 ≠ b.2) := by
        rw [← hdrop, List.take_append_drop]; exact h.paths
      exact (List.pairwise_append.mp hP).2.2 a' ha'mem it List.mem_cons_self hpa
    · simp at hab
  · simp only [List.length_append]; omega
  · have hdrop2 : (L ++ kidItems K it).drop (next + 1) = L.drop (next + 1) ++ kidItems K it :=
      List.drop_append_of_le_length (by omega)
    rw [hdrop2, List.map_append, List.sum_append]
    have h1 := h.size
    rw [hdrop] at h1
    simp only [List.map_cons, List.sum_cons] at h1
    have h2 := hw.kidItems_size it
    omega

theorem BInv.closed {K : N → List N} {w : N → Nat} {root : N} {L : List (N × List Nat)}
    (h : BInv K w root L L.length) {it : N × List Nat} (hit : it ∈ L) {k : N × List Nat}
    (hk : k ∈ kidItems K it) : k ∈ L := by
  have heq := h.eq
  rw [List.take_length] at heq
  rw [heq]
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨it, hit, hk⟩)

theorem BInv.complete {K : N → List N} {w : N → Nat} {root : N} {L : List (N × List Nat)}
    (h : BInv K w root L L.length) :
    ∀ (ns : List Nat) (it : N × List Nat), it ∈ L → ∀ x, follow K ns it.1 = some x →
      (x, it.2 ++ ns) ∈ L
  | [], it, hit, x, hx => by
    simp only [follow] at hx
    cases hx
    simpa using hit
  | i :: ns, it, hit, x, hx => by
    simp only [follow] at hx
    cases hk : (K it.1)[i]? with
    | none => rw [hk] at hx; simp at hx
    | some k =>
      rw [hk] at hx
      have hmem : (k, it.2 ++ [i]) ∈ kidItems K it :=
        List.mem_of_getElem? (kidItems_getElem? K it i k hk)
      have hL := h.closed hit hmem
      have := BInv.complete h ns (k, it.2 ++ [i]) hL x hx
      simpa [List.append_assoc] using this

theorem BInv.final {K : N → List N} {w : N → Nat} {root : N} {L : List (N × List Nat)}
    (h : BInv K w root L L.length) :
    (∀ (x : N) (ns : List Nat), follow K ns root = some x ↔ (x, ns) ∈ L) ∧
      L.Pairwise (fun a b => a.2 ≠ b.2) := by
  refine ⟨fun x ns => ⟨fun hx => ?_, fun hx => ?_⟩, h.paths⟩
  · have hroot : (root, ([] : List Nat)) ∈ L := by
      have heq := h.eq
      rw [heq]
      exact List.mem_cons_self
    have := h.complete ns _ hroot x hx
    simpa using this
  · have := h.sound _ hx
    simpa using this

theorem follow_weight {K : N → List N} {w : N → Nat} (hw : Weigh K w) :
    ∀ (ns : List Nat) (n x : N), follow K ns n = some x → ns.length + w x ≤ w n
  | [], n, x, h => by cases h; simp
  | i :: ns, n, x, h => by
    simp only [follow] at h
    cases hk : (K n)[i]? with
    | none => rw [hk] at h; simp at h
    | some k =>
      rw [hk] at h
      have h1 := follow_weight hw ns k x h
      have h2 : w k + 1 ≤ w n := by
        have hm : w k ≤ ((K n).map w).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? hk))
        have := hw.kids n
        omega
      simp only [List.length_cons]
      omega

/-- The queue is no longer than the weight of the root. -/
theorem BInv.room {K : N → List N} {w : N → Nat} (hw : Weigh K w) {root : N}
    {L : List (N × List Nat)} {next : Nat} (h : BInv K w root L next) {it : N × List Nat}
    (hit : L[next]? = some it) : L.length + (kidItems K it).length ≤ w root := by
  have hnext : next < L.length := (List.getElem?_eq_some_iff.mp hit).1
  have hdrop : L.drop next = it :: L.drop (next + 1) := by
    rw [List.drop_eq_getElem_cons hnext]
    have : L[next] = it := (List.getElem?_eq_some_iff.mp hit).2
    rw [this]
  have h1 := h.size
  rw [hdrop] at h1
  simp only [List.map_cons, List.sum_cons] at h1
  have h2 := sum_ge_length ((L.drop (next + 1)).map (fun x => w x.1)) (by
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact hw.pos _)
  simp only [List.length_map, List.length_drop] at h2
  have h3 := hw.kidItems_length_le it
  omega

/-- A walk that is done has no more nodes than the weight of the root. -/
theorem BInv.final_length {K : N → List N} {w : N → Nat} {root : N}
    {L : List (N × List Nat)} (h : BInv K w root L L.length) : L.length ≤ w root := by
  have h1 := h.size
  simp only [List.drop_length, List.map_nil, List.sum_nil] at h1
  omega

/-- Children of earlier positions precede those of the current position. -/
def childStart (K : N → List N) (L : List (N × List Nat)) (i : Nat) : Nat :=
  1 + ((L.take i).flatMap (kidItems K)).length

theorem BInv.endStart {K : N → List N} {w : N → Nat} {root : N}
    {L : List (N × List Nat)} (h : BInv K w root L L.length) :
    childStart K L L.length = L.length := by
  have eq := congrArg List.length h.eq
  rw [List.length_cons] at eq
  unfold childStart
  omega

theorem BInv.block {K : N → List N} {w : N → Nat} {root : N}
    {L : List (N × List Nat)} (h : BInv K w root L L.length)
    {i : Nat} {it : N × List Nat} (hit : L[i]? = some it) :
    i < childStart K L i ∧
    childStart K L (i+1) = childStart K L i + (K it.1).length ∧
    ∀ j < (K it.1).length, L[childStart K L i + j]? = (kidItems K it)[j]? := by
  refine ⟨h.later i (List.getElem?_eq_some_iff.mp hit).choose,?_,?_⟩
  · unfold childStart
    rw [List.take_add_one,hit]
    simp [kidItems_length,Nat.add_assoc]
  · intro j hj
    have eq := h.eq
    rw [List.take_length] at eq
    have parts : L = L.take i ++ it :: L.drop (i+1) := by
      have hh := List.getElem?_eq_some_iff.mp hit
      conv_rhs => rw [← hh.choose_spec,← List.drop_eq_getElem_cons hh.choose,List.take_append_drop]
    conv_rhs at eq => rw [parts,List.flatMap_append,List.flatMap_cons]
    have start : childStart K L i = ((root,[]) :: (L.take i).flatMap (kidItems K)).length := by
      simp [childStart,Nat.add_comm]
    rw [start]
    conv_lhs => lhs; rw [eq,← List.cons_append]
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rwa [kidItems_length])]

end Lemma.Link.SC
