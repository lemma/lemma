module
public import Proofs.Query.PatternIndex

@[expose] public section

namespace Lemma.Ir.PatternWitness.Work

variable [DecidableEq Place]

def slots (seen : Finset Place) (rows : Rows) := ∑ x ∈ seen, (rows x).length

theorem link_slots (seen : Finset Place) (rows : Rows) (x y : Place) :
    slots seen (link y rows x) ≤ slots seen rows + 1 := by
  have eq : ∀ a, (link y rows x a).length =
      (rows a).length + if a = x then 1 else 0 := by
    intro a
    by_cases h : a = x <;> simp [link,h]
  simp only [slots,eq,Finset.sum_add_distrib,Finset.sum_ite_eq']
  split <;> omega

theorem register_slots (seen : Finset Place) (rows : Rows)
    (needs : Place → Option (List Place)) (y : Place) :
    slots seen (register needs rows y) ≤ slots seen rows + (edges (needs y)).length := by
  unfold register
  induction edges (needs y) generalizing rows with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,List.length_cons]
    have := link_slots seen rows x y
    specialize ih (link y rows x)
    omega

def edgeCount (needs : Place → Option (List Place)) (places : List Place) :=
  (places.flatMap fun y => edges (needs y)).length

theorem index_slots (needs : Place → Option (List Place)) (places : List Place)
    (seen : Finset Place) :
    slots seen (reverseIndex needs places) ≤ edgeCount needs places := by
  have aux : ∀ (ps : List Place) (rows : Rows),
      slots seen (ps.foldl (register needs) rows) ≤ slots seen rows + edgeCount needs ps := by
    intro ps
    induction ps with
    | nil => simp [edgeCount]
    | cons y ys ih =>
      intro rows
      rw [List.foldl_cons]
      apply (ih _).trans
      have := register_slots seen rows needs y
      simp only [edgeCount,List.flatMap_cons,List.length_append]
      omega
  simpa [slots,reverseIndex] using aux places (fun _ => [])

variable {slack : Place → Nat} {needs : Place → Option (List Place)} {places done : List Place} {q : Queue}

theorem Valid.capacity (valid : Valid needs slack places done q) :
    (q.waiting ++ done).Nodup ∧ (q.waiting ++ done).length ≤ places.length := by
  have unique : (q.waiting ++ done).Nodup := by
    apply List.nodup_iff_count_le_one.mpr
    intro y
    rw [List.count_append,valid.issued]
    split <;> omega
  refine ⟨unique,unique.length_le_of_subset ?_⟩
  intro y mem
  have pos := List.count_pos_iff.mpr mem
  rw [List.count_append,valid.issued,valid.counts] at pos
  by_contra absent
  simp [absent] at pos

def notifications (users : Rows) : Nat → Queue → Nat
  | 0, _ => 0
  | _ + 1, ⟨_,[]⟩ => 0
  | n + 1, ⟨left,x :: xs⟩ =>
    (users x).length + notifications users n ((users x).foldl Queue.notify ⟨left,xs⟩)

/-- The counter scan consumes only edges from rows that were not yet
discharged. A cycle that never fires costs no notifications. -/
theorem notifications_eq {users : Rows} (index : Indexed needs users places)
    (fuel : Nat) (valid : Valid needs slack places done q) :
    slots done.toFinset users + notifications users fuel q =
      slots (drain users fuel q done).toFinset users := by
  induction fuel generalizing done q with
  | zero => simp [notifications,drain]
  | succ n ih =>
    rcases q with ⟨left,_|⟨x,xs⟩⟩
    · simp [notifications,drain]
    · rw [notifications,drain,← ih (valid.advance index)]
      have fresh : x ∉ done.toFinset := by simpa using valid.next.2.1
      rw [List.toFinset_cons,slots,slots,Finset.sum_insert fresh]
      omega

theorem notifications_bound (slack : Place → Nat) (needs : Place → Option (List Place))
    (unique : places.Nodup) :
    notifications (reverseIndex needs places) places.length (start needs slack places) ≤
      edgeCount needs places := by
  have eq := notifications_eq (indexed needs unique) places.length (initial (slack := slack) unique)
  rw [show slots ([] : List Place).toFinset (reverseIndex needs places) = 0 by simp [slots],
    zero_add] at eq
  exact eq.le.trans (index_slots _ _ _)

end Lemma.Ir.PatternWitness.Work
