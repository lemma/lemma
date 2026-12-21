module
public import Specification.Link.Discovery
public import Proofs.ExecutionWrites

@[expose] public section

open Lemma.Ir.Execution

namespace Lemma.Link.DiscoveryWrite

theorem pending_append (xs ys : List DiscoveryWrite) :
    pendingCount (xs ++ ys) = pendingCount xs + pendingCount ys := by
  induction xs with
  | nil => simp [pendingCount]
  | cons h t ih => cases h <;> simp only [List.cons_append,pendingCount,ih]; omega

theorem pending_enqueue {α : Type} (depth ops : α → Nat) (scope : α → BinderRequest) (xs : List α)
    (rest : List DiscoveryWrite) :
    pendingCount (xs.map (fun x => enqueue (depth x) (ops x) (scope x)) ++ rest) =
      xs.length + pendingCount rest := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.cons_append,pendingCount,ih,List.length_cons]; omega

theorem pending_le (xs : List DiscoveryWrite) : pendingCount xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => cases x <;> simp only [pendingCount,List.length_cons] <;> omega

theorem slots_append (xs ys : List DiscoveryWrite) :
    slots (xs ++ ys) = slots xs ++ slots ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [slots,ih]

theorem counts_slots (xs : List DiscoveryWrite) :
    pendingCount (slots xs) = pendingCount xs ∧
    failureCount (slots xs) = failureCount xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih => cases x <;> simp [slots,pendingCount,failureCount,ih.1,ih.2]

theorem failure_append (xs ys : List DiscoveryWrite) :
    failureCount (xs ++ ys) = failureCount xs + failureCount ys := by
  induction xs with
  | nil => simp [failureCount]
  | cons x xs ih => cases x <;> simp [failureCount,ih]; omega

theorem failure_enqueue {α : Type} (depth ops : α → Nat) (scope : α → BinderRequest)
    (xs : List α) : failureCount (xs.map (fun x => enqueue (depth x) (ops x) (scope x))) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem events_append (s : DiscoveryStorage) (p f : Nat) (xs ys : List DiscoveryWrite) :
    events s p f (xs ++ ys) = events s p f xs ++
      events (s.after (events s p f xs)) (p + pendingCount xs) (f + failureCount xs) ys := by
  induction xs generalizing s p f with
  | nil => simp [events,pendingCount,failureCount,DiscoveryStorage.after]
  | cons x xs ih =>
    cases x <;> simp only [List.cons_append,events,ih,List.append_assoc,pendingCount,failureCount,DiscoveryStorage.after]
    · rw [show p + 1 + pendingCount xs = p + (pendingCount xs + 1) by omega]
    · rw [show f + 1 + failureCount xs = f + (failureCount xs + 1) by omega]

theorem layout {s : DiscoveryStorage} {bits p f : Nat} {xs : List DiscoveryWrite}
    (path : ∀ n ops scope, enqueue n ops scope ∈ xs → Addressable bits (scope.events s.binders) ∧ n * s.word < 2 ^ (bits - 1) ∧
      ops * (2 * s.word) < 2 ^ (bits - 1))
    (scratch : ∀ req, infer req ∈ xs → ∀ prior, Addressable bits (req s.inference.val prior))
    (queue : (p + pendingCount xs) * s.entry < 2 ^ (bits - 1))
    (foundRoom : (f + failureCount xs) * s.failure < 2 ^ (bits - 1)) :
    Addressable bits (events s p f xs) := by
  induction xs generalizing s p f with
  | nil => simp [events,Addressable]
  | cons x xs ih =>
    cases x with
    | enqueue n ops scope =>
      simp only [pendingCount,failureCount] at queue foundRoom
      rw [events]
      refine Addressable.append (Addressable.append ?_ (s.pending.push_layout ?_))
        (ih (fun depth nops req mem => path depth nops req (List.mem_cons_of_mem _ mem))
          (fun req mem => scratch req (List.mem_cons_of_mem _ mem)) ?_ foundRoom)
      · obtain ⟨binderRoom,depth,pairs⟩ := path n ops scope (by simp)
        apply Addressable.append
        · exact Addressable.append binderRoom (by unfold freshEvents; split <;> simp [Addressable,pairs])
        unfold freshEvents; split <;> simp [Addressable,depth]
      · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) queue
      · rwa [show p + 1 + pendingCount xs = p + (pendingCount xs + 1) by omega]
    | found =>
      simp only [pendingCount,failureCount] at queue foundRoom
      rw [events]
      refine Addressable.append (s.failures.push_layout ?_)
        (ih (fun depth nops req mem => path depth nops req (List.mem_cons_of_mem _ mem))
          (fun req mem => scratch req (List.mem_cons_of_mem _ mem)) queue ?_)
      · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) foundRoom
      · rwa [show f + 1 + failureCount xs = f + (failureCount xs + 1) by omega]
    | infer req =>
      rw [events]
      exact Addressable.append (scratch req List.mem_cons_self s.prior)
        (ih (fun depth nops req mem => path depth nops req (List.mem_cons_of_mem _ mem))
          (fun req mem => scratch req (List.mem_cons_of_mem _ mem)) queue foundRoom)

end Lemma.Link.DiscoveryWrite
