module
public import Proofs.Machine.History

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.PlanRoom

def SlotTrace (count : Usize) (slots : alloc.vec.Vec Usize) : Prop :=
  Lemma.Machine.History (eval.storage.clear_slots_loop.body count)
    (fun s _ => s.val.length ≤ count.val ∧ s.val = List.replicate s.val.length 0#usize)
    (alloc.vec.Vec.new Usize) slots

theorem clear_slots (count : Usize) :
    eval.storage.clear_slots (alloc.vec.Vec.new Usize) count ⦃ slots =>
      SlotTrace count slots ∧ slots.val = List.replicate count.val 0#usize ⦄ := by
  unfold eval.storage.clear_slots eval.storage.clear_slots_loop SlotTrace
  apply QueryWorld.invariantHistory
    (post := fun s : alloc.vec.Vec Usize => s.val = List.replicate count.val 0#usize) (measure := fun s : alloc.vec.Vec Usize => count.val - s.val.length)
    (inv := fun s => s.val.length ≤ count.val ∧ s.val = List.replicate s.val.length 0#usize)
  · rintro slots ⟨le,zeros⟩
    unfold eval.storage.clear_slots_loop.body
    by_cases active : alloc.vec.Vec.len slots < count
    · have lt : slots.val.length < count.val := by clear zeros; scalar_tac
      simp only [active, ite_true]
      step with alloc.vec.Vec.push_spec slots 0#usize (by clear zeros; scalar_tac) as ⟨more, hm⟩
      rw [hm,List.length_append,List.length_singleton,List.replicate_succ']
      exact ⟨by omega, congrArg (· ++ [0#usize]) zeros, by omega⟩
    · have eq : slots.val.length = count.val := by clear zeros; scalar_tac
      simp only [active, ite_false, spec_ok]
      exact eq ▸ zeros
  · simp

end Lemma.Link.PlanRoom
