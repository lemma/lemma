module
public import Proofs.Plan.RoomCount

/-! The largest arity stored by the planner. A count that saturates at the
machine maximum is greater than every bound the planner can admit. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.PlanRoom

theorem parts_count_spec (node : ir.program.Node) :
    plan.room.parts_count node ⦃ r => ∀ n, 2 ≤ n → n ≤ stepRoom →
      (r.val ≤ n ↔ (nodeParts node).length ≤ n) ⦄ := by
  have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  cases node <;> simp only [plan.room.parts_count, eval.machine.listed_parts, bind_ok]
  case Choose d bs t =>
    step as ⟨half, hh⟩
    have halfval : half.val = Usize.max / 2 := by scalar_tac
    by_cases small : alloc.vec.Vec.len bs < half
    · have hlt : bs.val.length < half.val := small
      simp only [small, ↓reduceIte]
      step as ⟨twice, ht⟩
      step as ⟨total, hs⟩
      simp [nodeParts] at ht ⊢
      omega
    · have hlarge : half.val ≤ bs.val.length := le_of_not_gt small
      simp only [small, ↓reduceIte, spec_ok]
      intro n two room
      simp [nodeParts]
      omega
  case Lookup t ks =>
    by_cases small : alloc.vec.Vec.len ks < core.num.Usize.MAX
    · simp only [small, ↓reduceIte]
      step as ⟨total, hs⟩
      simp [nodeParts, ids] at hs ⊢
      omega
    · have hlarge : Usize.max ≤ ks.val.length := le_of_not_gt small
      simp only [small, ↓reduceIte, spec_ok]
      intro n two room
      simp [nodeParts, ids]
      omega
  case Given l fb =>
    cases fb <;> refine spec_mono (larger_spec _ _) ?_ <;> intro r hr n two room <;>
      rw [hr] <;> simp [nodeParts, two]; omega
  all_goals
    refine spec_mono (larger_spec _ _) ?_
    intro r hr n two room
    rw [hr]
    simp [nodeParts, ids, two, show 1 ≤ n by omega]

end Lemma.Link.PlanRoom
