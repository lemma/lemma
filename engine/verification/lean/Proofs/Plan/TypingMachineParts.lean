module
public import Proofs.Plan.TypingMachineDefs
public import Proofs.Plan.OccParts

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

/-- The type checker keeps only the arity in a frame. -/
theorem frame_arity (n : ir.program.Node) (h : (nodeParts n).length ≤ Usize.max) :
    Spec' (plan.occurrences.part_len n) (fun count => count.val = (nodeParts n).length) := by
  obtain ⟨v, hv, hp⟩ := operand_view n h
  exact Spec'.of_ok' hv (by rw [← hp, ids, List.length_map, alloc.vec.Vec.len_val])

end Lemma.Link
