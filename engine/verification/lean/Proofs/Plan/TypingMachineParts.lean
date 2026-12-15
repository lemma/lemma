module
public import Proofs.Plan.TypingMachineDefs

/-! The parts of a node (`node_parts`) against the invariants of `TypingMachineDefs.lean`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

/-- `node_parts` is `nodeParts`, when the parts fit a `Vec`. -/
theorem node_parts_spec' (n : ir.program.Node) (h : (nodeParts n).length ≤ Usize.max) :
    Spec' (plan.occurrences.node_parts n) (fun v => ids v = nodeParts n) := by
  obtain ⟨v, hv, hp⟩ := node_parts_ids n h
  exact Spec'.of_ok' hv hp

end Lemma.Link
