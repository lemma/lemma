module
public import Proofs.Reasons.LengthsFlagLoop0
public import Proofs.Reasons.LengthsFlagLoop1

/-! `FlagLengths`: `reachable` holds exactly where the walk of the names reaches the path, where the
evidence of the root fits the root expression. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

theorem flagLengths_proof : FlagLengths := by
  intro rp ra P A d dl nodes j e0 ej ns a0 hinp hd hfit hsz hroot hpth
  obtain ⟨ch, hT⟩ := walkedPath_trail rp nodes.val e0 hroot j.val ej ns hpth
  obtain ⟨chain, hchain, hv⟩ := reachable_loop0_spec rp e0 nodes j ej ns ch hT
  obtain ⟨b, hb, hiff⟩ := reachable_loop1_spec rp ra P A hinp d dl hd nodes e0 a0 hfit hsz j.val ej
    ns ch hT chain hv
  refine ⟨b, ?_, hiff⟩
  unfold plan.lengths_reasons.reachable
  rw [hchain]
  simp only [bind_ok]
  exact hb

end Lemma.Link
