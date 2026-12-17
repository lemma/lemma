module
public import Proofs.Steps.StepChoose
public import Proofs.Steps.GrowBase

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- **`choose` interns nothing.** -/
theorem stepGrow_choose : StepRefinesGrow.choose := by
  rintro ctx heap c L memo es place π henv hπ hfam - - - s heap' hstep S -
  obtain ⟨Φ, e⟩ := π
  obtain ⟨hfr, hex⟩ := hπ
  cases e with
  | choose dx bx ty =>
    cases hex with
    | @choose _ dd bs t _ _ _ hn hd hb ht =>
      unfold eval.steps.step eval.steps.step_with_reads at hstep
      rw [s1_node_index ctx place _ hn] at hstep
      simp only [bind_ok] at hstep
      obtain ⟨s0, -, h2⟩ := s1_bind_ok_inv hstep
      have h' := s1_ok_inj h2
      injection h' with _ h3
      rw [← h3]
      exact grow_refl _ _ _
  | _ => exact absurd hfam (by simp [Fam.choose])

end Lemma.Link
