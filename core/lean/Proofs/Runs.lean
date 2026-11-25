import Proofs.Trees
import Proofs.TreesWhole
import Proofs.WrittenAnalysis
import Proofs.WrittenRequests
import Specification.Trees

/-! A tree that plans always runs. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open Specification

theorem trees_run : TreesRun := by
  intro t p rk limits plan sent request ht h hi
  have hw : Whole t := by
    rcases number_answers t with ⟨hw, -⟩ | ⟨-, hn⟩
    · exact hw
    · rw [ht] at hn
      simp at hn
  obtain ⟨P, hP⟩ := whole_means t hw
  obtain ⟨-, -, hp, -, -⟩ := plan_accepts h
  have hsized : p.terms.val.length ≤ planning.sizes.SIZE.val := by
    simpa [planning.sizes.SIZE] using hp.size.terms
  have hwritten := number_writes t p P ht hP hsized
  obtain ⟨σ, hσ⟩ := request_means p rk limits plan sent request h hi
  obtain ⟨answer, ha, hanswer, -⟩ := eval_law p rk limits plan sent request h hi
  obtain ⟨d, hd⟩ : ∃ d, p.definitions.val[p.root.val]? = some d := by
    obtain ⟨⟨_, _, _, hlt, -⟩, -⟩ := premises_root (eval_answer h hi ha).premises
    exact ⟨_, List.getElem?_eq_getElem hlt⟩
  obtain ⟨D, hD, -⟩ := written_definition hwritten hd
  rw [hwritten.root] at hD
  exact ⟨P, σ, D, answer, hP, hσ, hD, ha,
    results_mean p rk limits plan sent request answer P σ D h hi ha hwritten hσ hD⟩

end Lemma.Proofs
