import Specification.Trees
import Specification.WrittenAnalysis

/-! A tree that plans always runs, and its results are those of its meaning (`CORE.md` 12, guarantee 3). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Specification

/-- A tree that `number` writes down as a program that plans has a meaning, every accepted request has
one, and evaluation answers with the results of that meaning: for each result of the root definition,
in order, the analysis that is derived for it. -/
def TreesRun : Prop := ∀ t p rk limits plan request,
  ir.number.number t = ok (some p) → planning.plan p rk limits = ok (.Accepted plan) →
  evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩) →
  ∃ P σ D answer, TreeProgram t P ∧ WrittenRequest p request σ ∧ P.definitions[P.root]? = some D ∧
    evaluation.eval ⟨plan, request⟩ = ok answer ∧
    List.Forall₂ (fun (n : Usize) q => ∃ e a, answer.entries.val[n.val]? = some e ∧
      Meaning.Derives P σ (.term (Meaning.Instance.root P.root).frame q.body) a ∧
      WrittenAnalysis p request answer.frames.val (reading e.analysis) a) answer.outlets.val D.results

end Lemma.Specification
