import Specification.Core

/-! What an explanation is (`CORE.md` 10.1; 12, theorem 5). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Specification.Explanation

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout

/-- A scope and an origin have at most one frame. -/
def Once (frames : List Frame) : Prop := ∀ (i j : Nat) f g, frames[i]? = some f →
  frames[j]? = some g → f.scope = g.scope → f.origin = g.origin → i = j

/-- The lists of analyses have no more elements than a list of a program can have. -/
def ListsWithin (α : Analyses) : Prop :=
  ∀ pl es, (α pl).outcome = .value (.list es) → es.length ≤ Usize.max

/-- An entry that another demands. -/
def Demands (answer : Answer) (i j : Nat) : Prop :=
  ∃ e, answer.entries.val[i]? = some e ∧ ∃ r ∈ e.reads.val, r.demanded = true ∧ r.entry.val = j

/-- The explanation of an entry: what is demanded by it, and by what it demands. -/
inductive Demanded (answer : Answer) (i : Nat) : Nat → Prop
  | self : Demanded answer i i
  | step {j k} : Demanded answer i j → Demands answer j k → Demanded answer i k

/-- What the rules give for the explanation of an entry, from any analyses. -/
def Explains (p : Program) (request : Request) (answer : Answer) (β : Analyses) (i : Nat) : Prop :=
  ∀ j e node, Demanded answer i j → answer.entries.val[j]? = some e →
    p.terms.val[e.place.term.val]? = some node →
    ∃ reads, Rule p request answer.frames.val β e.place (β e.place) reads node.term

end Lemma.Specification.Explanation
