import Specification.Answers

/-! What an explanation is (`CORE.md` 10.1; 12, theorem 5). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Specification.Explanation

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout

/-- A scope and an origin have at most one frame. -/
def Once (frames : List Frame) : Prop := ∀ (i j : Nat) f g, frames[i]? = some f →
  frames[j]? = some g → f.scope = g.scope → f.origin = g.origin → i = j

/-- The lists of analyses have no more elements than a list of a program can have. -/
def ListsWithin (α : Analyses) : Prop :=
  ∀ pl es, α pl = .value (.list es) → es.length ≤ Usize.max

/-- What the rules give for the explanation of an entry, from any analyses: for the entry, and for what
is read for it. -/
def Explains (p : Program) (request : Request) (answer : Answer) (β : Analyses) (i : Nat) : Prop :=
  ∀ j e node, ReadFrom answer i j → answer.entries.val[j]? = some e →
    p.terms.val[e.place.term.val]? = some node →
    ∃ reads, Rule p request answer.frames.val β e.place (β e.place) reads node.term

end Lemma.Specification.Explanation
