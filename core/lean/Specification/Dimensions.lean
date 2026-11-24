import Specification.Core

/-! The families of values (`CORE.md` 12, theorem 6). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Specification

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout

/-- The value is a measure of the family, or a range with an end that is one. -/
inductive HasFamily : Val → Usize → Prop
  | measure {q F owner} : HasFamily (.measure q F owner) F
  | lower {a b F} : HasFamily a F → HasFamily (.range a b) F
  | upper {a b F} : HasFamily b F → HasFamily (.range a b) F

/-- The terms that take measures of one family (6.3). -/
def TakesOneFamily : Term → Prop
  | .Primitive op _ => op ∈ [Operator.Add, .Subtract, .Less, .AtMost, .Greater, .AtLeast, .Is,
      .Round, .Floor, .Ceiling, .Range, .Member]
  | .Sized op _ _ => op ∈ [Operator.Add, .Subtract, .Round, .Floor, .Ceiling]
  | .Magnitude _ => True
  | .Each each => match each.operator with
    | .Sort _ => True
    | .Sum _ => True
    | _ => False
  | _ => False

/-- The measure values that the rule of an entry reads are of the family. -/
def ReadsFamily (answer : Answer) (e : Entry) (F : Usize) : Prop :=
  ∀ r ∈ e.reads.val, ∀ x v, answer.entries.val[r.entry.val]? = some x →
    out x.analysis.outcome = .value v → ∀ G, HasFamily v G → G = F

/-- The value is the other, or a ready element of it. -/
def IsOrHolds (v w : Val) : Prop := w = v ∨ ∃ es, v = .list es ∧ Thunk.ready w ∈ es

end Lemma.Specification
