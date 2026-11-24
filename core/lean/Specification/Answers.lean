import Specification.ChangePoints
import Specification.Stability

/-! The answers of the functions, and what two of them share. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Specification

open answers programs planning sweeps

/-- An answer that the functions give for an accepted program and an accepted request: that of
`eval`, that of `sweep`, or that of a segment of `change_points`, for the instant where the segment
starts. -/
inductive Obtained (p : Program) (limits : Limits) : Request → Answer → Prop
  | eval {plan request answer} : planning.plan p limits = ok (.Accepted plan) →
      intake.intake plan request = ok .Accepted → evaluation.eval plan request = ok answer →
      Obtained p limits request answer
  | sweep {plan request answer} : planning.plan p limits = ok (.Accepted plan) →
      intake.intake plan request = ok .Accepted → sweeps.sweep plan request = ok answer →
      Obtained p limits request answer
  | segment {plan request upTo segments g} : planning.plan p limits = ok (.Accepted plan) →
      intake.intake plan request = ok .Accepted →
      sweeps.change_points plan request upTo = ok (.Segments segments) → g ∈ segments.val →
      Obtained p limits (atInstant request g.from) g.answer

/-- An entry reaches another by what entries read. -/
inductive ReadFrom (answer : Answer) : Nat → Nat → Prop
  | self {i} : ReadFrom answer i i
  | read {j k i : Nat} {e : Entry} {r : Read} : answer.entries.val[j]? = some e →
      r ∈ e.reads.val → r.entry.val = k → ReadFrom answer k i → ReadFrom answer j i

/-- Entries of two answers at the same place, with the same outcome and the same open and asked
keys. -/
structure SameEntry (A A' : Answer) (e e' : Entry) : Prop where
  place : SamePlace A.frames.val A'.frames.val e.place e'.place
  outcome : SameOut A.frames.val A'.frames.val (out e.analysis.outcome) (out e'.analysis.outcome)
  openKeys : SameKeys A.frames.val A'.frames.val (reading e.analysis).openKeys
    (reading e'.analysis).openKeys
  askedKeys : SameKeys A.frames.val A'.frames.val (reading e.analysis).askedKeys
    (reading e'.analysis).askedKeys

/-- The entry is swept, and at the index. -/
def SweptEntry (A : Answer) (n : Usize) (e : Entry) : Prop :=
  n ∈ A.outlets.val ∧ A.entries.val[n.val]? = some e

/-- Two answers have the same swept entries. -/
structure SameSwept (A A' : Answer) : Prop where
  left : ∀ n e, SweptEntry A n e → ∃ n' e', SweptEntry A' n' e' ∧ SameEntry A A' e e'
  right : ∀ n' e', SweptEntry A' n' e' → ∃ n e, SweptEntry A n e ∧ SameEntry A A' e e'

/-- Where a segment ends: where the next one starts, or the period ends. -/
def segmentEnd (segments : List Segment) (upTo : calendar.Date) (i : Nat) : calendar.Date :=
  match segments[i + 1]? with
  | some g => g.from
  | none => upTo

end Lemma.Specification
