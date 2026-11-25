import Specification.Stability
import Specification.Sweeps

/-! The answers of the functions, and what two of them share. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Specification

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout

/-- An answer that the functions give for an accepted program and a request as it is accepted: that of
`eval`, or that of `sweep`. -/
inductive Obtained (p : Program) (limits : Limits) : Request → Answer → Prop
  | eval {rk plan sent request answer} : planning.plan p rk limits = ok (.Accepted plan) →
      evaluation.intake.intake plan sent = ok (.Accepted ⟨plan, request⟩) → evaluation.eval ⟨plan, request⟩ = ok answer →
      Obtained p limits request answer
  | sweep {rk plan sent request answer} : planning.plan p rk limits = ok (.Accepted plan) →
      evaluation.intake.intake plan sent = ok (.Accepted ⟨plan, request⟩) → evaluation.sweep.sweep ⟨plan, request⟩ = ok answer →
      Obtained p limits request answer

/-- An entry reaches another by what entries read. -/
inductive ReadFrom (answer : Answer) : Nat → Nat → Prop
  | self {i} : ReadFrom answer i i
  | read {j k i : Nat} {e : Entry} {r : Usize} : answer.entries.val[j]? = some e →
      r ∈ e.reads.val → r.val = k → ReadFrom answer k i → ReadFrom answer j i

/-- Entries of two answers at the same place, with the same outcome. -/
structure SameEntry (A A' : Answer) (e e' : Entry) : Prop where
  place : SamePlace A.frames.val A'.frames.val e.place e'.place
  outcome : SameOut A.frames.val A'.frames.val (out e.outcome) (out e'.outcome)

/-- The entry is swept, and at the index. -/
def SweptEntry (A : Answer) (n : Usize) (e : Entry) : Prop :=
  n ∈ A.outlets.val ∧ A.entries.val[n.val]? = some e

/-- Two answers have the same swept entries. -/
structure SameSwept (A A' : Answer) : Prop where
  left : ∀ n e, SweptEntry A n e → ∃ n' e', SweptEntry A' n' e' ∧ SameEntry A A' e e'
  right : ∀ n' e', SweptEntry A' n' e' → ∃ n e, SweptEntry A n e ∧ SameEntry A A' e e'

end Lemma.Specification
