module
public import Specification.Ir.ExpressionStorage
public import Specification.Ir.Answers

/-! A Boolean junction only records operands through the first decisive
value. If no value decides the result, the violation carries each source
once, in order of its first appearance among the operand violations. -/

@[expose] public section

namespace Lemma.Ir.Execution

/-- If one operand already contains the complete sequence of causes
without repetitions, the merge may return its cell without any requests. -/
def ReusableViolation (os : List Outcome) (ss : List Source) : Prop :=
  ss ≠ [] ∧ ss.Nodup ∧ os.flatMap Outcome.sources = ss

def junctionLength : Expr → Option Nat
  | .and xs | .or xs => some xs.length
  | _ => none

/-- Each read needs one place and one outcome. The distinct source count
is bounded by the initial heap size. The temporary source index starts
with sixteen slots and doubles only at half occupancy. The permanent
range shares a matching suffix or needs one contiguous run of IDs. -/
def JunctionLayout (bits : Nat) (E : List Entry) (work : Nat) : Prop :=
  ∀ e ∈ E, ∀ n, junctionLength e.place.expr = some n →
    n * 16 < 2 ^ (bits - 1) ∧ (work + 1) * 96 < 2 ^ (bits - 1) ∧
    max 65536 work * 8 < 2 ^ (bits - 1)

end Lemma.Ir.Execution
