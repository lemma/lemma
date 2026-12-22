module
public import Specification.Ir.ChunkStorage
public import Specification.Ir.EvalStorage

/-! Space needed for interning scalar literals. -/
@[expose] public section

namespace Lemma.Ir.Execution

/-- A rational may need two 32,768-bit magnitudes. Text takes one
32-bit word per code point. A Boolean has no separate payload. -/
def literalWords : Expr → Option Nat
  | .boolean _ => some 0
  | .number _ => some 2048
  | .text t => some t.length
  | _ => none

/-- Sufficient layouts for the extra cell, its index and the payload of
each literal reached by the answer. Other expressions impose no condition. -/
def LiteralLayout (bits : Nat) (E : List Entry) (work : Nat) : Prop :=
  ∀ e ∈ E, ∀ n, literalWords e.place.expr = some n →
    (work + 1) * 96 < 2 ^ (bits - 1) ∧ max 65536 n * 4 < 2 ^ (bits - 1)

end Lemma.Ir.Execution
