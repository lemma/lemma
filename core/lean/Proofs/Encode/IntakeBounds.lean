module
public import Proofs.Encode.IntakeFinal

/-! The parts of a node outside the bodies of list operators: they are parts of the node, and as
many as the operands of the expression it stands for allow. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

theorem partsOutside_sub (n : ir.program.Node) : ∀ j ∈ partsOutside n, j ∈ nodeParts n := by
  cases n
  case Given l fb => cases fb <;> simp [partsOutside, nodeParts]
  all_goals simp [partsOutside, nodeParts]

theorem partsBelow_of_wf {nodes : List ir.program.Node} (h : WfExprs nodes) :
    TableSpec.PartsBelow nodes :=
  fun i n hn j hj => h.1 i n hn j (partsOutside_sub n j hj)

theorem parts_length_le (e : Expr) : e.parts.length ≤ 1 + 2 * e.operandCount := by
  cases e <;> simp [Expr.parts, Expr.operandCount, List.length_flatMap]
  all_goals omega

theorem partsOutside_length_le {nodes : List ir.program.Node} {i : Nat} {e : Expr} {n : ir.program.Node}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some n) :
    (partsOutside n).length ≤ 1 + 2 * e.operandCount := by
  obtain ⟨n', hn', hnone, hsome⟩ := exprRep_partsOutside h
  rw [hn] at hn'
  obtain rfl := Option.some.inj hn'
  cases hb : e.bodyOp? with
  | none =>
    have := (hnone hb).length_eq
    have h2 := parts_length_le e
    omega
  | some lb =>
    obtain ⟨l, b⟩ := lb
    obtain ⟨j, hj, _⟩ := hsome l b hb
    rw [hj]; simp

end Lemma.Link.Encode
