module
public import Proofs.F1.ApplicationStorage
public import Proofs.ExecutionArithmeticBounds

/-! Exact operators can return numbers and truth values. A failed
rounding can additionally carry the rejected numeric step. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open Lemma.eval

theorem exact_step_arity (op : ir.syntax.Op) (n : Usize) :
    steps.exact_step op n = ok (arithmeticArity op.toIr n.val) := by
  have one : n = 1#usize ↔ n.val = 1 := ⟨fun h => h ▸ rfl,fun h => HeapSpec.usize_ext h⟩
  have two : n = 2#usize ↔ n.val = 2 := ⟨fun h => h ▸ rfl,fun h => HeapSpec.usize_ext h⟩
  cases op <;> simp [steps.exact_step,arithmeticArity,ir.syntax.Op.toIr,one,two]
  all_goals first | apply Bool.eq_iff_iff.mpr; simp | split <;> simp_all
  all_goals apply Bool.eq_iff_iff.mpr; simp_all

def NonText (v : Value) := ∀ words, v ≠ .text words

def ArithmeticShape (op : Op) : Option Res → Prop
  | some (.ok v) => NonText v
  | some (.error .divisionByZero) | some (.error .beyondExact) => op ≠ .not
  | some (.error (.stepNotPositive v)) => op ≠ .not ∧ NonText v
  | some (.error _) => False
  | none => True

theorem arithmetic_shape {op : Op} {n : Nat} (active : arithmeticArity op n)
    (δ : Precision) (xs : List Value) : ArithmeticShape op (Op.apply δ op xs) := by
  unfold Op.apply
  split
  all_goals first
    | contradiction
    | simp [arithmeticArity] at active
      done
    | simp only [stepped,divided,Ir.exact,make]
      split_ifs <;> simp [ArithmeticShape,NonText]
    | simp [ArithmeticShape,NonText,make]; done
    | split_ifs <;> simp [ArithmeticShape,NonText]

theorem NonText.scalar {a : primitives.Operand} (v : NonText a.toValue) :
    ∀ words, a.sc ≠ .Text words := by
  rintro words eq
  exact v (words.val.map (·.val)) (by simp [primitives.Operand.toValue,eq,primitives.Sc.toIr,make])

end Lemma.Ir.Execution
