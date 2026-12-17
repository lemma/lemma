module
public import Proofs.Heap.ExactOperand
public import Proofs.Primitives.ApplyRoot

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.ExactHeap

/-- An irrational root returned by the evaluator survives the write and a
later read of the operand, even after unrelated heap growth. -/
theorem apply_root_roundtrip {a : math.rationals.Rational} (ha : Rational.Valid a)
    {ops : Slice primitives.Operand} {dim : alloc.vec.Vec (Usize × I64)}
    (input : ops.val = [⟨.Num a,dim⟩]) (irr : Irrational (Real.sqrt (Rational.toQ a)))
    {nodes : List ir.program.Node} {h : eval.heap.Heap}
    (hw : WfHeap nodes h) (room : h.cells.val.length + 5 ≤ Usize.max) :
    ∃ o i w, primitives.apply .Sqrt ops = ok (.Done o) ∧
      o.toValue = .radical (.single (Rational.toQ a) (.root _)) 0 ∧
      eval.cells.value_of_operand h o = ok (i,w) ∧ Lists.Grew nodes h w 4 ∧
      ∀ f, HeapExtends w f → eval.cells.operand_of f i = ok (some o) := by
  have hn : ¬ Rational.toQ a < 0 := by
    intro neg
    have hr := Real.sqrt_eq_zero_of_nonpos (show (Rational.toQ a : ℝ) ≤ 0 by exact_mod_cast neg.le)
    simp [hr] at irr
  obtain ⟨r, hr, rep⟩ := spec_imp_exists (apply_root ha input)
  change ¬ ∃ k : ℚ, (k : ℝ) = Real.sqrt (Rational.toQ a) at irr
  rw [Ir.squareRoot, ite_eq_right hn, dite_eq_right irr] at rep
  cases r with
  | Done o =>
    obtain ⟨valid,eq⟩ := rep
    refine ⟨o,?_⟩
    suffices ∃ i w, eval.cells.value_of_operand h o = ok (i,w) ∧ Lists.Grew nodes h w 4 ∧
        ∀ f, HeapExtends w f → eval.cells.operand_of f i = ok (some o) by
      obtain ⟨i,w,rest⟩ := this
      exact ⟨i,w,hr,eq.symm,rest⟩
    obtain ⟨sc,ds⟩ := o
    cases sc <;> simp [primitives.Operand.toValue, primitives.Sc.toIr, Ir.make] at eq
    case Num => split at eq <;> contradiction
    case Radical x =>
      have empty : ds.val = [] := (dimOf_eq_zero_iff valid.2.1).mp eq.2.2.symm
      obtain ⟨vc,vk,vd,hd⟩ := valid.1
      exact quadratic_operand
        (show Quadratic.Rep x (x.decode (Rational.toQ x.radicand)) from
          ⟨vd,hd,rfl,vc,rfl,vk,rfl⟩) ds (by simp [empty]) hw room
  | _ => contradiction

end Lemma.Link.ExactHeap
