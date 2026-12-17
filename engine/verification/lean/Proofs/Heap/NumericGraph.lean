module
public import Proofs.Math.NumericGraph
public import Proofs.F1.Operands

/-! Reading numeric graph leaves from the extracted evaluator heap. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.NumericGraph

namespace Lemma.Link.F1

/-- After any compatible heap extension the extracted reader still yields a
leaf with the original kind and magnitude, independently of other graph nodes. -/
theorem numeric_operand {nodes : List ir.program.Node} {h : eval.heap.Heap}
    {id : Usize} {v : Value} {e : Elem} {k : Kind}
    (stored : ValueRep nodes h id.val v) (typed : v.OfElem e) (numeric : e.kind? = some k) :
    ∃ n r, leaf v = some (k,n) ∧ v.magnitude = some r ∧
      (∀ vs, n.eval vs = some r) ∧
      ∀ w, HeapExtends h w → CellsSmall w →
        ∃ o, eval.cells.operand_of w id = ok (some o) ∧ OperandOf v o ∧
          operandLeaf o.view = some (k,n) := by
  obtain ⟨n,r,key,mag,meaning⟩ := leaf_agrees typed numeric
  refine ⟨n,r,key,mag,meaning,?_⟩
  intro w ext small
  obtain ⟨a,call,rep⟩ := spec_imp_exists
    (operand_of_spec small (HeapSpec.heapExtends_value ext stored) (v := id))
  obtain ⟨p,hp,read⟩ := Option.bind_eq_some_iff.mp key
  rw [hp] at rep
  obtain ⟨o,rfl,good⟩ := rep
  have ⟨q,hq,_,viewEq,_⟩ := good
  cases Option.some.inj (hq.symm.trans hp)
  exact ⟨o,call,good,by rwa [viewEq]⟩

end Lemma.Link.F1
