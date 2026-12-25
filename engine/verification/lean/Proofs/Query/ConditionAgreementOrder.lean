module
public import Proofs.Query.ConditionFinite

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions plan.occurrences.Direct.Insts

/-- Both collectors insert the target's row first, scan the other memo
rows, then filter the same vector without reordering identifiers. -/
def Ordered (answers : Answers) (h : heap.Heap) (target : Usize)
    (required : Key → Prop) : query.machine.RequiredKeys → Prop
  | .All => required []
  | .Keys out => ¬ required [] ∧ ∃ v : Indices,
      answers.candidates Lemma_irEvalTableIndexBuffer target () = ok (.Ok v,()) ∧
        out.val = v.val.filter (keep h required)

theorem Ordered.unique {answers : Answers} {h : heap.Heap} {target : Usize}
    {required : Key → Prop} {x y : query.machine.RequiredKeys}
    (left : Ordered answers h target required x) (right : Ordered answers h target required y) :
    x = y := by
  cases x <;> cases y
  · rfl
  · exact (right.1 left).elim
  · exact (left.1 right).elim
  · obtain ⟨_,v,call,eq⟩ := left
    obtain ⟨_,w,run,same⟩ := right
    rw [call] at run
    cases ok_injective run
    exact congrArg query.machine.RequiredKeys.Keys (alloc.vec.Vec.ext _ _ (eq.trans same.symm))

end Lemma.Ir.Execution.Conditions
