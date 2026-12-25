module
public import Proofs.Query.ConditionCollect
public import Proofs.Query.WorldPayment

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions

variable {M : Type} {m : Machine} {live : M → List Event → Prop} {prior : List Event}
  {h : heap.Heap} {answers : Answers} {target : Usize} {required : Key → Prop}
  {r : ResultKeys M} {direct : Result (core.result.Result query.machine.RequiredKeys storage.Stop × heap.Heap)}

/-- A denied write keeps its actual prefix. A successful call must
agree with the ordinary implementation on both the keys and the heap. -/
theorem Delivered.world {goal : query.machine.RequiredKeys → Prop}
    (result : Delivered m live prior h goal r)
    (paid : Passed m prior)
    (success : ∀ out, goal out → direct = ok (.Ok out,h)) :
    WorldEnded m live prior id direct r := by
  obtain ⟨eq,writes,fit,answer⟩ := result
  rcases answer with ⟨here,pass,out,call,post⟩ | ⟨call,stop⟩
  · apply WorldEnded.granted fit here pass
    rw [eq,call]
    exact success out post
  · exact WorldEnded.stopped paid fit stop call

/-- The selected guard IDs may differ. The common answers table determines
candidate order and the common predicate determines the filter. -/
theorem Delivered.agreement {expected : query.machine.RequiredKeys}
    (result : Delivered m live prior h
      (fun out => KeyFound required h out ∧ Ordered answers h target required out) r)
    (paid : Passed m prior)
    (ordered : Ordered answers h target required expected)
    (call : direct = ok (.Ok expected,h)) :
    WorldEnded m live prior id direct r := by
  refine result.world paid ?_
  intro out post
  rw [← ordered.unique post.2]
  exact call

end Lemma.Ir.Execution.Conditions
