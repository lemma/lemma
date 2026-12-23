module
public import Proofs.Query.FoldChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.astep eval.query.table

abbrev OperatorAnswer := core.result.Result AResult Halt × heap.Heap × alloc.vec.Vec outcome.Place
abbrev OperatorReturn (M : Type) := core.result.Result AResult Halt × heap.Heap ×
    alloc.vec.Vec outcome.Place × M

/-- A step can enqueue additional missing operands. The result predicate
    sees the updated work list, including on an ordinary suspension. -/
def OperatorEnded {M : Type} (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (post : OperatorAnswer → Prop) (r : OperatorReturn M) : Prop :=
  StepEnded m live prior (fun t => post (t.1,t.2,r.2.2.1)) (r.1,r.2.1,r.2.2.2)

variable {M : Type} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {post : OperatorAnswer → Prop}
    {h : heap.Heap} {more : alloc.vec.Vec outcome.Place}

theorem OperatorEnded.prepend {r : OperatorReturn M} {xs : List Event}
    (result : OperatorEnded m live (prior ++ xs) post r)
    (cost : Addressable m.bits xs) (paid : Passed m prior) :
    OperatorEnded m live prior post r :=
  StepEnded.prepend result cost paid

theorem OperatorEnded.now {r : core.result.Result AResult Halt}
    (here : live state prior) (paid : Passed m prior) (answer : post (r,h,more)) :
    OperatorEnded m live prior post (r,h,more,state) :=
  ⟨[],by simp [Addressable],.inl ⟨by simpa,by simpa,answer⟩⟩

theorem OperatorEnded.refused {xs : List Event} {reason : storage.Stop}
    (cost : Addressable m.bits xs) (paid : Passed m prior)
    (stop : GrowthStop m (prior ++ xs) reason) :
    OperatorEnded m live prior post (.Err (.Stop reason),h,more,state) :=
  ⟨xs,cost,.inr ⟨reason,rfl,stop,stop.denied paid cost⟩⟩

end Lemma.Ir.Execution
