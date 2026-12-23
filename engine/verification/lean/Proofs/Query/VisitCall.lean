module
public import Proofs.Machine.WorkStack

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open Lemma.eval HeapSpec

/-- A checked step keeps the stack unchanged and threads the host of the visit. -/
theorem visit_of_step {M : Type} {host : storage.Storage M}
    {state next : M} {stack : stacks.PlaceStack} {np cache : paths.NamedPaths}
    {ctx : context.Ctx} {h out : heap.Heap} {memo : outcome.Memo}
    {pending : stacks.Pending} {keep : Bool} {r : core.result.Result outcome.Stepped storage.Stop}
    (call : stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step host
      ⟨stack,state⟩ ctx h memo np pending keep = ok (r,⟨stack,next⟩,out,cache)) :
    stacks.VisitBuffer.Blanket.visit host state ctx h memo np pending keep = ok (r,next,out,cache) := by
  unfold stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step at call
  obtain ⟨⟨result,t,dst,paths⟩,run,eq⟩ := (bind_eq_ok ..).mp call
  cases ok_injective eq
  exact run

end Lemma.Ir.Execution
