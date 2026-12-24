module
public import Proofs.Machine.Projection

/-! The reference cases of checked execution. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.eval Lemma.Ir.Execution
open Lemma.Link Lemma.Ir HeapSpec

def References (e : Expr) : Prop := e = .self ∨ ∃ n, forwardLimit e = some n

theorem reference_step {M : Type} {host : storage.Storage M}
    {m : Lemma.Ir.Execution.Machine} {state : M} {prior : List Event} {h dst : heap.Heap}
    {memo : outcome.Memo} {ctx : context.Ctx} {p : stacks.Pending} (s : stacks.PlaceStack)
    {np named : paths.NamedPaths} {keep : Bool} {π : Place} {r}
    {resume : M → List Event → Prop} (b : ReferenceSupply host m state prior h resume)
    (width : m.bits = Usize.numBits) (paid : Passed m prior)
    (valid : WfHeap ctx.program.exprs.nodes.val h)
    (room : h.cells.val.length + 2 ≤ Usize.max) {es : List Entry}
    (stored : Lists.MemoReads ctx.program.exprs.nodes.val h memo es)
    (operand : PlaceRep ctx.program.exprs.nodes.val h p.place π)
    (kind : References π.expr)
    (run : np.step ctx h memo p.place p.cursor keep = ok (r,named,dst)) :
    named = np ∧ ∃ result, r = .Ok result ∧
      Forwarded host m state prior s ctx h memo np p keep π.expr result dst resume := by
  obtain ⟨Φ,e⟩ := π
  obtain ⟨frame,expr⟩ := operand
  dsimp only at kind expr ⊢
  cases expr with
  | self node =>
    simp only [paths.NamedPaths.step,steps.step_with_reads,vec_index_ok node,bind_ok] at run
    obtain ⟨⟨step,out⟩,plain,eq⟩ := (bind_eq_ok ..).mp run
    cases ok_injective eq
    exact ⟨rfl,_,rfl,forwarded_self b width paid valid room (π := ⟨Φ,.self⟩)
      ⟨frame,.self node⟩ node plain⟩
  | «name» node label =>
    simp only [paths.NamedPaths.step,steps.step_with_reads,vec_index_ok node,bind_ok] at run
    obtain ⟨⟨step,out⟩,plain,eq⟩ := (bind_eq_ok ..).mp run
    cases ok_injective eq
    exact ⟨rfl,_,rfl,forwarded_name b width paid valid room stored node plain⟩
  | project node child label definitions ty =>
    simp only [paths.NamedPaths.step,steps.step_with_reads,vec_index_ok node,bind_ok] at run
    obtain ⟨⟨step,out⟩,plain,eq⟩ := (bind_eq_ok ..).mp run
    cases ok_injective eq
    exact ⟨rfl,_,rfl,forwarded_project b width paid valid room stored node plain⟩
  | binder node label =>
    simp only [paths.NamedPaths.step,steps.step_with_reads,vec_index_ok node,bind_ok,
      Std.bind_assoc,uncurry] at run
    obtain ⟨step,plain,eq⟩ := (bind_eq_ok ..).mp run
    cases ok_injective eq
    obtain ⟨buf,ret⟩ := b.reads
    refine ⟨rfl,_,rfl,forwarded_reads buf ret (limit := 1) rfl (buf.binder width paid plain) ?_⟩
    intro r next call
    simp [referenceCall,stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step,
        stacks.VisitBuffer.Blanket.visit,stacks.try_operation,
      vec_index_ok node,call,uncurry]
  | choose node d branches ty =>
    simp only [paths.NamedPaths.step,steps.step_with_reads,vec_index_ok node,bind_ok,
      Std.bind_assoc,uncurry] at run
    obtain ⟨step,plain,eq⟩ := (bind_eq_ok ..).mp run
    cases ok_injective eq
    obtain ⟨buf,ret⟩ := b.reads
    have length := s1_branches_length branches
    refine ⟨rfl,_,rfl,forwarded_reads buf ret ?_ (buf.choose width paid plain) ?_⟩
    · simp [forwardLimit,deref_val,length]
    · intro r next call
      simp [referenceCall,stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step,
        stacks.VisitBuffer.Blanket.visit,stacks.try_operation,
        vec_index_ok node,call,uncurry]
  | _ => simp [References,forwardLimit] at kind

end Lemma.Machine
