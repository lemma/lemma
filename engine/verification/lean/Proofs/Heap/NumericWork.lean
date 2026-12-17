module
public import Proofs.Math.NumericTraversal
public import Proofs.Machine.IdStacks

/-! The numeric traversal stores its top element at the end of the active stack prefix. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Machine

namespace Lemma.Link.NumericStorage
open Ir.NumericGraph.Traversal

def taskWord (task : Nat × Bool) : Nat := 2 * task.1 + (if task.2 then 1 else 0)

structure WorkStack (limit : Nat) (w : Work) (stack : eval.stacks.IdStack) : Prop where
  room : IdStackOk stack limit
  order : (idsOf stack).map (fun i => i.val) = (w.map taskWord).reverse

variable {limit i : Nat} {phase : Bool} {w : Work} {stack : eval.stacks.IdStack}

theorem WorkStack.new (limit : Nat) :
    eval.stacks.IdStack.new ⦃ r => WorkStack limit [] r ⦄ := by
  refine spec_mono idstack_new ?_
  rintro r ⟨ids,top,items⟩
  exact ⟨by simp [IdStackOk,top,items],by simp [ids]⟩

theorem WorkStack.length (h : WorkStack limit w stack) : stack.top.val = w.length := by
  have eq := congrArg List.length h.order
  simpa [idsOf,Nat.min_eq_left h.room.1] using eq

theorem WorkStack.empty (h : WorkStack limit w stack) :
    eval.stacks.IdStack.is_empty stack ⦃ b => b = true ↔ w = [] ⦄ := by
  refine spec_mono (idstack_is_empty stack) ?_
  intro b eq
  simp [eq,h.length]

theorem WorkStack.push (h : WorkStack limit w stack) (lt : w.length < limit)
    (fits : limit < Usize.max) {word : Usize} (eq : word.val = taskWord (i,phase)) :
    eval.stacks.IdStack.push stack word ⦃ r => WorkStack limit ((i,phase) :: w) r ⦄ := by
  refine spec_mono (idstack_push stack limit word h.room (h.length ▸ lt) fits) ?_
  rintro r ⟨room,_,ids⟩
  exact ⟨room,by simp [ids,h.order,eq]⟩

theorem WorkStack.pop (h : WorkStack limit ((i,phase) :: w) stack) :
    eval.stacks.IdStack.pop stack ⦃ r => WorkStack limit w r.2 ∧
      r.1.val / 2 = i ∧ (r.1.val % 2 = 1 ↔ phase = true) ⦄ := by
  refine spec_mono (idstack_pop stack limit h.room (by simp [h.length])) ?_
  rintro r ⟨room,_,_,ids⟩
  have order := h.order
  rw [ids,List.map_append,List.map_singleton,List.map_cons,List.reverse_cons] at order
  obtain ⟨tail,word⟩ := List.append_inj order (by
    simp [idsOf,Nat.min_eq_left room.1]
    have len := congrArg List.length order
    simp [idsOf,Nat.min_eq_left room.1] at len
    omega)
  refine ⟨⟨room,tail⟩,?_⟩
  simp only [List.cons.injEq, and_true] at word
  rw [word]
  cases phase <;> simp [taskWord]; omega

end Lemma.Link.NumericStorage
