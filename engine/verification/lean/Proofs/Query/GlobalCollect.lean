module
public import Proofs.Query.GlobalWalk
public import Proofs.Query.GlobalOwnChecked
public import Proofs.Query.GlobalEdgesChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure Globals
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry place flag record slot : Usize} {bound : Nat} {ps : List Place}
    {nodes : List ir.program.Node} {c : Ctx} {heap : eval.heap.Heap} {d l : Nat} {gw : GlobalWalk}

/-- Every local set and every incoming edge belongs to the final table.
    Parent marking changes the flags but preserves their one-to-one
    correspondence with visited instances. -/
theorem collection_inputs (V : WalkInv nodes c d l heap ps gw gw.insts.val.length)
    (limit : ps.length ≤ heapRoom + 1) {s : IdSet} {T : Place → Prop} (start : PlacesOf ps s T) :
    (∀ a ∈ gw.own.deref.val, ReadsOk ps a) ∧
    ∃ marks dst wanted,
      try_own_reads directIds (Lemma_irPlanTypingSlot _) gw.own.deref s () = ok (.Ok marks,dst,()) ∧
      ReadsOk ps dst ∧ want_parents gw.steps.deref marks.slice = ok wanted ∧
      (∀ e ∈ gw.steps.deref.val, ReadsOk ps e.2.2) ∧
      ∀ e ∈ gw.steps.deref.val, e.2.1.val < wanted.val.length := by
  have reads : ∀ a ∈ gw.own.deref.val, ReadsOk ps a := by
    rw [deref_val]
    intro a ha
    obtain ⟨j,hj⟩ := List.getElem?_of_mem ha
    obtain ⟨_,_,-,-,places⟩ := V.own j a hj
    exact ⟨_,places⟩
  refine ⟨reads,?_⟩
  obtain ⟨⟨r,dst,⟨⟩⟩,call,marks,eq,length,-,out⟩ :=
    spec_imp_exists (own_reads_spec limit gw.own.deref reads start)
  dsimp only at eq length out
  subst r
  rw [deref_val,V.done] at length
  have steps : ∀ e ∈ gw.steps.deref.val, e.1.val < marks.slice.val.length ∧
      e.2.1.val < marks.slice.val.length ∧ ReadsOk ps e.2.2 := by
    rw [deref_val]
    intro e he
    obtain ⟨_,_,_,_,_,h1,h2,-,-,-,h⟩ := V.sound e he
    rw [show marks.slice.val = marks.val from rfl,length]
    exact ⟨(List.getElem?_eq_some_iff.mp h1).1,(List.getElem?_eq_some_iff.mp h2).1,_,h⟩
  obtain ⟨wanted,mark,len,-⟩ := spec_imp_exists (want_parents_spec gw.steps.deref marks.slice
    (fun e he => ⟨(steps e he).1,(steps e he).2.1⟩))
  exact ⟨marks,dst,wanted,call,⟨_,out⟩,mark,fun e he => (steps e he).2.2,
    fun e he => by rw [len]; exact (steps e he).2.1⟩

end Lemma.Ir.Execution
