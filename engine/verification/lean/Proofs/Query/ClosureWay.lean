module
public import Proofs.Query.ClosureReads
public import Proofs.Query.ClosurePush

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family Lemma.Size

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize}
    {bound : Nat} {nodes : List ir.program.Node} {c : Ctx}
    {π : Place} {pi : eval.outcome.Place}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {C : Caps} {ctx : context.Ctx} {S : Start} {P fee : Nat} {rt : Rate}

open WorldStorage

variable {mach : query.machine.Machine} {i : Usize}
open plan.occurrences.Direct.Insts
open CloseLoop

theorem meet_followed : Post (directMeet mach W heap i) (fun r => r.2.1.followed = mach.followed) := by
  rw [meet_eq]
  refine post_bind (post_true _) ?_
  rintro ⟨r,t,g⟩ -
  dsimp only
  refine post_branch (fun f hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr rfl)
  cases f
  · exact post_ok.mpr rfl
  refine post_bind (post_true _) ?_
  rintro ⟨added,dst⟩ -
  cases added
  · exact post_ok.mpr rfl
  exact post_bind (post_true _) fun _ _ => post_ok.mpr rfl

theorem reads_followed {reads : IdSet} :
    Post (directVisitReads mach W heap reads) (fun r => r.2.1.followed = mach.followed) := by
  unfold directVisitReads
  apply drop_post
  unfold query.machine.Machine.try_visit_reads query.machine.Machine.try_visit_reads_loop
  refine post_loop (fun x => x.1.followed = mach.followed) rfl ?_
  rintro ⟨t,w,g,⟨⟩,j⟩ eq
  dsimp only at eq ⊢
  unfold query.machine.Machine.try_visit_reads_loop.body
  simp only [direct_meet,Std.bind_assoc,uncurry,bind_ok]
  split
  swap
  · exact post_ok.mpr eq
  refine post_bind (post_true _) fun _ _ => post_bind meet_followed ?_
  rintro ⟨r,t1,w1,g1⟩ same
  dsimp only at same ⊢
  refine post_branch (fun f hr => ?_) (fun e hr => ?_) <;> subst hr
  · exact post_bind (post_true _) fun _ _ => post_ok.mpr (same.trans eq)
  · exact post_residual (post_ok.mpr (same.trans eq))

/-- The queued ways are paid for by distinct entries in the followed set. -/
structure Queued (n : Nat) (mach : query.machine.Machine) (stack : alloc.vec.Vec Usize) : Prop where
  seen : ∃ fs, FolRep mach.followed fs ∧ ∀ a ∈ fs, a < n
  size : stack.val.length ≤ mach.followed.entries.val.length
  below : ∀ a ∈ stack.val.map (·.val), a < n

theorem push_queued {n : Nat} {ways : IdSet} {stack : alloc.vec.Vec Usize} {ys : List Nat}
    (q : Queued n mach stack) (ids : IdSetRep ways ys) (small : ∀ a ∈ ys, a < n)
    (room : n ≤ heapRoom + 1) :
    mach.try_push_ways QueryTable.directIds ways stack () ⦃ r =>
      r.1 = .Ok () ∧ Queued n r.2.1 r.2.2.1 ∧
        r.2.2.1.val.length + mach.followed.entries.val.length =
        stack.val.length + r.2.1.followed.entries.val.length ∧
        mach.followed.entries.val.length ≤ r.2.1.followed.entries.val.length ⦄ := by
  obtain ⟨fs,seen,old⟩ := q.seen
  have count := folRep_len seen
  refine spec_mono (push_ways_spec seen ids old small room stack (q.size.trans count.le)) ?_
  rintro ⟨res,t,v,⟨⟩⟩ ⟨ok,new,hf,hv,mem,_⟩
  dsimp only at hf hv ⊢
  have count1 := folRep_len hf
  rw [List.length_append] at count1
  have len := congrArg List.length hv
  simp only [List.length_append,List.length_map] at len
  have plus : ∀ a ∈ new, a < n := fun a ha => small a ((mem a).mp ha).1
  refine ⟨ok,⟨⟨_,hf,?_⟩,by have := q.size; omega,?_⟩,by omega,by omega⟩
  · exact fun a ha => (List.mem_append.mp ha).elim (old a) (plus a)
  · rw [hv]
    exact fun a ha => (List.mem_append.mp ha).elim (q.below a) (plus a)

end Lemma.Ir.Execution
