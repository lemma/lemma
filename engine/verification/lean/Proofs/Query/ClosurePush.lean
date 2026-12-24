module
public import Proofs.Query.ClosureMeet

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

open WorldStorage CloseLoop

open plan.occurrences.Direct.Insts

def pushedWays (mach : query.machine.Machine) (ways : IdSet) (stack : alloc.vec.Vec Usize) (j : Usize) :
    Result (core.result.Result Unit storage.Stop × query.machine.Machine × alloc.vec.Vec Usize) :=
  do
    let (r,t,s,_) ← mach.try_push_ways_loop QueryTable.directIds ways stack () j
    ok (r,t,s)

set_option maxHeartbeats 1000000 in
theorem RecordHost.closure_push_loop (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    {state : M} {prior : List Event} {mach : query.machine.Machine}
    {ways : IdSet} {stack : alloc.vec.Vec Usize} {fs : List Nat} {n : Nat}
    (seen : FolRep mach.followed fs) (stacked : stack.val.length ≤ fs.length)
    (old : ∀ a ∈ fs, a < n) (new : ∀ a ∈ ways.items.val.map (·.val), a < n)
    (space : n < bound) (active : live state prior) (pass : Passed m prior) (j : Usize) :
    mach.try_push_ways_loop (table.IndexBuffer.Blanket host) ways stack state j ⦃ r =>
      WorldEnded m live prior id (pushedWays mach ways stack j)
        (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  unfold pushedWays query.machine.Machine.try_push_ways_loop
  conv in (loop _ (mach,stack,(),j)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  simp only [query.machine.Machine.try_push_ways_loop.body.eq_def _ _ mach stack _ j]
  by_cases lt : j < alloc.vec.Vec.len ways.items
  case neg =>
    simp only [lt,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using active) (by simpa using pass) rfl
  have inside : j.val < ways.items.val.length := lt
  obtain ⟨k,hk⟩ : ∃ k, ways.items.val[j.val]? = some k := ⟨_,List.getElem?_eq_getElem inside⟩
  have kn := new k.val (List.mem_map_of_mem (List.mem_of_getElem? hk))
  obtain ⟨j1,inc,atNext⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
  have succ : j1.val = j.val + 1 := by simpa using atNext
  have few := (nodup_length_le_of_lt seen.2.1 old).trans_lt space
  have room := layout.room
  obtain ⟨⟨added,dst⟩,ins,add,nextSeen⟩ := spec_imp_exists (folRep_insert_spec seen k (by omega))
  obtain ⟨xs,bill,mid,ans⟩ := b.merge.mark b.width active pass ((folRep_entries seen).trans_lt few) ins
  simp only [lt,↓reduceIte,vec_index_ok hk,uncurry,bind_ok,Std.bind_assoc,
    table.IndexBuffer.Blanket.remember]
  rcases ans with ⟨write,here,paid⟩ | ⟨reason,write,stop⟩
  case inr =>
    simp only [write,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped pass (bill.layout layout.cells layout.start) stop rfl
  simp only [write,Lemma_irEvalTableIndexBuffer.remember,ins,uncurry,
    core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  dsimp only at add nextSeen
  cases added
  · have mem : k.val ∈ fs := by simpa using add.symm
    simp only [mem,↓reduceIte] at nextSeen
    simp only [Bool.false_eq_true,↓reduceIte,inc,bind_ok]
    refine WorldEnded.after_writes (bill.layout layout.cells layout.start) pass ?_
    exact b.closure_push_loop layout (mach := {mach with followed := dst}) (stack := stack) nextSeen stacked old new space here paid j1
  have fresh : k.val ∉ fs := by simpa using add.symm
  simp only [fresh,↓reduceIte] at nextSeen
  simp only [↓reduceIte]
  obtain ⟨zs,queue,last,result⟩ := b.merge.queue_after b.width bill here paid stack k
    (stacked.trans_lt few) (by omega)
  rcases result with ⟨v,store,push,lastLive,lastPaid⟩ | ⟨reason,store,stop⟩
  · simp only [store,Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok,inc]
    have hv := (Lemma.Size.Aeneas_Std_alloc_vec_Vec_push stack k).out push
    refine WorldEnded.after_writes (queue.layout layout.cells layout.start) pass ?_
    refine b.closure_push_loop layout (mach := {mach with followed := dst}) (stack := v) nextSeen ?_ ?_ new space lastLive lastPaid j1
    · simp [hv,stacked]
    · intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact old a h
      · rwa [List.mem_singleton.mp h]
  · simp only [store,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped pass (queue.layout layout.cells layout.start) stop rfl
termination_by ways.items.val.length - j.val

end Lemma.Ir.Execution
