module
public import Proofs.Query.PendingInputs
public import Proofs.Query.SizeSelect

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
open AbsStep

/-- The selected sets and all mutable outputs agree with the direct
call, including the prefix of paid allocations before any denial. -/
def SelectionEnded (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (direct : Result (core.result.Result query.machine.Requireds storage.Stop × query.machine.Machine ×
      eval.query.world.World × eval.heap.Heap))
    (r : core.result.Result query.machine.Requireds storage.Stop × query.machine.Machine ×
      eval.query.world.World × eval.heap.Heap × M) : Prop :=
  WorldEnded m live prior id direct (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ∧
  ∀ sets, r.1 = .Ok sets → ClosureSeen r.2.1 r.2.2.1

theorem SelectionEnded.after {writes : List Event} {direct}
    {call : Result (core.result.Result query.machine.Requireds storage.Stop × query.machine.Machine ×
      eval.query.world.World × eval.heap.Heap × M)}
    (fit : Addressable m.bits writes) (paid : Passed m prior)
    (rest : call ⦃ SelectionEnded m live (prior ++ writes) direct ⦄) :
    call ⦃ SelectionEnded m live prior direct ⦄ :=
  spec_mono rest fun _ h => ⟨h.1.prepend fit paid,h.2⟩

theorem RecordHost.seed_pending (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound) (positive : 0 < bound)
    (empty : IdSetRep mach.out.places []) (work : mach.work.val = [])
    (seen : ClosureSeen mach W)
    (active : live state prior) (pass : Passed m prior) (k : Usize) (sets : query.machine.Requireds) :
    seedSelection (query.machine.RequiredBuffer.Blanket host) mach W heap k state sets ⦃
      SelectionEnded m live prior
        (dropClosureHost (seedSelection Lemma_irEvalQueryMachineRequiredBuffer mach W heap k () sets)) ⦄ := by
  obtain ⟨xs,ax,step⟩ := b.selection_seed layout positive empty work active pass k
  unfold seedSelection dropClosureHost
  rcases step with ⟨dst,mid,next,v,checked,store,insert,push,here,paid⟩ |
    ⟨dst,next,reason,checked,stop⟩ | ⟨dst,mid,next,reason,checked,store,stop⟩
  · simp only [direct_insert_id,checked,insert,Lemma_irPlanTypingSlot.store,store,push,uncurry,
      bind_ok,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
    exact ⟨.granted ax here paid rfl,fun _ _ => seen⟩
  · simp only [checked,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact ⟨.stopped pass ax stop rfl,fun _ h => by cases h⟩
  · simp only [checked,store,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact ⟨.stopped pass ax stop rfl,fun _ h => by cases h⟩

set_option maxHeartbeats 1500000 in
theorem RecordHost.select_reads_loop (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (V : WideEnv C ctx nodes c S P rt fee) (visit : VisitCalls host m live C ctx nodes c S P rt bound)
    {reads : IdSet} {sets : query.machine.Requireds}
    (viable : ∀ k ∈ reads.items.val, ∃ decision, sets.viable k = ok decision)
    {state : M} {prior : List Event} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {mach : query.machine.Machine} (R : Rest C ctx nodes c S W heap ps)
    {v : Nat} (met : Lemma.Size.Met c S ps v mach) (seen : ClosureSeen mach W)
    (made : IdsMade c S ps (reads.items.val.map (·.val)))
    (space : 18 * (owed c S P rt fee W heap ps + 1) + 1 ≤ bound)
    (active : live state prior) (pass : Passed m prior) (j : Usize) :
    mach.try_select_loop (query.machine.RequiredBuffer.Blanket host) W heap state sets reads j ⦃
      SelectionEnded m live prior
        (dropClosureHost (mach.try_select_loop Lemma_irEvalQueryMachineRequiredBuffer W heap () sets reads j)) ⦄ := by
  unfold dropClosureHost query.machine.Machine.try_select_loop
  conv in (loop _ (mach,W,heap,(),j)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  simp only [query.machine.Machine.try_select_loop.body]
  by_cases lt : j < alloc.vec.Vec.len reads.items
  case neg =>
    simp only [lt,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact ⟨.granted (writes := []) (by simp [Addressable]) (by simpa using active) (by simpa using pass) rfl, fun _ _ => seen⟩
  have inside : j.val < reads.items.val.length := lt
  obtain ⟨k,hk⟩ : ∃ k, reads.items.val[j.val]? = some k := ⟨_,List.getElem?_eq_getElem inside⟩
  obtain ⟨ρ,get,hm⟩ := made k.val (List.mem_map_of_mem (List.mem_of_getElem? hk))
  obtain ⟨j1,inc,atNext⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
  have succ : j1.val = j.val + 1 := by simpa using atNext
  simp only [lt,↓reduceIte,vec_index_ok hk,bind_ok]
  obtain ⟨decision,call⟩ := viable k (List.mem_of_getElem? hk)
  rw [call]
  cases decision
  case false =>
    simp only [bind_ok,Bool.false_eq_true,↓reduceIte,inc]
    exact b.select_reads_loop layout V visit viable R met seen made space active pass j1
  simp only [bind_ok,↓reduceIte,Std.bind_assoc]
  refine spec_bind (b.closure_meet layout V visit R met get hm space active pass) ?_
  rintro ⟨result,t,w,g,next⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨here,paid,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WorldId.from_err,spec_ok]
    exact ⟨.stopped pass ax stop rfl,fun _ h => by cases h⟩
  simp only [direct_meet,same,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err err =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact ⟨.granted ax here paid rfl,fun _ h => by cases h⟩
  | Ok u =>
    obtain ⟨ps1,move,fresh⟩ := ((meet_goes (gl := 0) V R met get hm).out same).2 u rfl
    have size := move.size
    simp only [owes,Nat.mul_zero,Nat.add_zero] at size
    simp only [inc,bind_ok]
    refine SelectionEnded.after ax pass ?_
    exact b.select_reads_loop layout V visit viable move.rest fresh
      (seen.next (meet_followed.out same) move.step.ways.length_le) (made.mono move.step.places)
      (by dsimp only; omega) here paid j1
termination_by reads.items.val.length - j.val

end Lemma.Ir.Execution
