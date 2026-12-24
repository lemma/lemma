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

open WorldStorage

variable {mach : query.machine.Machine} {i : Usize}
open plan.occurrences.Direct.Insts

theorem RecordHost.closure_reads_loop (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (V : WideEnv C ctx nodes c S P rt fee) (visit : VisitCalls host m live C ctx nodes c S P rt bound)
    {state : M} {prior : List Event} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {mach : query.machine.Machine} (R : Rest C ctx nodes c S W heap ps)
    {v : Nat} (met : Lemma.Size.Met c S ps v mach) {reads : IdSet}
    (made : IdsMade c S ps (reads.items.val.map (·.val)))
    (space : 18 * (owed c S P rt fee W heap ps + 1) + 1 ≤ bound)
    (active : live state prior) (pass : Passed m prior) (j : Usize) :
    mach.try_visit_reads_loop (RoundBuffer.Blanket host) W heap reads state j ⦃ r =>
      WorldEnded m live prior id
        (dropClosureHost (mach.try_visit_reads_loop Lemma_irEvalQueryWorldRoundBuffer W heap reads () j))
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  unfold dropClosureHost query.machine.Machine.try_visit_reads_loop
  conv in (loop _ (mach,W,heap,(),j)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  simp only [query.machine.Machine.try_visit_reads_loop.body]
  by_cases lt : j < alloc.vec.Vec.len reads.items
  case neg =>
    simp only [lt,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using active) (by simpa using pass) rfl
  have inside : j.val < reads.items.val.length := lt
  obtain ⟨k,hk⟩ : ∃ k, reads.items.val[j.val]? = some k := ⟨_,List.getElem?_eq_getElem inside⟩
  obtain ⟨ρ,get,hm⟩ := made k.val (List.mem_map_of_mem (List.mem_of_getElem? hk))
  obtain ⟨j1,inc,atNext⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
  have succ : j1.val = j.val + 1 := by simpa using atNext
  simp only [lt,↓reduceIte,vec_index_ok hk,uncurry,bind_ok,Std.bind_assoc]
  refine spec_bind (b.closure_meet layout V visit R met get hm space active pass) ?_
  rintro ⟨result,t,w,g,next⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨here,paid,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped pass ax stop rfl
  simp only [direct_meet,same,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err err =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact .granted ax here paid rfl
  | Ok u =>
    obtain ⟨ps1,move,fresh⟩ := ((meet_goes (gl := 0) V R met get hm).out same).2 u rfl
    have size := move.size
    simp only [owes,Nat.mul_zero,Nat.add_zero] at size
    simp only [inc,bind_ok]
    refine WorldEnded.after_writes ax pass ?_
    exact b.closure_reads_loop layout V visit move.rest fresh (made.mono move.step.places)
      (by dsimp only; omega) here paid j1
termination_by reads.items.val.length - j.val

end Lemma.Ir.Execution
