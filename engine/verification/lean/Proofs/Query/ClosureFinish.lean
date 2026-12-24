module
public import Proofs.Query.ClosureVisit
import all Aeneas.Data.List.List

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

variable {stride : Usize} {U : Nat}

set_option maxHeartbeats 1300000 in
theorem ClosureHost.finish (b : ClosureHost host m live word entry place flag record row stride bound)
    (hU : UnitsCap ctx U) (V : WideEnv C ctx nodes c S P rt fee)
    (calls : VisitCalls host m live C ctx nodes c S P rt bound)
    (globals : ClosureGlobals host m live C ctx nodes c S P rt fee U bound)
    {state : M} {prior : List Event} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {mach : query.machine.Machine}
    (R : Rest C ctx nodes c S W heap ps) (kind : W.kind = .Widening) (K : Keyed c W)
    {v : Nat} (met : Lemma.Size.Met c S ps v mach) (seen : ClosureSeen mach W)
    (space : 18 * (owes c S P rt (fee + walkAdds C U) (readsAdds C U) W heap ps +
      (P - v) * 2 + unitAdds C (walkAdds C U) + 1) + 1 ≤ bound)
    (active : live state prior) (pass : Passed m prior) :
    mach.finish (query.machine.ClosureBuffer.Blanket host) W heap state ⦃ r =>
      WorldEnded m live prior id (directFinish mach W heap)
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  unfold directFinish dropClosureHost query.machine.Machine.finish query.machine.Machine.finish_loop
  conv in (loop _ (mach,W,heap,())) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  simp only [query.machine.Machine.finish_loop.body.eq_def _ mach W heap _]
  by_cases empty : mach.work.val.length = 0
  case pos =>
    have emp : mach.work.is_empty = ok true := by simp [alloc.vec.Vec.is_empty,empty]
    simp only [emp,bind_ok,↓reduceIte,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using active) (by simpa using pass) rfl
  have emp : mach.work.is_empty = ok false := by simp [alloc.vec.Vec.is_empty,empty]
  obtain ⟨j,sub,jv⟩ := usize_sub_ok (x := alloc.vec.Vec.len mach.work) (y := 1#usize) (by simp; omega)
  have size : j.val = mach.work.val.length - 1 := by simpa using jv
  have inside : j.val < mach.work.val.length := by omega
  obtain ⟨k,get⟩ : ∃ k, mach.work.val[j.val]? = some k := ⟨_,List.getElem?_eq_getElem inside⟩
  obtain ⟨st,resize,sv⟩ := spec_imp_exists (alloc.vec.Vec.resize_spec core.clone.CloneUsize mach.work j 0#usize (by rfl))
  have stval : st.val = mach.work.val.take j.val := by simp [sv,List.resize,Nat.sub_eq_zero_of_le inside.le]
  have met1 : Lemma.Size.Met c S ps (v+1) {mach with work := st} := by
    refine ⟨met.places,fun a ha => met.work a ?_,?_,Nat.le_succ_of_le met.givens⟩
    · dsimp only at ha
      rw [stval,List.map_take] at ha
      exact List.mem_of_mem_take ha
    · have := met.count
      dsimp only
      rw [stval,List.length_take]
      omega
  obtain ⟨ρ,hi,hm⟩ := met.work k.val (List.mem_map_of_mem (List.mem_of_getElem? get))
  have visits := met.visits V R
  simp only [emp,bind_ok,Bool.false_eq_true,↓reduceIte,sub,vec_index_ok get,resize,Std.bind_assoc]
  refine spec_bind (b.visit hU V calls globals R kind K met1 seen (Nat.succ_le_succ met.givens)
    hi hm (by omega) active pass) ?_
  rintro ⟨res,t,w,g,next⟩ ⟨⟨xs,ax,answer⟩,seen1⟩
  dsimp only at answer seen1 ⊢
  rcases answer with ⟨here,paid,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped pass ax stop rfl
  obtain ⟨⟨r',t',w',g',⟨⟩⟩,run,endCall⟩ := (HeapSpec.bind_eq_ok ..).mp same
  cases ok_injective endCall
  simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases res with
  | Err err =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact .granted ax here paid rfl
  | Ok u =>
    simp only [bind_ok]
    obtain ⟨ps1,move,fresh⟩ := ((visit_goes hU V R kind K met1 (Nat.succ_le_succ met.givens) hi hm).out run).2 u rfl
    dsimp only at move fresh
    have charge := move.size
    refine WorldEnded.after_writes ax pass ?_
    exact b.finish hU V calls globals move.rest (move.step.kind.trans kind) (move.keyed K) fresh
      (seen1 rfl) (by omega) here paid
termination_by P - v
decreasing_by omega

end Lemma.Ir.Execution
