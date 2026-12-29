module
public import Proofs.Query.ClosureQueue
public import Proofs.Query.ClosureRecord
public import Proofs.Query.ClosureProjection
public import Proofs.Query.SizeClose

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

theorem closure_follows
    (V : WideEnv C ctx nodes c S P rt fee) (visit : VisitCalls host m live C ctx nodes c S P rt bound)
    (R : Rest C ctx nodes c S W heap ps) (hi : ps[i.val]? = some π)
    (made : Late.MadeP (wide c) c.ann S π)
    (space : 18 * (owed c S P rt fee W heap ps + 1) + 1 ≤ bound)
    (active : live state prior) (pass : Passed m prior) :
    mach.try_follows (RoundBuffer.Blanket host) W heap i state ⦃ r =>
      WorldEnded m live prior id (directFollows mach W heap i) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  rw [follows_eq]
  unfold query.machine.Machine.try_follows
  cases mach.out.closure with
  | Reaches =>
    simp only [spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using active) (by simpa using pass) rfl
  | Pending =>
    obtain ⟨p,call,hp⟩ := spec_imp_exists (QueryGraph.place_of_table R.rep.table hi)
    simp only [call,bind_ok,directChanges,World.changes,try_ensure_direct]
    refine spec_bind (visit R hp made (by unfold owed at space; omega) active pass) ?_
    rintro ⟨r,t,g,next⟩ ⟨xs,fit,ans⟩
    rcases ans with ⟨here,paid,direct⟩ | ⟨reason,eq,stop,_⟩
    · simp only [direct,uncurry,bind_ok]
      cases r with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,bind_ok,spec_ok]
        exact .granted fit here paid rfl
      | Ok j =>
        have inv := ensure_spec (stage_wide V.setup) V.rep V.step R.rep wide_calm R.wf hp made.1
        rw [direct,spec_ok] at inv
        obtain ⟨_,_,-,-,final,-,-,ix,-⟩ := inv
        obtain ⟨src,get,_⟩ := spec_imp_exists (placeTable_record_spec final.table
          (List.getElem?_eq_some_iff.mp ix).1)
        cases h : src.rep <;>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,get,h,Rep.is_top,spec_ok] <;>
          exact .granted fit here paid rfl
    · change r = .Err reason at eq
      subst r
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,bind_ok,spec_ok]
      exact .stopped pass fit stop rfl

theorem RecordHost.closure_meet (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (V : WideEnv C ctx nodes c S P rt fee) (visit : VisitCalls host m live C ctx nodes c S P rt bound)
    (R : Rest C ctx nodes c S W heap ps) {v : Nat} (met : Lemma.Size.Met c S ps v mach)
    (hi : ps[i.val]? = some π) (made : Late.MadeP (wide c) c.ann S π)
    (space : 18 * (owed c S P rt fee W heap ps + 1) + 1 ≤ bound)
    (active : live state prior) (pass : Passed m prior) :
    mach.try_meet (RoundBuffer.Blanket host) W heap i state ⦃ r =>
      WorldEnded m live prior id (directMeet mach W heap i)
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  rw [meet_eq]
  unfold query.machine.Machine.try_meet
  refine spec_bind (closure_follows (mach := mach) V visit R hi made space active pass) ?_
  rintro ⟨r,t,g,next⟩ ⟨xs,fit,ans⟩
  rcases ans with ⟨here,paid,direct⟩ | ⟨reason,eq,stop,_⟩
  case inr =>
    change r = .Err reason at eq
    subst r
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,bind_ok,spec_ok]
    exact .stopped pass fit stop rfl
  simp only [direct,uncurry,bind_ok]
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,bind_ok,spec_ok]
    exact .granted fit here paid rfl
  | Ok f =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    cases f
    · simp only [Bool.false_eq_true,↓reduceIte,spec_ok]
      exact .granted fit here paid rfl
    simp only [↓reduceIte]
    obtain ⟨ys,rep,ids⟩ := met.places
    have length := nodup_length_le_of_lt rep.2.1 fun j hj => by
      obtain ⟨ρ,get,-⟩ := ids j hj
      exact (List.getElem?_eq_some_iff.mp get).1
    have few : ys.length < bound := by
      have h := held_le_owed (c := c) (S := S) (P := P) (rt := rt) (b := fee) W heap ps
      unfold held at h
      have := R.rep.table.1.length_eq
      omega
    have room := layout.room
    obtain ⟨ys',bill,mid,out⟩ := b.merge.decision_insert b.width here paid rep few (by omega) i
    rcases out with ⟨added,dst,inserted,midLive,midPaid,ins⟩ | ⟨reason,dst,inserted,stop⟩
    case inr =>
      simp only [inserted,uncurry,WorldId.from_err,bind_ok,spec_ok]
      exact WorldEnded.prepend (.stopped paid (bill.layout layout.cells layout.start) stop rfl) fit pass
    simp only [inserted,ins,uncurry,bind_ok]
    cases added
    · simp only [Bool.false_eq_true,↓reduceIte,spec_ok]
      exact WorldEnded.prepend (.granted (bill.layout layout.cells layout.start) midLive midPaid rfl) fit pass
    have work : mach.work.val.length < bound := by
      have := met.count
      rw [← rep.1,List.length_map] at few
      omega
    obtain ⟨zs,queue,last,result⟩ := b.merge.queue_after b.width bill midLive midPaid mach.work i work (by omega)
    rcases result with ⟨dst,write,push,lastLive,lastPaid⟩ | ⟨reason,write,stop⟩
    · simp only [↓reduceIte,write,push,uncurry,bind_ok,spec_ok]
      exact WorldEnded.prepend (.granted (queue.layout layout.cells layout.start) lastLive lastPaid rfl) fit pass
    · simp only [↓reduceIte,write,uncurry,WorldId.from_err,bind_ok,spec_ok]
      exact WorldEnded.prepend (.stopped paid (queue.layout layout.cells layout.start) stop rfl) fit pass

end Lemma.Ir.Execution
