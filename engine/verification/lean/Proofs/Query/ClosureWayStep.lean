module
public import Proofs.Query.ClosureWay
public import Proofs.Query.DecisionUnion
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

variable {n : Nat} {ways : IdSet} {stack : alloc.vec.Vec Usize}

theorem RecordHost.closure_push (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (q : Queued n mach stack) {ys : List Nat} (ids : IdSetRep ways ys) (small : ∀ a ∈ ys, a < n)
    (room : n ≤ heapRoom + 1) (space : n < bound) (active : live state prior) (pass : Passed m prior) :
    mach.try_push_ways (table.IndexBuffer.Blanket host) ways stack state ⦃ r =>
      WorldEnded m live prior id (pushedWays mach ways stack 0#usize) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ∧
        (r.1 = .Ok () → Queued n r.2.1 r.2.2.1 ∧
          r.2.2.1.val.length + mach.followed.entries.val.length =
          stack.val.length + r.2.1.followed.entries.val.length ∧
          mach.followed.entries.val.length ≤ r.2.1.followed.entries.val.length) ⦄ := by
  obtain ⟨fs,seen,old⟩ := q.seen
  refine spec_mono (b.closure_push_loop layout (mach := mach) (stack := stack) seen
    (q.size.trans (folRep_len seen).le) old (ways := ways) (by rw [ids.1]; exact small)
    space active pass 0#usize) ?_
  rintro ⟨r,t,s,last⟩ answer
  refine ⟨answer,?_⟩
  rintro eq
  dsimp only at eq
  subst r
  obtain ⟨xs,ax,⟨_,_,same⟩ | ⟨_,bad,_⟩⟩ := answer
  case inr => cases bad
  obtain ⟨⟨status,t',s',⟨⟩⟩,call,_,queued,size⟩ := spec_imp_exists (push_queued q ids small room)
  unfold pushedWays at same
  unfold query.machine.Machine.try_push_ways at call
  rw [call,bind_ok] at same
  cases ok_injective same
  exact ⟨queued,size⟩

def directWayStep (mach : query.machine.Machine) (W : eval.query.world.World) (h : eval.heap.Heap) (stack : alloc.vec.Vec Usize) :
    Result (core.result.Result Unit storage.Stop × query.machine.Machine × eval.query.world.World × eval.heap.Heap × alloc.vec.Vec Usize) := do
  let (r,t,w,g,s,_) ← mach.way_step Lemma_irEvalQueryWorldRoundBuffer W h stack ()
  ok (r,t,w,g,s)

set_option maxHeartbeats 1300000 in
theorem RecordHost.closure_way_step (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (V : WideEnv C ctx nodes c S P rt fee) (visit : VisitCalls host m live C ctx nodes c S P rt bound)
    (R : Rest C ctx nodes c S W heap ps) {v : Nat} (met : Lemma.Size.Met c S ps v mach)
    (made : WaysMade c S W.ways ps (stack.val.map (·.val))) (q : Queued n mach stack)
    (old : n ≤ W.ways.ways.val.length) (more : 0 < stack.val.length)
    (space : 18 * (owed c S P rt fee W heap ps + 1) + 1 ≤ bound)
    (active : live state prior) (pass : Passed m prior) :
    mach.way_step (RoundBuffer.Blanket host) W heap stack state ⦃ r =>
      WorldEnded m live prior id (directWayStep mach W heap stack)
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1),r.2.2.2.2.2) ∧
      (r.1 = .Ok () → Queued n r.2.1 r.2.2.2.2.1 ∧
        r.2.2.2.2.1.val.length + mach.followed.entries.val.length + 1 =
        stack.val.length + r.2.1.followed.entries.val.length ∧
          mach.followed.entries.val.length ≤ r.2.1.followed.entries.val.length) ⦄ := by
  obtain ⟨j,sub,jv⟩ := usize_sub_ok (x := alloc.vec.Vec.len stack) (y := 1#usize) (by simp; omega)
  have size : j.val = stack.val.length - 1 := by simpa using jv
  have inside : j.val < stack.val.length := by omega
  obtain ⟨k,get⟩ : ∃ k, stack.val[j.val]? = some k := ⟨_,List.getElem?_eq_getElem inside⟩
  obtain ⟨st,resize,sv⟩ := spec_imp_exists (alloc.vec.Vec.resize_spec core.clone.CloneUsize stack j 0#usize (by rfl))
  have mem := List.mem_map_of_mem (f := fun x : Usize => x.val) (List.mem_of_getElem? get)
  obtain ⟨lt,reads⟩ := made k.val mem
  obtain ⟨wy,hwy⟩ : ∃ wy, W.ways.ways.val[k.val]? = some wy := ⟨_,List.getElem?_eq_getElem lt⟩
  obtain ⟨⟨os,hos,hosl⟩,bs,hbs,hbsl⟩ := R.rep.ways k.val wy hwy
  have cost := held_le_owed (c := c) (S := S) (P := P) (rt := rt) (b := fee) W heap ps
  unfold held at cost
  have len : wy.own.items.val.length ≤ bound := by
    have := R.rep.table.1.length_eq
    have few := nodup_length_le_of_lt hos.2.1 hosl
    rw [← List.length_map (f := fun x : Usize => x.val),hos.1]
    omega
  obtain ⟨xs,bill,mid,ans⟩ := b.merge.decision_copy b.width active pass wy.own len layout.room
  have ax := bill.layout layout.cells layout.start
  unfold directWayStep query.machine.Machine.way_step query.ways.Ways.way
  simp only [sub,vec_index_ok get,resize,vec_index_ok hwy,bind_ok]
  rcases ans with ⟨d,copy,here,paid,direct⟩ | ⟨reason,copy,stop⟩
  case inr =>
    simp only [copy,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact ⟨.stopped pass ax stop rfl,fun h => by cases h⟩
  have own : IdsMade c S ps (d.items.val.map (·.val)) := by
    have room := R.rep.placesRoom
    have few := nodup_length_le_of_lt hos.2.1 hosl
    have big := usize_big
    obtain ⟨x,call,hx⟩ := spec_imp_exists (idSet_copy_spec hos (by omega))
    rw [try_copy_eq,call,bind_ok] at direct
    cases ok_injective direct
    intro i hi
    exact reads i (.own hwy (by rw [hos.1,← hx.1];exact hi))
  simp only [copy,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine spec_bind (b.closure_reads_loop layout V visit R met own space here paid 0#usize) ?_
  rintro ⟨res,t,w,g,next⟩ ⟨ys,ay,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨here1,paid1,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact ⟨WorldEnded.prepend (.stopped paid ay stop rfl) ax pass,fun h => by cases h⟩
  change directVisitReads mach W heap d = ok (res,t,w,g) at same
  simp only [direct_reads,same,uncurry,bind_ok]
  cases res with
  | Err err =>
    simp only [WorldId.from_err,bind_ok,uncurry,spec_ok]
    exact ⟨WorldEnded.prepend (.granted ay here1 paid1 rfl) ax pass,fun h => by cases h⟩
  | Ok u =>
    obtain ⟨ps1,move,fresh⟩ := ((visit_reads_goes (gl := 0) V R met own).out same).2 u rfl
    have eq : t.followed = mach.followed := reads_followed.out same
    have get1 : w.ways.ways.val[k.val]? = some wy := QueryWays.pre_get move.step.ways hwy
    simp only [vec_index_ok get1,bind_ok,Std.bind_assoc]
    have stval : st.val = stack.val.take j.val := by
      simp [sv,List.resize,Nat.sub_eq_zero_of_le inside.le]
    have stlen : st.val.length + 1 = stack.val.length := by
      rw [stval,List.length_take]; omega
    have q1 : Queued n t st := by
      refine ⟨eq.symm ▸ q.seen,?_,?_⟩
      · rw [eq]; have := q.size; omega
      · intro a ha
        rw [stval,List.map_take] at ha
        exact q.below a (List.mem_of_mem_take ha)
    refine spec_bind (b.closure_push layout q1 hbs
      (fun a ha => (hbsl a ha).trans (q.below _ mem)) (old.trans R.rep.waysRoom)
      (by omega) here1 paid1) ?_
    rintro ⟨res,t1,s1,finish⟩ ⟨done,progress⟩
    simp only [uncurry,bind_ok,spec_ok]
    refine ⟨WorldEnded.prepend (WorldEnded.prepend ?_ ay paid) ax pass,?_⟩
    · obtain ⟨zs,az,⟨live2,paid2,call⟩ | ⟨reason,err,stop,-⟩⟩ := done
      · obtain ⟨⟨r',t',s',⟨⟩⟩,run,endCall⟩ := (HeapSpec.bind_eq_ok ..).mp call
        cases ok_injective endCall
        exact .granted az live2 paid2 (by unfold query.machine.Machine.try_push_ways; rw [run,bind_ok])
      · exact .stopped paid1 az stop err
    · intro ok
      obtain ⟨cursor,delta,monotone⟩ := progress ok
      dsimp only at delta monotone ⊢
      rw [eq] at delta monotone
      exact ⟨cursor,by omega,monotone⟩

end Lemma.Ir.Execution
