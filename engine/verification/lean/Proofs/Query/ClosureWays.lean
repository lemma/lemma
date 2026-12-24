module
public import Proofs.Query.ClosureWayStep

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

theorem Queued.limit (q : Queued n mach stack) : mach.followed.entries.val.length ≤ n := by
  obtain ⟨fs,seen,old⟩ := q.seen
  rw [folRep_len seen]
  exact nodup_length_le_of_lt seen.2.1 old

def WaysEnded (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (direct : Result (core.result.Result Unit storage.Stop × query.machine.Machine ×
      eval.query.world.World × eval.heap.Heap)) (n : Nat)
    (r : core.result.Result Unit storage.Stop × query.machine.Machine × eval.query.world.World ×
      eval.heap.Heap × M) : Prop :=
  WorldEnded m live prior id direct (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ∧
  (r.1 = .Ok () → ∃ fs, FolRep r.2.1.followed fs ∧ ∀ a ∈ fs, a < n)

set_option maxHeartbeats 1500000 in
theorem RecordHost.closure_ways_loop (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (V : WideEnv C ctx nodes c S P rt fee) (visit : VisitCalls host m live C ctx nodes c S P rt bound)
    {state : M} {prior : List Event} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {mach : query.machine.Machine} {stack : alloc.vec.Vec Usize}
    (R : Rest C ctx nodes c S W heap ps) {v : Nat} (met : Lemma.Size.Met c S ps v mach)
    (made : WaysMade c S W.ways ps (stack.val.map (·.val))) (q : Queued n mach stack)
    (old : n ≤ W.ways.ways.val.length)
    (space : 18 * (owed c S P rt fee W heap ps + 1) + 1 ≤ bound)
    (active : live state prior) (pass : Passed m prior) :
    mach.try_visit_ways_loop (RoundBuffer.Blanket host) W heap state stack ⦃ WaysEnded m live prior
      (dropClosureHost (mach.try_visit_ways_loop Lemma_irEvalQueryWorldRoundBuffer W heap () stack)) n ⦄ := by
  unfold dropClosureHost query.machine.Machine.try_visit_ways_loop
  conv in (loop _ (mach,W,heap,(),stack)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  simp only [query.machine.Machine.try_visit_ways_loop.body.eq_def _ mach W heap _ stack]
  by_cases empty : stack.val.length = 0
  case pos =>
    have emp : stack.is_empty = ok true := by simp [alloc.vec.Vec.is_empty,empty]
    simp only [emp,bind_ok,↓reduceIte,uncurry,spec_ok]
    exact ⟨.granted (writes := []) (by simp [Addressable]) (by simpa using active)
      (by simpa using pass) rfl,fun _ => q.seen⟩
  have emp : stack.is_empty = ok false := by simp [alloc.vec.Vec.is_empty,empty]
  simp only [emp,bind_ok,Bool.false_eq_true,↓reduceIte,Std.bind_assoc]
  refine spec_bind (b.closure_way_step layout V visit R met made q old (by omega) space active pass) ?_
  rintro ⟨res,t,w,g,s,next⟩ ⟨⟨xs,ax,answer⟩,progress⟩
  dsimp only at answer progress ⊢
  rcases answer with ⟨here,paid,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WorldId.from_err,spec_ok]
    exact ⟨.stopped pass ax stop rfl,fun h => by cases h⟩
  obtain ⟨⟨r',t',w',g',s',⟨⟩⟩,run,endCall⟩ := (HeapSpec.bind_eq_ok ..).mp same
  cases ok_injective endCall
  simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases res with
  | Err err =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact ⟨.granted ax here paid rfl,fun h => by cases h⟩
  | Ok u =>
    simp only [bind_ok]
    obtain ⟨ps1,move,fresh,made1⟩ := ((way_step_goes (gl := 0) V R met made).out run).2 u rfl
    obtain ⟨cursor,delta,monotone⟩ := progress rfl
    have size := move.size
    simp only [owes,Nat.mul_zero,Nat.add_zero] at size
    have limit := cursor.limit
    have charge : 18 * (owed c S P rt fee w g ps1 + 1) + 1 ≤ bound := by omega
    refine spec_mono (b.closure_ways_loop layout V visit move.rest fresh made1 cursor
      (old.trans move.step.ways.length_le) charge here paid) ?_
    exact fun _ h => ⟨h.1.prepend ax pass,h.2⟩
termination_by 2 * (n - mach.followed.entries.val.length) + stack.val.length
decreasing_by omega

theorem RecordHost.closure_ways (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (V : WideEnv C ctx nodes c S P rt fee) (visit : VisitCalls host m live C ctx nodes c S P rt bound)
    (R : Rest C ctx nodes c S W heap ps) {v : Nat} (met : Lemma.Size.Met c S ps v mach)
    (made : WaysMade c S W.ways ps (ways.items.val.map (·.val))) {ys : List Nat} (ids : IdSetRep ways ys)
    (seen : ∃ fs, FolRep mach.followed fs ∧ ∀ a ∈ fs, a < W.ways.ways.val.length)
    (space : 18 * (owed c S P rt fee W heap ps + 1) + 1 ≤ bound)
    (active : live state prior) (pass : Passed m prior) :
    mach.try_visit_ways (RoundBuffer.Blanket host) W heap ways state ⦃ WaysEnded m live prior
      (dropClosureHost (mach.try_visit_ways Lemma_irEvalQueryWorldRoundBuffer W heap ways ()))
      W.ways.ways.val.length ⦄ := by
  have q : Queued W.ways.ways.val.length mach (alloc.vec.Vec.new Usize) :=
    ⟨seen,by simp,by simp [alloc.vec.Vec.new]⟩
  have small : ∀ a ∈ ys, a < W.ways.ways.val.length := by
    rw [← ids.1]
    exact fun a ha => (made a ha).1
  have cost := held_le_owed (c := c) (S := S) (P := P) (rt := rt) (b := fee) W heap ps
  unfold held at cost
  unfold query.machine.Machine.try_visit_ways dropClosureHost
  refine spec_bind (b.closure_push layout q ids small R.rep.waysRoom (by omega) active pass) ?_
  rintro ⟨res,t,s,next⟩ ⟨⟨xs,ax,answer⟩,progress⟩
  dsimp only at answer progress ⊢
  rcases answer with ⟨here,paid,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WorldId.from_err,spec_ok]
    exact ⟨.stopped pass ax stop rfl,fun h => by cases h⟩
  obtain ⟨⟨r',t',s',⟨⟩⟩,run,endCall⟩ := (HeapSpec.bind_eq_ok ..).mp same
  cases ok_injective endCall
  change mach.try_push_ways QueryTable.directIds ways (alloc.vec.Vec.new Usize) () =
      ok (res,t,s,()) at run
  obtain ⟨eq,e1,e2,e3⟩ := (push_ways_goes _ _).out run
  dsimp only at eq e1 e2 e3
  subst res
  simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  have met1 : Lemma.Size.Met c S ps v t :=
    ⟨by rw [e1]; exact met.places,by rw [e2]; exact met.work,
      by rw [e1,e2];exact met.count,by rw [e1];exact met.givens⟩
  have made1 : WaysMade c S W.ways ps (s.val.map (·.val)) := by
    intro a ha
    rcases e3 a ha with h | h
    · simp [alloc.vec.Vec.new] at h
    · exact made a h
  refine spec_mono (b.closure_ways_loop layout V visit R met1 made1 (progress rfl).1
    (le_refl _) space here paid) ?_
  exact fun _ h => ⟨h.1.prepend ax pass,h.2⟩

end Lemma.Ir.Execution
