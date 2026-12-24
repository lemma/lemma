module
public import Proofs.Query.ClosureFinish
public import Proofs.Query.ClosureStart
public import Proofs.Query.WorldSlots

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

theorem initial_closure {k : query.machine.Closure}
    (start : query.machine.Machine.try_new QueryTable.directIds k () = ok (.Ok mach,())) :
    Lemma.Size.Met c S ps 0 mach ∧ ClosureSeen mach W := by
  obtain ⟨ids,new,his⟩ := spec_imp_exists idSet_new_spec
  obtain ⟨t,tnew,ht,hw⟩ := spec_imp_exists TableSpec.new_spec
  simp only [query.machine.Machine.try_new,direct_new_ids,new,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,Lemma_irEvalTableIndexBuffer.index,tnew] at start
  cases ok_injective start
  refine ⟨⟨⟨[],his,fun _ h => by cases h⟩,fun _ h => by simp [alloc.vec.Vec.new] at h,
    by simp [alloc.vec.Vec.new],by simp [alloc.vec.Vec.new]⟩,
    [],⟨hw,List.nodup_nil,fun a b d => ?_⟩,by simp⟩
  simp [keyGet,ht]

set_option maxHeartbeats 1700000 in
theorem ClosureHost.close (b : ClosureHost host m live word entry place flag record row stride bound)
    (hU : UnitsCap ctx U) (V : WideEnv C ctx nodes c S P rt fee)
    (calls : VisitCalls host m live C ctx nodes c S P rt bound)
    (globals : ClosureGlobals host m live C ctx nodes c S P rt fee U bound)
    (R : Rest C ctx nodes c S W heap ps) (kind : W.kind = .Widening) (K : Keyed c W)
    (hp : PlaceRep nodes heap pi π) (hm : Late.MadeP (wide c) c.ann S π) (k : query.machine.Closure)
    (space : 18 * (owes c S P rt (fee + walkAdds C U) (readsAdds C U) W heap ps +
      closeAdds P + unitAdds C (walkAdds C U) + 1) + 1 ≤ bound)
    (active : live state prior) (pass : Passed m prior) :
    query.machine.try_close (query.machine.ClosureBuffer.Blanket host) W heap pi k state ⦃ r =>
      WorldEnded m live prior id (query.machine.close W heap pi k)
        (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  have V' := V.mono (Nat.le_add_right fee (walkAdds C U))
  have hk : core.cmp.PartialEq.ne.trait_default
      query.world.Kind.Insts.CoreCmpPartialEqKind W.kind .Widening = ok false := by
    have cmp : query.world.Kind.Insts.CoreCmpPartialEqKind.eq W.kind .Widening ⦃ r => r = true ↔ W.kind = .Widening ⦄ := by
      rw [kind];simp [query.world.Kind.Insts.CoreCmpPartialEqKind.eq]
    obtain ⟨bb,call,res⟩ := spec_imp_exists (core.cmp.PartialEq.ne.trait_default.spec
      query.world.Kind.Insts.CoreCmpPartialEqKind W.kind .Widening cmp)
    rw [call,show bb = false by simpa [kind] using res]
  unfold query.machine.close query.machine.try_close
  simp only [hk,bind_ok,massert,Bool.false_eq_true,not_false_eq_true,↓reduceIte]
  obtain ⟨xs,bill,mid,ans⟩ := b.records.merge.start_closure (bound := bound)
    b.records.width k active pass
  have ax := bill.layout b.layout.cells b.layout.start
  rcases ans with ⟨t,start,here,paid,direct⟩ | ⟨reason,start,stop⟩
  case inr =>
    simp only [start,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact .stopped pass ax stop rfl
  simp only [start,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.after_writes ax pass ?_
  have few : ps.length < bound := by
    have := held_le_owes (c := c) (S := S) (P := P) (rt := rt) (b := fee + walkAdds C U)
      (a := readsAdds C U) W heap ps
    unfold held at this
    have length := R.rep.table.1.length_eq
    omega
  refine spec_bind (b.records.checked_id here paid R.rep.toWorldCore hp few b.layout) ?_
  rintro ⟨r,W1,state1⟩ ⟨xs1,ax1,a1⟩
  dsimp only at a1 ⊢
  rcases a1 with ⟨here1,paid1,call1⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped paid ax1 stop rfl
  simp only [try_id_eq,call1,uncurry,bind_ok]
  refine WorldEnded.after_writes ax1 paid ?_
  cases r with
  | Err err =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here1) (by simpa using paid1) rfl
  | Ok j =>
  simp only [bind_ok]
  obtain ⟨ps1,g1,hi⟩ := ((id_goes (gl := readsAdds C U) (P := P) (rt := rt)
    (b := fee + walkAdds C U) R hp).out call1).2 j rfl
  dsimp only at g1
  obtain ⟨met,seen⟩ := initial_closure (c := c) (S := S) (ps := ps1) (W := W1) direct
  have s1 := g1.size
  refine spec_bind (b.records.closure_meet b.layout V' calls g1.rest met hi hm
    (by unfold closeAdds owes at space;unfold owes at s1;omega) here1 paid1) ?_
  rintro ⟨r2,M2,W2,heap2,state2⟩ ⟨xs2,ax2,a2⟩
  dsimp only at a2 ⊢
  rcases a2 with ⟨here2,paid2,call2⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped paid1 ax2 stop rfl
  simp only [direct_meet,call2,uncurry,bind_ok]
  refine WorldEnded.after_writes ax2 paid1 ?_
  cases r2 with
  | Err err =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here2) (by simpa using paid2) rfl
  | Ok u =>
  simp only [bind_ok]
  obtain ⟨ps2,g2,met2⟩ := ((meet_goes (gl := readsAdds C U) V' g1.rest met hi hm).out call2).2 u rfl
  dsimp only at g2 met2
  have s2 := g2.size
  have g12 := g1.trans g2
  have seen2 : ClosureSeen M2 W2 := seen.next (meet_followed.out call2) g2.step.ways.length_le
  refine spec_bind (b.finish hU V calls globals g2.rest (g12.step.kind.trans kind) (g12.keyed K)
    met2 seen2 (by unfold closeAdds at space;omega) here2 paid2) ?_
  rintro ⟨r3,M3,W3,heap3,state3⟩ ⟨xs3,ax3,a3⟩
  dsimp only at a3 ⊢
  rcases a3 with ⟨here3,paid3,call3⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped paid2 ax3 stop rfl
  simp only [direct_finish,call3,uncurry,bind_ok]
  cases r3
  · simp only [bind_ok,spec_ok]
    exact .granted ax3 here3 paid3 rfl
  · simp only [WorldId.from_err,bind_ok,spec_ok]
    exact .granted ax3 here3 paid3 rfl

end Lemma.Ir.Execution
