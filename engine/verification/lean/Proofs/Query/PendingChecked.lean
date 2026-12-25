module
public import Proofs.Query.PendingSelect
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


theorem pending_empty
    (start : query.machine.Machine.try_new QueryTable.directIds .Pending () = ok (.Ok mach,())) :
    IdSetRep mach.out.places [] ∧ mach.work.val = [] ∧ mach.out.givens.val = [] ∧ mach.out.closure = .Pending := by
  obtain ⟨ids,new,his⟩ := spec_imp_exists idSet_new_spec
  obtain ⟨t,tnew,ht,hw⟩ := spec_imp_exists TableSpec.new_spec
  simp only [query.machine.Machine.try_new,direct_new_ids,new,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,Lemma_irEvalTableIndexBuffer.index,tnew] at start
  cases ok_injective start
  exact ⟨his,rfl,rfl,rfl⟩

def PendingSolver (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (C : Caps) (ctx : context.Ctx) (nodes : List ir.program.Node) (c : Ctx) (S : Start)
    (P : Nat) (rt : Rate) (fee bound : Nat) (π : Place) : Prop :=
  ∀ {state : M} {prior : List Event} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {p : eval.outcome.Place}, Rest C ctx nodes c S W heap ps →
    W.kind = .Widening → Keyed c W → PlaceRep nodes heap p π →
    18 * (owed c S P rt fee W heap ps + viabilityAllowance P C.insts + 1) + 1 ≤ bound →
    live state prior → Passed m prior → SolverRun host m live W heap p false state prior

set_option maxHeartbeats 2500000 in
theorem ClosureHost.pending (b : ClosureHost host m live word entry place flag record row stride bound)
    (hU : UnitsCap ctx U) (V : WideEnv C ctx nodes c S P rt fee)
    (calls : VisitCalls host m live C ctx nodes c S P rt bound)
    (globals : ClosureGlobals host m live C ctx nodes c S P rt fee U bound)
    (R : Rest C ctx nodes c S W heap ps) (kind : W.kind = .Widening) (K : Keyed c W)
    {es : List Entry} {e : Entry} (hT : TotalLaw c es) (he : e ∈ es)
    (ready : WideReady C ctx nodes c S P)
    (solve : PendingSolver host m live C ctx nodes c S P rt (fee + walkAdds C U) bound e.place)
    (hp : PlaceRep nodes heap pi e.place) (hm : Late.MadeP (wide c) c.ann S e.place)
    (space : 18 * (owes c S P rt (fee + walkAdds C U) (readsAdds C U) W heap ps +
      pendingCost c e.place P C.insts + unitAdds C (walkAdds C U) + 1) + 1 ≤ bound)
    (active : live state prior) (pass : Passed m prior) :
    query.machine.try_viable_pending (query.machine.ClosureBuffer.Blanket host)
      (query.machine.RequiredBuffer.Blanket host) W heap pi state ⦃ r =>
      WorldEnded m live prior id (query.machine.viable_pending W heap pi)
        (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  have V' := V.mono (Nat.le_add_right fee (walkAdds C U))
  unfold query.machine.viable_pending query.machine.try_viable_pending
  obtain ⟨xs,bill,mid,ans⟩ := b.records.merge.start_closure (bound := bound)
    b.records.width .Pending active pass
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
  obtain ⟨empty,work,givens,closure⟩ := pending_empty direct
  have seen := (initial_closure (c := c) (S := S) (ps := ps1) (W := W1) direct).2
  have s1 := g1.size
  refine spec_bind (b.records.closure_follows (mach := t) b.layout V' calls g1.rest hi hm
    (by unfold pendingCost owes at space;unfold owes at s1;omega) here1 paid1) ?_
  rintro ⟨r2,W2,heap2,state2⟩ ⟨xs2,ax2,a2⟩
  dsimp only at a2 ⊢
  rcases a2 with ⟨here2,paid2,call2⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped paid1 ax2 stop rfl
  simp only [direct_follows,call2,uncurry,bind_ok]
  refine WorldEnded.after_writes ax2 paid1 ?_
  cases r2 with
  | Err err =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here2) (by simpa using paid2) rfl
  | Ok u =>
  simp only [bind_ok]
  obtain ⟨ps2,g2⟩ := ((follows_goes (gl := readsAdds C U) V' g1.rest hi hm).out call2).2 u rfl
  dsimp only at g2
  cases u
  case false =>
    simp only [Bool.false_eq_true,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here2) (by simpa using paid2) rfl
  simp only [↓reduceIte]
  have follows := (post_spec (follows_spec V.setup hT he V.rep V.step g1.rest.rep
    g1.rest.wf closure hi Reaches.here)).out call2
  obtain ⟨ps2',st,done,follow⟩ := follows
  have present : MayBePresent (c.widening c.ann) e.place := follow.mp rfl
  simp only [pendingCost,ite_eq_left present] at space
  obtain rfl := places_unique st.rep.table g2.rest.rep.table
  have g12 := g1.trans g2
  have s12 := g12.size
  have one : 1 ≤ P := V.places (gs := [e.place]) (by simp) fun ρ h => by
    rw [List.mem_singleton.mp h]; exact hm
  have slack := viability_le_selection (i := C.insts) one
  have room : 18 * (owed c S P rt (fee + walkAdds C U) W2 heap2 ps2 +
      viabilityAllowance P C.insts + 1) + 1 ≤ bound := by
    unfold owes at space s12; omega
  have h2 := QueryWays.pre_get g2.step.places hi
  refine spec_bind (b.records.select_run b.layout V' calls ready hT he g2.rest h2 hm (done rfl)
    empty work givens (seen.next rfl g2.step.ways.length_le) room paid2
    (fun p loc => solve g2.rest (g12.step.kind.trans kind) (g12.keyed K) loc room here2 paid2)) ?_
  rintro ⟨r3,M3,W3,heap3,state3⟩ ⟨⟨xs3,ax3,a3⟩,seen3⟩
  dsimp only at a3 seen3 ⊢
  rcases a3 with ⟨here3,paid3,call3⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped paid2 ax3 stop rfl
  unfold dropClosureHost at call3
  obtain ⟨⟨r',t',w',g',⟨⟩⟩,run,endCall⟩ := (HeapSpec.bind_eq_ok ..).mp call3
  cases ok_injective endCall
  simp only [run,uncurry,bind_ok]
  refine WorldEnded.after_writes ax3 paid2 ?_
  cases r3 with
  | Err err =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here3) (by simpa using paid3) rfl
  | Ok u =>
  simp only [bind_ok]
  obtain ⟨ps3,g3,met3⟩ := ((select_goes (gl := readsAdds C U) (e := e) ready V' g2.rest h2 hm
    (M := t) (done rfl) empty work givens).out run).2 u rfl
  dsimp only [selectionResult] at g3 met3
  have s3 := g3.size
  have g123 := g12.trans g3
  refine spec_bind (b.finish hU V calls globals g3.rest (g123.step.kind.trans kind) (g123.keyed K)
    met3 (seen3 u rfl) (by omega) here3 paid3) ?_
  rintro ⟨r4,M4,W4,heap4,state4⟩ ⟨xs4,ax4,a4⟩
  dsimp only at a4 ⊢
  rcases a4 with ⟨here4,paid4,call4⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped paid3 ax4 stop rfl
  simp only [direct_finish,call4,uncurry,bind_ok]
  cases r4
  · simp only [bind_ok,spec_ok]
    exact .granted ax4 here4 paid4 rfl
  · simp only [WorldId.from_err,bind_ok,spec_ok]
    exact .granted ax4 here4 paid4 rfl

end Lemma.Ir.Execution
