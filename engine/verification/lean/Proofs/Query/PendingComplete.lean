module
public import Proofs.Query.RequiredWideSolve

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

/-- The direct work bound rules out index exhaustion. The checked closure
    either returns the same represented closure or exhibits the allocation
    the host actually denied after this call's successful prefix. -/
theorem ClosureHost.checked_pending (b : ClosureHost host m live word entry place flag record row stride bound)
    (hU : UnitsCap ctx U) (V : WideEnv C ctx nodes c S P rt fee)
    (calls : VisitCalls host m live C ctx nodes c S P rt bound)
    (globals : ClosureGlobals host m live C ctx nodes c S P rt fee U bound)
    (R : Rest C ctx nodes c S W heap ps) (kind : W.kind = .Widening) (K : Keyed c W)
    {es : List Entry} {e : Entry} (total : TotalLaw c es) (root : e ∈ es)
    (hp : PlaceRep nodes heap pi e.place) (hm : Late.MadeP (wide c) c.ann S e.place)
    (ready : WideReady C ctx nodes c S P)
    {keySize : Usize} (keys : SlotsAt query.machine.KeySet host m live keySize)
    (bytes : bound * keySize.val < 2 ^ (m.bits - 1))
    (fresh : FreshHost eval.outcome.Place host m live place)
    (parts : NodesWithin nodes c.prog needLen bound)
    (room : owes c S P rt (fee + walkAdds C U) (readsAdds C U) W heap ps + pendingCost c e.place P C.insts ≤ stepRoom)
    (space : 18 * (owes c S P rt (fee + walkAdds C U) (readsAdds C U) W heap ps +
      pendingCost c e.place P C.insts + unitAdds C (walkAdds C U) + 1) + 1 ≤ bound)
    (active : live state prior) (pass : Passed m prior) :
    query.machine.try_viable_pending (query.machine.ClosureBuffer.Blanket host)
      (query.machine.RequiredBuffer.Blanket host) W heap pi state ⦃ r =>
      ∃ writes, Addressable m.bits writes ∧
        ((live r.2.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
          query.machine.viable_pending W heap pi = ok (r.1,r.2.1,r.2.2.1) ∧
          ∃ cl ps', r.1 = .Ok cl ∧ cl.1.givens.val.length ≤ P ∧
            CloseCalls.WStep nodes c W heap ps r.2.1 r.2.2.1 ps' ∧
            ClosedOver c W.ctx.request.values.val r.2.2.1 ps' .Pending (Visited c e.place) cl.1 ∧
            Retained nodes c e.place r.2.1 r.2.2.1 ps' cl.2) ∨
         (r.1 = .Err .Refused ∧ GrowthStop m (prior ++ writes) .Refused ∧
           ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
             m.grants (prior ++ before) bytes = false)) ⦄ := by
  refine b.pending_result hU V calls globals R kind K total root hp hm ready ?_ room space active pass
  have B : RequiredHost host m live word entry place flag record row keySize bound :=
    ⟨b.records,b.layout,keys,bytes⟩
  obtain ⟨k,E⟩ := ready
  intro state1 prior1 W1 heap1 ps1 p1 R1 kind1 K1 hp1 room1 here1 paid1
  exact B.wide_solve b.strict b.items fresh (V.mono (Nat.le_add_right fee (walkAdds C U))) rfl E
    calls parts (fun _ h => h) hm R1 kind1 K1 hp1 room1 here1 paid1

end Lemma.Ir.Execution
