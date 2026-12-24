module
public import Proofs.Query.ClosureChecked
public import Proofs.Query.ClosureGlobals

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
theorem ClosureHost.close_result (b : ClosureHost host m live word entry place flag record row stride bound)
    (hU : UnitsCap ctx U) (V : WideEnv C ctx nodes c S P rt fee)
    (calls : VisitCalls host m live C ctx nodes c S P rt bound)
    (globals : ClosureGlobals host m live C ctx nodes c S P rt fee U bound)
    (R : Rest C ctx nodes c S W heap ps) (kind : W.kind = .Widening) (K : Keyed c W)
    {es : List Entry} {e : Entry} (total : TotalLaw c es) (root : e ∈ es)
    (hp : PlaceRep nodes heap pi e.place) (hm : Late.MadeP (wide c) c.ann S e.place)
    (k : query.machine.Closure)
    (room : owes c S P rt (fee + walkAdds C U) (readsAdds C U) W heap ps + closeAdds P ≤ stepRoom)
    (space : 18 * (owes c S P rt (fee + walkAdds C U) (readsAdds C U) W heap ps +
      closeAdds P + unitAdds C (walkAdds C U) + 1) + 1 ≤ bound)
    (active : live state prior) (pass : Passed m prior) :
    query.machine.try_close (query.machine.ClosureBuffer.Blanket host) W heap pi k state ⦃ r =>
      ∃ writes, Addressable m.bits writes ∧
        ((live r.2.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
          query.machine.close W heap pi k = ok (r.1,r.2.1,r.2.2.1) ∧
          ∃ cl ps', r.1 = .Ok cl ∧ cl.givens.val.length ≤ P ∧
            CloseCalls.WStep nodes c W heap ps r.2.1 r.2.2.1 ps' ∧
            ClosedRep c W.ctx.request.values.val r.2.2.1 ps' k e.place cl) ∨
         (r.1 = .Err .Refused ∧ GrowthStop m (prior ++ writes) .Refused ∧
           ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
             m.grants (prior ++ before) bytes = false)) ⦄ := by
  refine spec_mono (b.close hU V calls globals R kind K hp hm k space active pass) ?_
  rintro ⟨res,t,g,next⟩ ⟨writes,fit,ans⟩
  refine ⟨writes,fit,?_⟩
  dsimp only at ans ⊢
  rcases ans with ⟨here,paid,direct⟩ | ⟨reason,err,stop,rfl,denial⟩
  case inr => exact .inr ⟨err,stop,denial⟩
  have work := (close_goes hU V R kind K hp hm k).out direct
  cases res with
  | Err err => exact (Nat.not_lt_of_ge room work.1).elim
  | Ok cl =>
    have spec := (post_spec (close_full_spec V.setup total root V.rep V.step R.rep kind R.wf k rfl hp)).out direct
    obtain ⟨ps',step,closed⟩ := spec
    exact .inl ⟨here,paid,direct,cl,ps',rfl,(work.2 cl rfl).1,step,closed⟩

end Lemma.Ir.Execution
