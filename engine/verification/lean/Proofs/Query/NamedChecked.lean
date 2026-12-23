module
public import Proofs.Query.CollectionWrites
public import Proofs.Query.FollowChecked
public import Proofs.Query.RuleNamed
public import Proofs.Query.UnitLoopChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval WorldEnsure Lemma.Machine

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {stride : Usize} {h : heap.Heap}
    {nodes : List ir.program.Node}

/-- The checked scan retains the path identifiers of the direct scan, even
when several amounts name the same unit. -/
theorem StrictHost.named_eq (b : StrictHost host m live)
    (slots : SlotsAt NamedUnit host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {ctx : context.Ctx} {id : Usize} {rv : ReqVal} (wf : WfHeap nodes h)
    (rep : ReqValRep ctx.request.values.val h id.val rv) (fit : ReqStepRoom rv)
    (ids : rv.cost * 8 < 2 ^ (m.bits - 1))
    (units : rv.factorsRead.length * stride.val < 2 ^ (m.bits - 1)) :
    query.world.try_named (plan.typing.Slot.Blanket Usize host)
      (plan.typing.Slot.Blanket NamedUnit host) ctx id state ⦃ z =>
      (∃ out, z.1 = .Ok out ∧ ScanActive m live prior z.2 ∧
        query.world.try_named (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) ctx id () =
          ok (.Ok out, ()) ∧ List.Forall₂ (NamedRep h) out.val rv.factorsRead) ∨
      ∃ reason, z.1 = .Err reason ∧ ScanDenied m prior z.2 reason ⦄ := by
  refine spec_mono (b.checked_named slots width here paid rep fit ids units) ?_
  rintro z (⟨out,okOut,active,hout⟩ | stop)
  · obtain ⟨_,call,direct,rfl,hd⟩ := spec_imp_exists (named_spec ctx rep fit)
    have eq : direct = out := by
      apply alloc.vec.Vec.ext
      refine forall₂_fun (R := fun f e => NamedRep h e f) ?_ hd.flip hout.flip
      intro f a b ha hb
      exact Prod.ext (UScalar.eq_of_val_eq (given_pathRep_inj wf ha.1 hb.1))
        (Prod.ext (UScalar.eq_of_val_eq (ha.2.1.1.trans hb.2.1.1.symm))
          (UScalar.eq_of_val_eq (ha.2.2.1.trans hb.2.2.1.symm)))
    subst direct
    exact .inl ⟨out,okOut,active,call,hout⟩
  · exact .inr stop

end Lemma.Ir.Execution
