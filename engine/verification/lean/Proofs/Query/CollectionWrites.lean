module
public import Proofs.Query.WorldInsts
public import Proofs.Query.RuleUnits
public import Proofs.Query.KeyFieldWrites
public import Proofs.Query.KeyTopWrites
public import Proofs.ExecutionAmounts

/-! Host-backed collection of instances and supplied unit factors. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval QueryTable WorldEnsure RecordJoin

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {stride : Usize} {h : heap.Heap}

/-- The destination is bounded by the distinct instance values in the source.
A refusal preserves the entire prefix of the caller's allocation history. -/
theorem SlotsAt.checked_instances (slots : SlotsAt Usize host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {nodes : List ir.program.Node} {r : query.table.Rep} {a : ARep}
    (rep : RepRep nodes h r a) (space : a.parts.insts.length * stride.val < 2 ^ (m.bits - 1)) :
    query.world.try_insts_of (plan.typing.Slot.Blanket Usize host) h r state ⦃ z =>
      (∃ out, z.1 = .Ok out ∧ ScanActive m live prior z.2 ∧
        List.Forall₂ (fun x J => InstanceRep nodes h x.val J) out.val a.parts.insts ∧
        out.val.length ≤ h.cells.val.length) ∨
      ∃ reason, z.1 = .Err reason ∧ ScanDenied m prior z.2 reason ⦄ := by
  have room := (QuerySearch.repRep_insts_le rep).trans (alloc.vec.Vec.len_ineq h.cells)
  exact insts_checked _ rep _ _ state (.start here paid) (slots.key_store width room space)

/-- Collect the supplied amounts first. Their actual writes precede all
factor writes, including when a later factor is refused. -/
theorem StrictHost.checked_named (b : StrictHost host m live)
    (slots : SlotsAt NamedUnit host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {ctx : context.Ctx} {id : Usize} {rv : ReqVal}
    (rep : ReqValRep ctx.request.values.val h id.val rv) (fit : ReqStepRoom rv)
    (ids : rv.cost * 8 < 2 ^ (m.bits - 1))
    (units : rv.factorsRead.length * stride.val < 2 ^ (m.bits - 1)) :
    query.world.try_named (plan.typing.Slot.Blanket Usize host)
      (plan.typing.Slot.Blanket NamedUnit host) ctx id state ⦃ z =>
      (∃ out, z.1 = .Ok out ∧ ScanActive m live prior z.2 ∧
        List.Forall₂ (NamedRep h) out.val rv.factorsRead) ∨
      ∃ reason, z.1 = .Err reason ∧ ScanDenied m prior z.2 reason ⦄ := by
  obtain ⟨am,collect,ys,ham,meaning⟩ :=
    spec_imp_exists (Lemma.Machine.amounts_factors_spec rep fit)
  obtain ⟨xs,cost,t,run⟩ := b.amount_ids width here paid rep fit (le_refl _) collect
  have fits := cost.layout (le_refl _) ids
  unfold query.world.try_named
  rcases run with ⟨call,next,pass⟩ | ⟨reason,call,stop⟩
  · have active : ScanActive m live prior t := ⟨xs,fits,next,pass⟩
    have room := factorsRead_length fit
    simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    rw [← meaning] at units room ⊢
    exact named_loop_spec (slots.key_store width (by omega) units) (by omega)
      ctx.request am ys ham (le_refl _) t active
  · rw [call]
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact .inr ⟨reason,rfl,xs,fits,stop⟩

end Lemma.Ir.Execution
