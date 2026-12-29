module
public import Generated.Funs
public import Proofs.Query.NegativeProbe

@[expose] public section
open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Link.QueryContract

open Lemma.Ir Lemma.Ir.Execution.Inspection Lemma.eval plan.occurrences.Direct.Insts

variable {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {memo : outcome.Memo}
    {es : List Entry} {place : outcome.Place} {π : Place} {i : Usize}

theorem select_required {scan : Bool} (dispatch : query.inspection.use_scan ctx memo place.expr = ok scan)
    (found : outcome.Memo.index_of memo place = ok (some i)) :
    eval.required_keys ctx heap memo place =
      (if scan then do
        let (r,h,_) ← query.inspection.try_inspection Lemma_irEvalTableIndexBuffer
          Lemma_irEvalCellsFrameBuffer Lemma_irEvalStepsApplicationBuffer
          (Lemma_irPlanPremisesTableBuffer Bool) ctx heap memo i ()
        ok (r,h)
      else do
        let nothing ← request.Request.new
        let c ← eval.accepting ctx nothing
        let w ← query.world.World.new c .Accepting
        let (r,_,h) ← query.dependencies ctx w heap memo i
        ok (r,h)) := by
  unfold eval.required_keys
  simp only [found,bind_ok,dispatch]

theorem select_checked {M : Type} (host : storage.Storage M) (state : M)
    {scan : Bool} (dispatch : query.inspection.use_scan ctx memo place.expr = ok scan)
    (found : outcome.Memo.index_of memo place = ok (some i)) :
    eval.query.try_required_keys host ctx heap memo place state =
      (if scan then query.inspection.try_inspection (table.IndexBuffer.Blanket host)
        (cells.FrameBuffer.Blanket host) (steps.ApplicationBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket Bool host) ctx heap memo i state
      else do
        let nothing ← request.Request.new
        let c ← eval.accepting ctx nothing
        let (r,t) ← query.world.World.try_new (table.IndexBuffer.Blanket host)
          (stacks.VisitBuffer.Blanket host) (plan.typing.Slot.Blanket query.ways.Way host)
          c .Accepting state
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue w =>
          let (r1,_,h,u) ← query.machine.dependencies (query.machine.RequiredBuffer.Blanket host)
            (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
            (plan.premises.TableBuffer.Blanket _ host) (steps.ApplicationBuffer.Blanket host)
            ctx w heap memo i t
          ok (r1,h,u)
        | .Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            query.machine.RequiredKeys (core.convert.FromSame storage.Stop) residual
          ok (r1,heap,t)) := by
  unfold eval.query.try_required_keys
  simp only [found,bind_ok,dispatch]
  rfl

theorem located (hin : QueryInputs ctx heap c memo es place π) :
    ∃ i e, outcome.Memo.index_of memo place = ok (some i) ∧ es[i.val]? = some e ∧ e.place = π := by
  obtain ⟨o,found,matchEntry⟩ := spec_imp_exists
    (Lemma.Machine.index_of_spec hin.wf.1.1 hin.wf.2.2.1 hin.memo hin.place)
  cases o with
  | none =>
    obtain ⟨e,he,hp⟩ := hin.entry
    exact absurd hp (matchEntry.1.mp rfl e he)
  | some i =>
    obtain ⟨e,get,eq⟩ := matchEntry.2 i rfl
    exact ⟨i,e,found,get,eq⟩

theorem entry_small (hin : QueryInputs ctx heap c memo es place π) :
    ∀ a ∈ es, a.place.expr.strictParts.length ≤ Usize.max := by
  intro a ha
  have good := (CleanEntry.entry_round hin.setup hin.total (O := fun _ _ => False)
    (E := fun _ _ => False) ha).1
  have parts := QueryTop.goodParts (w := Late.round c c.rowDepth (fun _ _ => False)
    (fun _ _ => False)) hin.representable.1 good
  exact (QueryTop.strictParts_le_parts _).trans (parts.trans (by have := partRoom_eq; omega))

theorem report_base (ordinary : probe π.expr = false) :
    ReportedRequired c c.ann π = RequiredByForm c c.ann π := by
  obtain ⟨Φ,x⟩ := π
  cases x <;> try rfl
  all_goals try contradiction
  simp only [probe] at ordinary
  ext k
  simp [ReportedRequired,ordinary]

theorem report_probe (inspects : probe π.expr = true) :
    ReportedRequired c c.ann π = InspectionRequired c.prog π := by
  obtain ⟨Φ,x⟩ := π
  cases x <;> try contradiction
  case prim op args =>
    simp only [probe] at inspects
    ext k
    simp [ReportedRequired,inspects]
  ext k
  constructor
  · exact InspectionRequired.inspect
  · intro h
    cases h with
    | inspect operand => exact operand
    | strict part _ => simp [Expr.strictParts,Expr.bodyOp?] at part

end Lemma.Link.QueryContract
