module
public import Proofs.Query.RustSearchMember
public import Proofs.ExecutionUnitFrame
public import Proofs.ExecutionUnitColumns
public import Proofs.Memo.Denial

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open QuerySearch QueryTable PlanRoom Lemma.eval Lemma.eval.query.astep

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {place : Usize}

/-- The slice belongs to the operand. Only the destination needs a vector.
A new frame costs one cell, and every preceding write stays visible to
the decision for the next instance. -/
theorem StrictHost.project_places (b : StrictHost host m live) {ctx : eval.context.Ctx} {P : Program} (hp : ProgramRep ctx.program P)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hI : Lemma.Machine.GvInternAt ctx.program.exprs.nodes.val) {heap : eval.heap.Heap}
    (hw : WfHeap ctx.program.exprs.nodes.val heap) (hcs : CellsSmall heap)
    {l : Usize} {lab : Nat} (hl : NatRep l lab)
    {insts : Slice Usize} {js : List Instance}
    (hi : List.Forall₂ (fun i j => ValueRep ctx.program.exprs.nodes.val heap i.val (.inst j))
      insts.val js)
    (hmem : ∀ j ∈ js, ∃ ρ, memberPlace P lab j = some ρ)
    (hroom : heap.cells.val.length + js.length + 2 ≤ Usize.max)
    (fresh : FreshHost outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (capacity : (heap.cells.val.length + js.length + 1) * 96 < 2 ^ (m.bits - 1))
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (fits : js.length * place.val < 2 ^ (m.bits - 1)) :
    eval.query.astep.project_places (cells.FrameBuffer.Blanket host)
      (plan.premises.TableBuffer.Blanket outcome.Place host) ctx heap l insts state ⦃ r =>
      ∃ xs, Addressable m.bits xs ∧
        ((live r.2.2 (prior ++ xs) ∧ Passed m (prior ++ xs) ∧
          eval.query.astep.project_places plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer eval.outcome.Place) ctx heap l insts () = ok (r.1,r.2.1,()) ∧
          HeapExtends heap r.2.1 ∧ WfHeap ctx.program.exprs.nodes.val r.2.1 ∧
          CellsSmall r.2.1 ∧ r.2.1.cells.val.length ≤ heap.cells.val.length + js.length ∧
          ∃ v πs, r.1 = .Ok v ∧ List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) v.val πs ∧
            List.Forall₂ (fun j ρ => memberPlace P lab j = some ρ) js πs) ∨
        ∃ reason, r.1 = .Err reason ∧ GrowthStop m (prior ++ xs) reason ∧
          reason = .Refused ∧ ∃ before bytes after, xs = before ++ .allocate bytes :: after ∧
            m.grants (prior ++ before) bytes = false) ⦄ := by
  let active (s : M) := ∃ xs, Addressable m.bits xs ∧ live s (prior ++ xs) ∧ Passed m (prior ++ xs)
  let denied (_ : M) (reason : storage.Stop) :=
    ∃ xs, Addressable m.bits xs ∧ GrowthStop m (prior ++ xs) reason
  have space : Addressable m.bits (freshEvents js.length place.val) := by
    by_cases zero : js.length = 0 <;> simp [Addressable,freshEvents,zero,fits]
  have len : insts.len.val = js.length := by simpa using hi.length_eq
  obtain ⟨mid,attempt⟩ := fresh_column fresh width here paid insts.len
  rw [len] at attempt
  simp only [eval.query.astep.project_places,
    plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  rcases attempt with ⟨call,ready,passed⟩ | ⟨reason,call,stop⟩
  case inr =>
    simp [call,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,spec_ok]
    obtain ⟨rfl,pre,n,rest,eq,bad⟩ := stop.denied paid space
    rw [eq] at space stop
    exact ⟨pre,n,rest,space,rfl,stop,bad⟩
  simp only [call,bind_ok,uncurry]
  refine spec_mono (member_places_spec hp hT hI hw hcs hl hi hmem hroom _ mid active denied
    ⟨_,space,ready,passed⟩ ?_) ?_
  · rintro s h j id dst ⟨xs,cx,alive,pass⟩ lt frame
    obtain ⟨ys,bill,next,res⟩ := b.collect.single (length := 0)
      (d := .FrameRoot j (some l)) width alive pass trivial (by omega) (Nat.le_of_lt lt) frame
    have cost := cx.append (bill.layout capacity items)
    refine ⟨next,?_⟩
    rcases res with ⟨save,a,g⟩ | ⟨reason,save,stop⟩
    · exact .inl ⟨by simp [cells.FrameBuffer.Blanket.frame,Lemma.eval.heap.Heap.try_frame,save],
        _,cost,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩
    · exact .inr ⟨reason,h,by simp [cells.FrameBuffer.Blanket.frame,Lemma.eval.heap.Heap.try_frame,save],
        _,cost,by rwa [← List.append_assoc]⟩
  · rintro r (⟨⟨xs,cx,alive,pass⟩,ok⟩ | ⟨reason,eq,xs,cx,stop⟩)
    · exact ⟨_,cx,.inl ⟨alive,pass,ok⟩⟩
    · exact ⟨_,cx,.inr ⟨reason,eq,stop,stop.denied paid cx⟩⟩

end Lemma.Ir.Execution
