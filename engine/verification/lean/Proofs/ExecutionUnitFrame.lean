module
public import Proofs.ExecutionThunks
public import Proofs.ExecutionStrict
public import Proofs.F1.Units
public import Specification.Ir.MeasuredStorage

/-! A unit can read a size only from an instance. A repeated instance
can contribute another read without allocating another frame. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom F1

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {ctx : context.Ctx}
    {bound stride count : Nat}

abbrev SizePlacesCost (bound stride count : Nat) :=
  SizePlaceWrites (Collection bound 0 8) stride count

theorem SizePlacesCost.layout {bits events}
    (record : SizePlacesCost bound stride count events)
    (bytes : stride ≤ 16) (room : count * 16 < 2 ^ (bits - 1))
    (cells : (bound + 1) * 96 < 2 ^ (bits - 1))
    (items : 65536 * 8 < 2 ^ (bits - 1)) : Addressable bits events := by
  obtain ⟨rest,rfl,paid⟩ := record
  apply Addressable.append
  · have := lt_of_le_of_lt (Nat.mul_le_mul_left count bytes) room
    unfold freshEvents
    split <;> simp [Addressable, *]
  · clear room
    induction paid with
    | empty => simp [Addressable]
    | next _ charge _ ih => exact (charge.layout cells (by omega)).append ih

abbrev directFrames := plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer

theorem StrictHost.unit_frame (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (room : h.cells.val.length + 2 ≤ Usize.max) (small : h.cells.val.length ≤ bound)
    {nm : Usize × Usize} {o : outcome.Outcome} {place : Option outcome.Place}
    (ordinary : units.size_place directFrames ctx h nm o () = ok (.Ok place,out,())) :
    ∃ writes, Collection bound 0 8 writes ∧ ∃ next,
      (units.size_place (cells.FrameBuffer.Blanket host) ctx h nm o state = ok (.Ok place,out,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, units.size_place (cells.FrameBuffer.Blanket host) ctx h nm o state =
        ok (.Err reason,h,next) ∧ GrowthStop m (prior ++ writes) reason := by
  unfold units.size_place at ordinary ⊢
  cases o with
  | Violation v =>
    cases ok_injective ordinary
    exact ⟨[],.empty,state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩
  | Val v =>
    obtain ⟨opt,read,ordinary⟩ := (bind_eq_ok ..).mp ordinary
    simp only [read,bind_ok]
    cases opt with
    | none =>
      cases ok_injective ordinary
      exact ⟨[],.empty,state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩
    | some j =>
      simp only [
        plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer.frame,Std.bind_assoc] at ordinary
      obtain ⟨⟨frame,dst⟩,create,after⟩ := (bind_eq_ok ..).mp ordinary
      obtain ⟨events,cost,next,attempt⟩ := b.collect.single (length := 0)
        (d := .FrameRoot j none) width here paid trivial room small create
      refine ⟨_,cost,next,?_⟩
      rcases attempt with ⟨made,live',passed⟩ | ⟨reason,failed,stop⟩
      · simp only [cells.FrameBuffer.Blanket.frame,
          heap.Heap.try_frame,made,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at after ⊢
        obtain ⟨expr,lookup,result⟩ := (bind_eq_ok ..).mp after
        cases ok_injective result
        exact .inl ⟨by rw [lookup,bind_ok],live',passed⟩
      · refine .inr ⟨reason,?_,stop⟩
        simp [cells.FrameBuffer.Blanket.frame,
          heap.Heap.try_frame,failed,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]

end Lemma.Ir.Execution
