module
public import Proofs.Machine.SweepChecks
public import Proofs.Machine.PlacedSize

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir.Execution
open Lemma.eval Lemma.Link.PlanRoom Lemma.Ir Lemma.Link.Lists

namespace Lemma.Machine

variable {M : Type} {host : storage.Storage M} {m : Lemma.Ir.Execution.Machine}
    {live : M → List Event → Prop} {word entry place : Usize}

theorem PlaceHost.member_places (b : PlaceHost host m live word entry place)
    (physical : StrictHost host m live) (width : m.bits = Usize.numBits)
    {prior : List Event} {state : M} (here : live state prior) (paid : Passed m prior)
    {ctx : eval.context.Ctx} (hI : GvInternAt ctx.program.exprs.nodes.val) {P : Program}
    (hp : ProgramRep ctx.program P) (hn : WfExprs ctx.program.exprs.nodes.val)
    (heap : eval.heap.Heap) (found : eval.machine.PlaceSet) (inst : Usize)
    {J : Instance} {D : Definition} {ps0 : List Place}
    (hD : P.definitions[J.definition]? = some D)
    (hw : WfHeap ctx.program.exprs.nodes.val heap) (hcs : CellsSmall heap)
    (hi : InstanceRep ctx.program.exprs.nodes.val heap inst.val J)
    (hps : PlaceSetRep ctx.program.exprs.nodes.val heap found ps0)
    (hnd : ps0.Nodup) {Bd : Nat} (hBd : heap.cells.val.length + Bd + 1 < Usize.max)
    (hBp : ps0.length + Bd < Usize.max)
    (hcard : ∀ l : List Place, l.Nodup → (∀ π ∈ l, π ∈ ps0 ∨ π ∈ memberPlacesS J D.members) →
      l.length ≤ ps0.length + Bd) :
    eval.machine.try_member_places (eval.cells.FrameBuffer.Blanket host)
        (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket outcome.Place host)
        ctx heap found inst state ⦃ z =>
      ∃ writes, SweepCost (heap.cells.val.length + Bd) (ps0.length + Bd) writes ∧
        match z.1 with
        | .Err reason => SC.WriteStop m (prior ++ writes) reason
        | .Ok _ => live z.2.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
          let r := (z.2.1,z.2.2.1)
          ∃ ps', PlaceSetRep ctx.program.exprs.nodes.val r.1 r.2 ps' ∧
            ps'.Nodup ∧ (∀ π, π ∈ ps' ↔ π ∈ ps0 ∨ π ∈ memberPlacesS J D.members) ∧
            HeapExtends heap r.1 ∧ WfHeap ctx.program.exprs.nodes.val r.1 ∧
            CellsSmall r.1 ∧ r.1.cells.val.length + ps0.length ≤ heap.cells.val.length + ps'.length ⦄ := by
  let writer := b.sweep physical width prior (heap.cells.val.length + Bd) _ hBp
  have start : writer.live state := ⟨[],.empty,by simpa using here,by simpa using paid⟩
  refine spec_mono (try_member_places_spec hI hp hn heap found inst hD hw hcs hi hps hnd hBd hBp hcard
    writer state start le_rfl le_rfl) ?_
  rintro ⟨result,h,set,next⟩ post
  cases result with
  | Err => exact post
  | Ok =>
    obtain ⟨⟨xs,cost,alive,pass⟩,meaning⟩ := post
    exact ⟨xs,cost,alive,pass,meaning⟩

theorem PlaceHost.size_places (b : PlaceHost host m live word entry place)
    (physical : StrictHost host m live) (width : m.bits = Usize.numBits)
    {prior : List Event} {state : M} (here : live state prior) (paid : Passed m prior)
    {ctx : eval.context.Ctx} {P : Program}
    (hp : ProgramRep ctx.program P) (sizes : SizeNodesRust ctx.program P) (hn : WfExprs ctx.program.exprs.nodes.val)
    (hTs : TablesRep ctx.program ctx.annotations ctx.tables)
    (heap : eval.heap.Heap) (places : eval.machine.PlaceSet) (inst : Usize)
    {J : Instance} {D : Definition} {ps0 : List Place}
    (hD : P.definitions[J.definition]? = some D)
    (hw : WfHeap ctx.program.exprs.nodes.val heap) (hcs : CellsSmall heap)
    (hi : InstanceRep ctx.program.exprs.nodes.val heap inst.val J)
    (hps : PlaceSetRep ctx.program.exprs.nodes.val heap places ps0)
    (hnd : ps0.Nodup) {Bd : Nat} (hBd : heap.cells.val.length + Bd + 1 < Usize.max)
    (hBp : ps0.length + Bd < Usize.max)
    (hcard : ∀ l : List Place, l.Nodup → (∀ π ∈ l, π ∈ ps0 ∨ π ∈ sizePlacesS J D) →
      l.length ≤ ps0.length + Bd) :
    eval.machine.try_size_places (eval.cells.FrameBuffer.Blanket host)
        (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket outcome.Place host)
        ctx heap places inst state ⦃ z =>
      ∃ writes, SweepCost (heap.cells.val.length + Bd) (ps0.length + Bd) writes ∧
        match z.1 with
        | .Err reason => SC.WriteStop m (prior ++ writes) reason
        | .Ok _ => live z.2.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
          let r := (z.2.1,z.2.2.1)
          ∃ ps', PlaceSetRep ctx.program.exprs.nodes.val r.1 r.2 ps' ∧
            ps'.Nodup ∧ (∀ π, π ∈ ps' ↔ π ∈ ps0 ∨ π ∈ sizePlacesS J D) ∧
            HeapExtends heap r.1 ∧ WfHeap ctx.program.exprs.nodes.val r.1 ∧
            CellsSmall r.1 ∧ r.1.cells.val.length + ps0.length ≤ heap.cells.val.length + ps'.length ⦄ := by
  let writer := b.sweep physical width prior (heap.cells.val.length + Bd) _ hBp
  have start : writer.live state := ⟨[],.empty,by simpa using here,by simpa using paid⟩
  refine spec_mono (try_size_places_spec hp sizes hn hTs heap places inst hD hw hcs hi hps hnd hBd hBp hcard
    writer state start le_rfl le_rfl) ?_
  rintro ⟨result,h,set,next⟩ post
  cases result with
  | Err => exact post
  | Ok =>
    obtain ⟨⟨xs,cost,alive,pass⟩,meaning⟩ := post
    exact ⟨xs,cost,alive,pass,meaning⟩

end Lemma.Machine
