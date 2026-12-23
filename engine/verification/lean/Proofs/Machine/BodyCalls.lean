module
public import Proofs.Machine.BodyChecks
public import Proofs.Machine.PlacedAdd

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir.Execution
open Lemma.eval Lemma.Link.PlanRoom Lemma.Ir Lemma.Link.Lists

namespace Lemma.Machine

variable {M : Type} {host : storage.Storage M} {m : Lemma.Ir.Execution.Machine}
    {live : M → List Event → Prop} {word entry place : Usize}

theorem PlaceHost.add_bodies (bhost : PlaceHost host m live word entry place)
    (physical : StrictHost host m live) (width : m.bits = Usize.numBits)
    {prior : List Event} {state : M} (here : live state prior) (paid : Passed m prior)
    {nodes : List ir.program.Node} (hn : WfExprs nodes)
    (heap : eval.heap.Heap) (frame op b v n : Usize) {Φ : Frame} {e B : Expr} {w : Value}
    {ts : List Thunk} (places : eval.machine.PlaceSet) {ps0 : List Place}
    (hw : WfHeap nodes heap)
    (hΦ : FrameRep nodes heap frame.val Φ) (hop : ExprRep nodes op.val e)
    (hb : ExprRep nodes b.val B) (hv : ValueRep nodes heap v.val w)
    (hts : w.asList? = some ts) (hnl : n.val = ts.length)
    (hroom : heap.cells.val.length + 3 * ts.length + 3 < Usize.max)
    (hps : PlaceSetRep nodes heap places ps0) (hnd : ps0.Nodup)
    (hpsroom : ps0.length + ts.length < Usize.max) :
    eval.machine.add_bodies (steps_lists.MapBuffer.Blanket host)
        (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket outcome.Place host)
        heap places ⟨frame,op⟩ b v n state ⦃ z =>
      ∃ writes, SweepCost (heap.cells.val.length + 3 * ts.length) (ps0.length + ts.length) writes ∧
        match z.1 with
        | .Err reason => SC.WriteStop m (prior ++ writes) reason
        | .Ok _ => live z.2.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
          let r := (z.2.1,z.2.2.1)
          Grew nodes heap r.1 (3 * ts.length) ∧
          ∃ ps', PlaceSetRep nodes r.1 r.2 ps' ∧ ps'.Nodup ∧ ps'.length ≤ ps0.length + ts.length ∧
            ∀ π, π ∈ ps' ↔ π ∈ ps0 ∨ ElemPlaces Φ e B ts ts.length π ⦄ := by
  let writer := bhost.bodies physical width prior (heap.cells.val.length + 3 * ts.length) _ hpsroom
  have start : writer.live state := ⟨[],.empty,by simpa using here,by simpa using paid⟩
  unfold eval.machine.add_bodies
  refine spec_mono (element_loop_spec hn heap frame op b v n places hw hΦ hop hb hv hts hnl
    hroom hps hnd hpsroom writer state start) ?_
  rintro ⟨result,h,set,next⟩ post
  cases result with
  | Err => exact post
  | Ok =>
    obtain ⟨⟨xs,cost,alive,pass⟩,meaning⟩ := post
    exact ⟨xs,cost,alive,pass,meaning⟩

end Lemma.Machine
