module
public import Proofs.Machine.ScanChecks
public import Proofs.Machine.SweepChecks
public import Proofs.Machine.ScanCore
public import Proofs.Machine.PlacedFrom

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir.Execution
open Lemma.eval Lemma.Link.PlanRoom Lemma.Ir

namespace Lemma.Ir.Execution

theorem MergeWrites.mono {a b xs} (trace : MergeWrites a xs) (le : a ≤ b) :
    MergeWrites b xs := by
  induction trace with
  | empty => exact .empty
  | reserve small few => exact .reserve small (few.trans le)
  | start h => exact .start h
  | mark ws es few => exact .mark ws es (few.trans_le le)
  | push ws few => exact .push ws (few.trans_le le)
  | append _ _ left right => exact .append left right

end Lemma.Ir.Execution

namespace Lemma.Machine

theorem PlaceWrites.mono {a b xs} (trace : PlaceWrites a xs) (le : a ≤ b) :
    PlaceWrites b xs := by
  induction trace with
  | empty => exact .empty
  | index _ writes ih => exact .index ih (writes.mono (by omega))
  | add _ writes size few ih => exact .add ih (writes.mono (by omega)) size (few.trans le)

variable {M : Type} {host : storage.Storage M} {m : Lemma.Ir.Execution.Machine}
    {live : M → List Event → Prop} {word entry place : Usize}

/-- The pending places and the member frames belong to a single sequence of
requests. The second stage begins with the state returned by the first. -/
def PlaceHost.reader (b : PlaceHost host m live word entry place)
    (physical : StrictHost host m live) (width : m.bits = Usize.numBits)
    (prior : List Event) (limit : Nat) : SweepReader M limit where
  toSweepWriter := b.sweep physical width prior _ _ (by unfold sweepPlaces mergedPlaceRoom; have h : 2 ^ 32 - 1 ≤ Usize.max := (by scalar_tac); omega)
  search := context.SearchBuffer.Blanket host
  read := by
    rintro state nodes heap x w ⟨xs,cost,here,paid⟩ hn hw room within hx
    refine spec_mono (b.scan_value width here paid heap hn hw (by have h : 2 ^ 32 - 1 ≤ Usize.max := (by scalar_tac); omega) hx) ?_
    rintro ⟨result,next⟩ ⟨ys,more,post⟩
    have hist : SweepCost (sweepCells limit) (sweepPlaces limit)
        (xs ++ ys) := .insert cost (more.mono (by unfold sweepPlaces mergedPlaceRoom; omega))
    cases result with
    | Err => exact ⟨_,hist,by rwa [← List.append_assoc]⟩
    | Ok =>
      obtain ⟨alive,pass,meaning⟩ := post
      exact ⟨⟨_,hist,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩,meaning⟩

theorem SweepCost.full {limit : Nat} {xs : List Event}
    (cost : SweepCost (sweepCells limit) (sweepPlaces limit) xs)
    (wide : Usize.max ≤ limit) : SweepCost (heapRoom + Usize.max / 2) mergedPlaceRoom xs := by
  rwa [show sweepCells limit = heapRoom + Usize.max / 2 by unfold sweepCells; omega,
    show sweepPlaces limit = mergedPlaceRoom by unfold sweepPlaces mergedPlaceRoom; omega] at cost

theorem PlaceHost.swept_by_value (b : PlaceHost host m live word entry place)
    (physical : StrictHost host m live) (width : m.bits = Usize.numBits)
    {prior : List Event} {state : M} (here : live state prior) (paid : Passed m prior)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {x : Usize} {w : Value}
    (hwf : WfCtx ctx heap) (hrep : CtxRep ctx heap c) (hcs : CellsSmall heap)
    (hmem : ∀ D ∈ c.prog.definitions, D.members.length + 2 ≤ Usize.max / 2)
    (hx : ValueRep ctx.program.exprs.nodes.val heap x.val w)
    (hdef : ∀ j, Inside w (.inst j) → ∃ D, c.prog.definitions[j.definition]? = some D) :
    eval.machine.swept_by_value (eval.cells.FrameBuffer.Blanket host)
        (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket outcome.Place host)
        (context.SearchBuffer.Blanket host) ctx heap x state ⦃ r =>
      ∃ writes, SweepCost (heapRoom + Usize.max / 2) mergedPlaceRoom writes ∧
        ((live r.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
          SweptValPost x ctx.program.exprs.nodes.val c heap w (r.1,r.2.1)) ∨
          ∃ reason, r.1 = .Err reason ∧ SC.WriteStop m (prior ++ writes) reason) ⦄ := by
  let writer := b.reader physical width prior Usize.max
  have start : writer.live state := ⟨[],.empty,by simpa using here,by simpa using paid⟩
  refine spec_mono (swept_by_value_using writer state start hwf hrep hcs hmem heap.cells.property
    (fun D hD => by have := hmem D hD; omega)
    (fun l _ few _ => by omega) hx hdef) ?_
  rintro r (⟨⟨xs,cost,alive,pass⟩,meaning⟩ | ⟨reason,eq,xs,cost,stop⟩)
  · exact ⟨xs,SweepCost.full cost (by omega),.inl ⟨alive,pass,meaning⟩⟩
  · exact ⟨xs,SweepCost.full cost (by omega),.inr ⟨reason,eq,stop⟩⟩

theorem PlaceHost.add_value_places (b : PlaceHost host m live word entry place)
    (physical : StrictHost host m live) (width : m.bits = Usize.numBits)
    {prior : List Event} {state : M} (here : live state prior) (paid : Passed m prior)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {E es : List Entry} {memo : eval.outcome.Memo} {places : eval.machine.PlaceSet}
    {p : eval.outcome.Place} {π0 : Place} {ps0 : List Place} {W : Nat}
    (hwf : WfCtx ctx heap) (hrep : CtxRep ctx heap c) (hcs : CellsSmall heap)
    (hmemD : ∀ D ∈ c.prog.definitions, D.members.length + 2 ≤ Usize.max / 2)
    (hszD : ∀ (J : Instance) (D : Definition), D ∈ c.prog.definitions →
      (sizePlacesS J D).length + 2 ≤ Usize.max / 2)
    (hmax : 2 ^ 32 - 1 ≤ Usize.max)
    (hm : MemoRep c ctx.program.exprs.nodes.val heap memo es)
    (hdup : (es.map (·.place)).Nodup)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p π0)
    (hps : PlaceSetRep ctx.program.exprs.nodes.val heap places ps0)
    (hnd : ps0.Nodup) (hps0E : ∀ π ∈ ps0, ∃ e ∈ E, e.place = π)
    (hid : ∀ w, Memo.ofEntries es π0 = some (.val w) → InstDefinedIn c w)
    (hin : ∀ w π, Memo.ofEntries es π0 = some (.val w) → (FoundBy c w π ∨ SizedBy c w π) →
      ∃ e ∈ E, e.place = π)
    (hroom : heap.cells.val.length + 2 * E.length ≤ W) :
    eval.machine.add_value_places (eval.cells.FrameBuffer.Blanket host)
        (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket outcome.Place host)
        (context.SearchBuffer.Blanket host) ctx heap memo places p state ⦃ r =>
      ∃ writes, SweepCost (heapRoom + Usize.max / 2) mergedPlaceRoom writes ∧
        ((live r.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
          ValuePlacesPost ctx heap c E es π0 ps0 W r.1 r.2.1) ∨
          ∃ reason, r.1 = .Err reason ∧ SC.WriteStop m (prior ++ writes) reason) ⦄ := by
  let writer := b.reader physical width prior (Usize.max + W)
  have start : writer.live state := ⟨[],.empty,by simpa using here,by simpa using paid⟩
  refine spec_mono (add_value_places_spec writer state start hwf hrep hcs hmemD hszD hmax
    hm hdup hp hps hnd hps0E hid hin (by omega)
    (fun D hD => by have := hmemD D hD; omega)
    (fun J D hD => by have := hszD J D hD; omega) hroom) ?_
  rintro r (⟨⟨xs,cost,alive,pass⟩,meaning⟩ | ⟨reason,eq,xs,cost,stop⟩)
  · exact ⟨xs,SweepCost.full cost (by omega),.inl ⟨alive,pass,meaning⟩⟩
  · exact ⟨xs,SweepCost.full cost (by omega),.inr ⟨reason,eq,stop⟩⟩

end Lemma.Machine
