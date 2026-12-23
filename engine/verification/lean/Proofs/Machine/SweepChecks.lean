module
public import Proofs.Machine.PlaceChecks
public import Proofs.Machine.SweepWriter
public import Proofs.ExecutionUnitFrame

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir.Execution
open Lemma.eval Lemma.Link.PlanRoom Lemma.Ir

namespace Lemma.Machine

abbrev SweepCost (cells places : Nat) := SweepWrites (Collection cells 0 8) (PlaceWrites places)

theorem SweepCost.layout {cells places bits events} (cost : SweepCost cells places events)
    (cellSpace : (cells + 1) * 96 < 2 ^ (bits - 1))
    (indexRoom : (places + 2) * 96 < 2 ^ (bits - 1))
    (items : 65536 * 8 < 2 ^ (bits - 1)) : Addressable bits events := by
  induction cost with
  | empty => simp [Addressable]
  | intern _ frame ih => exact Addressable.append ih (frame.layout cellSpace items)
  | insert _ places ih => exact Addressable.append ih (places.layout indexRoom (by omega))

variable {M : Type} {host : storage.Storage M} {m : Lemma.Ir.Execution.Machine}
    {live : M → List Event → Prop} {word entry place : Usize}

def PlaceHost.sweep (b : PlaceHost host m live word entry place)
    (storage : StrictHost host m live) (width : m.bits = Usize.numBits)
    (prior : List Event) (cells places : Nat) (room : places < Usize.max) :
    SweepWriter M cells places where
  table := table.IndexBuffer.Blanket host
  slot := plan.typing.Slot.Blanket outcome.Place host
  frames := eval.cells.FrameBuffer.Blanket host
  live := fun state => ∃ xs, SweepCost cells places xs ∧ live state (prior ++ xs) ∧ Passed m (prior ++ xs)
  failed := fun reason => ∃ xs, SweepCost cells places xs ∧ SC.WriteStop m (prior ++ xs) reason
  start := by
    rintro state t ⟨xs,cost,here,paid⟩ ordinary
    let row := b.writer width (prior ++ xs) places room
    have ready : row.live state := ⟨[],.empty,by simpa using here,by simpa using paid⟩
    refine spec_mono (row.start ready ordinary) ?_
    rintro ⟨result,next⟩ post
    cases result with
    | Err =>
      obtain ⟨ys,more,denial⟩ := post
      exact ⟨_,.insert cost more,by rwa [← List.append_assoc]⟩
    | Ok =>
      obtain ⟨⟨ys,more,active,pass⟩,eq⟩ := post
      exact ⟨⟨_,.insert cost more,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩,eq⟩
  add := by
    rintro state s p added out ⟨xs,cost,here,paid⟩ few len call
    let row := b.writer width (prior ++ xs) places room
    have ready : row.live state := ⟨[],.empty,by simpa using here,by simpa using paid⟩
    refine spec_mono (row.add ready few len call) ?_
    rintro ⟨result,dst,next⟩ post
    cases result with
    | Err =>
      obtain ⟨ys,more,denial⟩ := post
      exact ⟨_,.insert cost more,by rwa [← List.append_assoc]⟩
    | Ok =>
      obtain ⟨⟨ys,more,active,pass⟩,eq⟩ := post
      exact ⟨⟨_,.insert cost more,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩,eq⟩
  intern := by
    rintro state h id owner root dst ⟨xs,cost,here,paid⟩ space few ordinary
    obtain ⟨events,charge,next,attempt⟩ := storage.collect.single (length := 0)
      (d := .FrameRoot id owner) (h := h) width here paid trivial space few ordinary
    have history : SweepCost cells places (xs ++ events) := .intern cost charge
    rcases attempt with ⟨made,active,pass⟩ | ⟨reason,failed,stop⟩
    · simp [eval.cells.FrameBuffer.Blanket.frame,heap.Heap.try_frame,made]
      exact ⟨_,history,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩
    · simp [eval.cells.FrameBuffer.Blanket.frame,heap.Heap.try_frame,failed]
      exact ⟨_,history,by rw [← List.append_assoc]; exact index_denial stop⟩

end Lemma.Machine
