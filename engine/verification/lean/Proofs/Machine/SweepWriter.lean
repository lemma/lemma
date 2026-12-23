module
public import Proofs.Machine.PlaceWriter
public import Specification.Ir.SweepStorage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

/-- Each visited instance extends the heap before the place set. A refused
frame cannot contribute a member or size to the result. -/
structure SweepWriter (M : Type) (cells places : Nat) extends PlaceWriter M places where
  frames : eval.cells.FrameBuffer M
  intern : ∀ {state} {h : eval.heap.Heap} {id owner root dst},
    live state → h.cells.val.length + 2 ≤ Usize.max → h.cells.val.length ≤ cells →
    eval.cells.make_frame h id owner = ok (root,dst) →
    frames.frame state h id owner ⦃ r => match r.1 with
      | .Err reason => failed reason
      | .Ok f => live r.2.1 ∧ f = root ∧ r.2.2 = dst ⦄

variable {M : Type} {cells places : Nat}

def SweepWriter.Returns (w : SweepWriter M cells places)
    (r : core.result.Result Unit eval.storage.Stop × eval.heap.Heap × eval.machine.PlaceSet × M)
    (post : eval.heap.Heap × eval.machine.PlaceSet → Prop) : Prop :=
  match r.1 with
  | .Err reason => w.failed reason
  | .Ok _ => w.live r.2.2.2 ∧ post (r.2.1,r.2.2.1)

open plan.occurrences.Direct.Insts in
def directSweep (cells places : Nat) : SweepWriter Unit cells places where
  toPlaceWriter := directWriter places
  frames := Lemma_irEvalCellsFrameBuffer
  intern := by
    rintro ⟨⟩ h id owner root dst _ _ _ call
    simp [directWriter,Lemma_irEvalCellsFrameBuffer.frame,call]

end Lemma.Machine
