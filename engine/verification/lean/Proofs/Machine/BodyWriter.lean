module
public import Proofs.Machine.SweepWriter
public import Proofs.Steps.ListsBReads

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- Selecting a keyed row can first intern its instance and ready thunk.
The body place is published only after binding the selected element. -/
structure BodyWriter (M : Type) (cells places : Nat) extends SweepWriter M cells places where
  rows : eval.steps_lists.MapBuffer M
  body : ∀ {state} {nodes : List ir.program.Node} {h dst out : eval.heap.Heap}
    {value k t i e : Usize} {x : Value} {ts : List Thunk}
    {p q : eval.outcome.Place} {Φ : Frame},
    live state → WfHeap nodes h → h.cells.val.length + 4 ≤ Usize.max →
    h.cells.val.length + 2 ≤ cells → FrameRep nodes h p.frame.val Φ →
    ValueRep nodes h value.val x → x.asList? = some ts → k.val < ts.length →
    eval.cells.element h value k = ok (t,dst) →
    k + 1#usize = ok i →
    eval.reads.element_place dst p.expr p.frame t i e = ok (q,out) →
    eval.steps_lists.body_place rows h p value k e state ⦃ r => match r.1 with
      | .Err reason => failed reason
      | .Ok pair => live r.2.2 ∧ pair = (q,i) ∧ r.2.1 = out ⦄

def directBodies (cells places : Nat) : BodyWriter Unit cells places where
  toSweepWriter := directSweep cells places
  rows := directMap
  body := by
    rintro ⟨⟩ nodes h dst out value k t i e x ts p q Φ _ _ _ _ _ _ _ _ pick inc bound
    rw [direct_body (p := p) pick inc bound, spec_ok]
    exact ⟨trivial,rfl,rfl⟩

end Lemma.Machine
