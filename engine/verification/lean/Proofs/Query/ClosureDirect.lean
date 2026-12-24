module
public import Proofs.Query.DirectWorld
public import Proofs.Heap.Bind

@[expose] public section

open Aeneas Aeneas.Std Result WP

namespace Lemma.Link.WorldStorage

open eval eval.query.table eval.query.world plan.occurrences.Direct.Insts

theorem direct_record (w : World) (h : heap.Heap) (p : outcome.Place) :
    w.try_record Lemma_irEvalQueryWorldRoundBuffer h p () = (do
      let (r,t,g) ← w.record h p
      ok (r,t,g,())) := restore_three _

/-- Only the success branch of the direct supply call can produce a
    returned Boolean. The checked host may still refuse the path write. -/
theorem supply_return {w t : World} {h g : heap.Heap} {f l : Usize} {b : Bool}
    (call : w.supplies h f l = ok (b,t,g)) :
    w.try_supplies Lemma_irEvalPathsPathBuffer Lemma_irEvalStepsApplicationBuffer h f l () =
      ok (.Ok b,t,g,()) := by
  unfold World.supplies at call
  obtain ⟨⟨r,u,j,⟨⟩⟩,run,endCall⟩ := (HeapSpec.bind_eq_ok ..).mp call
  cases r <;> simp [uncurry,plan.types.copied] at endCall
  obtain ⟨rfl,rfl,rfl⟩ := endCall
  exact run

end Lemma.Link.WorldStorage
