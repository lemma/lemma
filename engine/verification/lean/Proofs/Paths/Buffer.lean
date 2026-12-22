module
public import Proofs.Paths.Index
public import Specification.Ir.IntakeStorage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.PathsSpec

open eval.paths

abbrev PathSteps := alloc.vec.Vec (Usize × Usize × eval.heap.Seg)

/-- The path walk only writes when visiting an uncached segment. Its
two operations either establish the ordinary update or justify a stop. -/
structure PathModel {M : Type} (ops : PathBuffer M) (limit : Nat := Usize.max) where
  live : M → Prop
  stopped : M → eval.storage.Stop → Prop
  ascend : ∀ s (above : PathSteps) step next, live s → above.val.length < Usize.max →
    above.val.length < limit →
    above.push step = ok next →
    ops.ascend s above step ⦃ r => match r.1 with
      | .Err reason => stopped r.2.1 reason
      | .Ok _ => live r.2.1 ∧ r.2.2 = next ⦄
  remember : ∀ s (paths : Paths) p f index facts, live s →
    paths.facts.val.length < Usize.max → paths.facts.val.length < limit →
    (∃ ps, IxRep paths.index ps ∧ paths.facts.val.length = ps.length) →
    paths.index.insert p 0#usize paths.facts.len = ok (true,index) →
    paths.facts.push f = ok facts →
    ops.remember s paths p f ⦃ r => match r.1 with
      | .Err reason => stopped r.2.1 reason
      | .Ok _ => live r.2.1 ∧ r.2.2 = { paths with index, facts } ⦄

def directPathsAt (limit : Nat) : PathModel plan.occurrences.Direct.Insts.Lemma_irEvalPathsPathBuffer limit where
  live := fun _ => True
  stopped := fun _ _ => False
  ascend := by
    intro s above step next _ _ _ pushed
    simp [plan.occurrences.Direct.Insts.Lemma_irEvalPathsPathBuffer.ascend, pushed]
  remember := by
    intro s paths p f index facts _ _ _ _ inserted pushed
    simp [plan.occurrences.Direct.Insts.Lemma_irEvalPathsPathBuffer.remember, inserted, pushed, uncurry]

abbrev directPaths := directPathsAt Usize.max

end Lemma.Link.PathsSpec
