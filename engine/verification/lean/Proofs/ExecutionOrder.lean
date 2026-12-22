module
public import Proofs.ExecutionStrict
public import Proofs.Steps.PureOrders

/-! A checked numeric comparison continues from the last successful
allocation. An unchecked client observes the same scalar order. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M T : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h : heap.Heap} {a b : Usize} {x y : Value}
    {nodes : List ir.program.Node} {run : ArithmeticRun T} {out : T} {events : List Event}

theorem StrictHost.compute_limbs (physical : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (computation : LimbResult run out events) :
    ∃ next, (run (plan.premises.TableBuffer.Blanket U32 host) state =
      ok (.Ok out,next) ∧ live next (prior ++ events) ∧ Passed m (prior ++ events)) ∨
      ∃ reason, run (plan.premises.TableBuffer.Blanket U32 host) state =
        ok (.Err reason,next) ∧ GrowthStop m (prior ++ events) reason := by
  obtain ⟨next,okCall | ⟨reason,failed,bytes,bad⟩⟩ :=
    computation.host physical.magnitudes.fresh width here paid
  · exact ⟨next,.inl okCall⟩
  · refine ⟨next,.inr ⟨reason,failed,?_⟩⟩
    rcases bad with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩

theorem StrictHost.compute (physical : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (computation : ArithmeticCall run out events) :
    ∃ next, (run (plan.premises.TableBuffer.Blanket U32 host) state =
      ok (.Ok out,next) ∧ live next (prior ++ events) ∧ Passed m (prior ++ events)) ∨
      ∃ reason, run (plan.premises.TableBuffer.Blanket U32 host) state =
        ok (.Err reason,next) ∧ GrowthStop m (prior ++ events) reason :=
  physical.compute_limbs width here paid computation.call

end Lemma.Ir.Execution
