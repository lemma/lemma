module
public import Proofs.Math.Naturals
public import Specification.Ir.CompareStorage

/-! A sequence of limb allocations inherits the caller's previous
decisions. Both the return value and the first denial are observable. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir.Execution Lemma.Link

namespace Lemma.Proofs

structure ArithmeticCall {T : Type} (run : ArithmeticRun T) (value : T)
    (events : List Event) : Prop where
  writes : ComparisonWrites events
  call : LimbResult run value events

variable {T : Type} {run : ArithmeticRun T} {value : T} {events : List Event}

theorem ArithmeticCall.direct (h : ArithmeticCall run value events) :
    run (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer U32) () =
      ok (.Ok value, ()) :=
  CopyTrace.direct_ok (h.call (prior := []) (CopyTrace.direct_fresh U32 4) trivial)

theorem ArithmeticCall.pure
    (same : ∀ {M : Type} (slot : plan.premises.TableBuffer M U32) (s : M),
      run slot s = ok (.Ok value,s)) : ArithmeticCall run value [] := by
  refine ⟨.empty, ?_⟩
  intro M trace slot state prior fresh live
  simp only [same, List.append_nil]
  exact CopyTrace.done _ live

theorem ArithmeticCall.ofLimb {computation : NaturalRun} {n : math.naturals.Natural}
    (writes : ComparisonWrites events) (h : LimbCall computation n events) :
    ArithmeticCall computation n events := ⟨writes,h⟩

theorem ArithmeticCall.map {V : Type} {v : V} {whole : ArithmeticRun V}
    (first : ArithmeticCall run value events)
    (granted : ∀ {M : Type} (slot : plan.premises.TableBuffer M U32) (s t : M),
      run slot s = ok (.Ok value,t) → whole slot s = ok (.Ok v,t))
    (refused : ∀ {M : Type} (slot : plan.premises.TableBuffer M U32) (s t : M) reason,
      run slot s = ok (.Err reason,t) → whole slot s = ok (.Err reason,t)) :
    ArithmeticCall whole v events := by
  refine ⟨first.writes,?_⟩
  exact LimbResult.map first.call granted refused

theorem ArithmeticCall.next {V : Type} {continuation : ArithmeticRun V}
    {v : V} {tail : List Event} {whole : ArithmeticRun V}
    (first : ArithmeticCall run value events)
    (second : ArithmeticCall continuation v tail)
    (granted : ∀ {M : Type} (slot : plan.premises.TableBuffer M U32) (s t : M),
      run slot s = ok (.Ok value,t) → whole slot s = continuation slot t)
    (refused : ∀ {M : Type} (slot : plan.premises.TableBuffer M U32) (s t : M) reason,
      run slot s = ok (.Err reason,t) → whole slot s = ok (.Err reason,t)) :
    ArithmeticCall whole v (events ++ tail) := by
  refine ⟨first.writes.append second.writes,?_⟩
  exact LimbResult.next first.call second.call granted refused

end Lemma.Proofs
