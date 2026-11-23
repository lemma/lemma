import LemmaVerified.Steps

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning tables walks choices evaluation Rules

variable {plan : Plan} {request : Request} {owners : List intake.Owner} {pending : List Place}
  {t : tables.Table} {place : Place} {frame : Frame} {node : Node} {scope : Scope} {state : State}

theorem application_at_spec {e : Usize} {n : Node} {application : Application}
    (hn : plan.program.terms.val[e.val]? = some n) (ht : n.term = .Apply application) :
    evaluation.application_at plan.program e ⦃ r => r = application ⦄ := sorry

theorem step_spec (h : At plan request owners pending t place frame node scope)
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state) :
    evaluation.step plan request t place state ⦃ r =>
      StepOk plan request t place node state r ⦄ := sorry

end Lemma.Proofs
