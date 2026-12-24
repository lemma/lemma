module
public import Proofs.Paths.IntakeWrites
public import Proofs.Encode.IntakeTop
public import Proofs.Memo.Denial

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PathsSpec

variable {M : Type} {host : eval.storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}

/-- Validation starts at the caller's current allocation history. Both
acceptance and rejection agree with intake, including shadowed entries. -/
theorem checked_intake (b : IntakeHost host m live)
    (here : live state prior) (passed : Passed m prior)
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (hplan : Planned c.prog c.ann) :
    eval.try_intake host ctx heap state ⦃ r => match r.1 with
      | .Err reason => IntakeStop b state prior r.2 reason
      | .Ok accepted => (∃ history, IntakeHistory b state prior r.2 history) ∧
        (accepted = true ↔ c.Intake) ⦄ := by
  obtain ⟨hprog, _, hreq, _⟩ := hrep
  obtain ⟨hwp, _, hwh, _, hwt⟩ := hwf
  have hca : Encode.CtxAgree ctx c.prog c.ann :=
    ⟨hprog,hwt,hplan.hshaped,hplan.hscope.1,Encode.partsBelow_of_wf hwp.1⟩
  exact Encode.check_spec (checkedPaths b state prior) (state := state)
    ⟨prior,.startAt here passed⟩ ctx heap (c := c) ⟨hwh,hca,hreq⟩

/-- Intake returns its decision when the host grants the requests that intake makes: the writes
of each action of intake (`IntakeAction`), at the history of intake at which the action is made
(`IntakeHistory`). -/
theorem intake_completes_requests (b : IntakeHost host m live)
    (here : live state prior) (passed : Passed m prior)
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (hplan : Planned c.prog c.ann)
    (space : ∀ {s events next writes result}, IntakeHistory b state prior s events →
      IntakeAction b s events next writes result → Addressable m.bits writes)
    (grants : ∀ {s events next writes result}, IntakeHistory b state prior s events →
      IntakeAction b s events next writes result → Granted (m.after events) writes) :
    ∃ accepted next history, eval.try_intake host ctx heap state = ok (.Ok accepted,next) ∧
      (accepted = true ↔ c.Intake) ∧ IntakeHistory b state prior next history ∧
      live next history ∧ Passed m history := by
  obtain ⟨⟨decision,next⟩,call,post⟩ := spec_imp_exists (checked_intake b here passed hrep hwf hplan)
  cases decision with
  | Ok accepted =>
    obtain ⟨⟨history,steps⟩,valid⟩ := post
    exact ⟨accepted,next,history,call,valid,steps,steps.current⟩
  | Err reason =>
    obtain ⟨s,events,writes,steps,action,failed⟩ := post
    obtain ⟨_,before,bytes,after,split,deny⟩ :=
      failed.denied steps.current.2 (space steps action)
    have yes : m.grants (events ++ before) bytes = true := grants steps action _ _ _ split
    simp [yes] at deny

theorem intake_completes (b : IntakeHost host m live)
    (here : live state prior) (passed : Passed m prior)
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (hplan : Planned c.prog c.ann)
    (space : ∀ {s events next writes result}, IntakeHistory b state prior s events →
      IntakeAction b s events next writes result → Addressable m.bits writes)
    (grants : ∀ history bytes, m.grants history bytes = true) :
    ∃ accepted next history, eval.try_intake host ctx heap state = ok (.Ok accepted,next) ∧
      (accepted = true ↔ c.Intake) ∧ IntakeHistory b state prior next history ∧
      live next history ∧ Passed m history :=
  intake_completes_requests b here passed hrep hwf hplan space
    (fun _ _ => fun _ _ _ _ => grants _ _)

end Lemma.Ir.Execution
