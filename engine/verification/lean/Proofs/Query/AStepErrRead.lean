module

public import Proofs.QueryOutcomeReach

/-! Part EP of goal 5, run 1: **the read that an error of a rule of `abstract_step` reports**.

Every rule of `abstract_step` (`astep.rs`, `astep/lists.rs`) reports, on `Err(q)`, a place that has
no set given. The demand proof of the error (`astepErr_demanded`, part OE) needs more than
`σ ∉ ps` (`AStepErr`): that the rule of the place stepped reads `σ` after places whose sets are
given and hold the outcomes the rule reads there (the form of `OutcomeReach.ReadsAfter`).

- `AStepErrRead w ps π σ`: a step of the rule of `π` (`Step`) reads `σ` at the position `k`, and
  every place it reads before `k` is one of the places given (`ps`) whose outcome in the memo is
  an outcome of the place in the world. The sets given are exact for the places given (the
  premise `ARec.Rep w ρ (R ρ)` of every rule), so an outcome of the place in the world is an
  outcome that its set given holds.
- `AStepErrRead.readsAfter`: at a place that is no unknown element and no list operator whose
  list may change, that is `ReadsAfter`. -/

@[expose] public section

namespace Lemma.Ir

/-- **The rule of `π` reads `σ` after places given**: a step of the rule of `π` reads `σ` at the
position `k`, after places of `ps` whose outcomes in the memo are outcomes of the world. What it
reads after `σ`, and the outcome it gives, are any. -/
def AStepErrRead (w : World) (ps : List Place) (π σ : Place) : Prop :=
  ∃ (M : Memo) (rs : List Place) (o : Outcome) (k : Nat), Step w.ctx M π rs o ∧
    rs[k]? = some σ ∧
    ∀ j < k, ∀ r, rs[j]? = some r → r ∈ ps ∧ ∀ o', M r = some o' → MayOut w r o'

/-- An error read is a read after outcomes of the world (`ReadsAfter`), at a place that is no
unknown element and no list operator whose list may change. -/
theorem AStepErrRead.readsAfter {w : World} {ps : List Place} {π σ : Place}
    (h : AStepErrRead w ps π σ) (he : ¬ π.IsElement)
    (hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) :
    OutcomeReach.ReadsAfter w π σ := by
  obtain ⟨M, rs, o, k, hs, hk, hpre⟩ := h
  exact ⟨he, hc, M, rs, o, k, hs, hk, fun j hj r o' hr hM => (hpre j hj r hr).2 o' hM⟩

/-- More places given keep an error read. -/
theorem AStepErrRead.mono {w : World} {ps ps' : List Place} {π σ : Place}
    (h : AStepErrRead w ps π σ) (hps : ∀ ρ ∈ ps, ρ ∈ ps') : AStepErrRead w ps' π σ := by
  obtain ⟨M, rs, o, k, hs, hk, hpre⟩ := h
  exact ⟨M, rs, o, k, hs, hk, fun j hj r hr =>
    ⟨hps r (hpre j hj r hr).1, (hpre j hj r hr).2⟩⟩

end Lemma.Ir
