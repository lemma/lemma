module

public import Proofs.QueryDemandDefs
public import Specification.Ir.Theorems
public import Proofs.QueryFamilyBase

/-! Part OE of goal 5, run 2: **the places that the query reaches** (`OutcomeReach.Reached`; `Lemma.Ir.Reached` is the reach of an answer).

Run 1 (`Proofs/QueryOutcomeCex.lean`) showed that a good place (`GoodP`) of the world of a query
may have no outcome: a good instance need not be one that the query builds. `Reached` keeps the
places that the Rust `query` and `must` (`machine.rs` `close`, `must`; `world.rs` `ensure`,
`advance`, `compute`) can pass to `abstract_step`, from the place of an entry of the answer of
`total` for the request (`mod.rs` `query` and `must` panic on a place with no entry):

- `entry`: the place asked about (`close` routes the entry, `must` asks for it);
- `demand`: what computing the record of a place demands (`Demand.Demands`: the places its rules
  read, `MayRead'`, and the walks along the keys of the units its `given` reads), the `Err` of
  `compute` and of `abstract_step`, which `ensure` asks for next (`World::asked`);
- `reads`: a place that the rule of a place may read after places whose outcomes are outcomes of
  the world (`ReadsAfter`): every rule of `abstract_step` reports the first place it reads that has
  no set given, after places whose sets are given, and the sets given are exact;
- `canon`: the canonical place of a place (`World::canonicalize`, `Demand.Canon`), under a choice
  of one root per class (`Demand.ClassChoice`; the Rust's is the first root met, `firstMet`), which
  `advance` computes;
- `walk`: the places on the walk to a root that canonicalizing a place meets (`class_root`,
  `root_reached`, `Demand.Meets`, `Demand.WalkDem` along `Demand.ToRoot`);
- `must`: the places whose sets `must` needs at a place (`Demand.MustNeeds`, `Musts::form_set`).

A place that the query reaches lies in the widening world (`query`) or the accepting world
(`must`) of a setup, from an entry of the answer of `total` for that setup. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeReach

open Demand QueryDepthW.Family

/-- **The rule of `π` may read `ρ`**: a step of the rule of `π` for the request of the world, at a
place that is no unknown element and no list operator whose list may change (as `AStep.step`),
reads `ρ` after places whose outcomes in the memo are outcomes of the world. What it reads after
`ρ`, and the outcome it gives, are any. -/
def ReadsAfter (w : World) (π ρ : Place) : Prop :=
  ¬ π.IsElement ∧ (∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) ∧
    ∃ (M : Memo) (rs : List Place) (o : Outcome) (k : Nat), Step w.ctx M π rs o ∧
      rs[k]? = some ρ ∧ ∀ j < k, ∀ r o', rs[j]? = some r → M r = some o' → MayOut w r o'

/-- **The places that the query reaches from the place `π₀`**, in the world `w`. -/
inductive Reaching (w : World) (π₀ : Place) : Place → Prop where
  | entry : Reaching w π₀ π₀
  | demand {π ρ : Place} (h : Reaching w π₀ π) (hd : Demands w π ρ) : Reaching w π₀ ρ
  | reads {π ρ : Place} (h : Reaching w π₀ π) (hr : ReadsAfter w π ρ) : Reaching w π₀ ρ
  | canon {ch : Key → Key} {π ρ : Place} (hch : ClassChoice w ch) (h : Reaching w π₀ π)
      (hc : Canon w ch 0 π ρ) : Reaching w π₀ ρ
  | walk {ch : Key → Key} {π σ : Place} {R : Key} (hch : ClassChoice w ch)
      (h : Reaching w π₀ π) (hm : Meets w ch 0 π R) (hw : WalkDem w (ToRoot R) σ) :
      Reaching w π₀ σ
  | must {π ρ : Place} (h : Reaching w π₀ π) (hn : MustNeeds w π ρ) : Reaching w π₀ ρ

/-- **A place that the query reaches in the world `w` with the annotations `A`**: `w` is the
widening or the accepting world of a setup, and the place is reached (`Reaching`) from the place
of an entry of the answer of `total` for it. -/
def Reached (w : World) (A : Annotations) (π : Place) : Prop :=
  ∃ (c : Ctx) (L : Limits) (es : List Entry) (e : Entry), Setup c A L ∧
    (w = c.widening A L ∨ w = c.accepting A L) ∧ TotalLaw c (c.prog.bound A L.rows) es ∧
    e ∈ es ∧ Reaching w e.place π

variable {w : World} {A : Annotations} {π ρ σ : Place}

/-- The place of an entry is reached. -/
theorem reached_entry {c : Ctx} {L : Limits} {es : List Entry} {e : Entry} (hS : Setup c A L)
    (hw : w = c.widening A L ∨ w = c.accepting A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : Reached w A e.place :=
  ⟨c, L, es, e, hS, hw, hT, he, .entry⟩

/-- What a reached place demands is reached. -/
theorem reached_demand (h : Reached w A π) (hd : Demands w π ρ) : Reached w A ρ :=
  let ⟨c, L, es, e, hS, hw, hT, he, hr⟩ := h
  ⟨c, L, es, e, hS, hw, hT, he, .demand hr hd⟩

/-- What the rule of a reached place reads is reached. -/
theorem reached_mayRead (h : Reached w A π) (hd : MayRead' w π ρ) : Reached w A ρ :=
  reached_demand h (.read hd)

/-- What the rule of a reached place may read after outcomes of the world is reached. -/
theorem reached_reads (h : Reached w A π) (hr : ReadsAfter w π ρ) : Reached w A ρ :=
  let ⟨c, L, es, e, hS, hw, hT, he, h⟩ := h
  ⟨c, L, es, e, hS, hw, hT, he, .reads h hr⟩

/-- The canonical place of a reached place is reached. -/
theorem reached_canon {ch : Key → Key} (hch : ClassChoice w ch) (h : Reached w A π)
    (hc : Canon w ch 0 π ρ) : Reached w A ρ :=
  let ⟨c, L, es, e, hS, hw, hT, he, h⟩ := h
  ⟨c, L, es, e, hS, hw, hT, he, .canon hch h hc⟩

/-- The places on the walk to a root that canonicalizing a reached place meets are reached. -/
theorem reached_walk {ch : Key → Key} {R : Key} (hch : ClassChoice w ch) (h : Reached w A π)
    (hm : Meets w ch 0 π R) (hw : WalkDem w (ToRoot R) σ) : Reached w A σ :=
  let ⟨c, L, es, e, hS, hw', hT, he, h⟩ := h
  ⟨c, L, es, e, hS, hw', hT, he, .walk hch h hm hw⟩

/-- What `must` needs at a reached place is reached. -/
theorem reached_must (h : Reached w A π) (hn : MustNeeds w π ρ) : Reached w A ρ :=
  let ⟨c, L, es, e, hS, hw, hT, he, h⟩ := h
  ⟨c, L, es, e, hS, hw, hT, he, .must h hn⟩

/-- A place that `query` asks for from the place of an entry (`DemRaw`) is reached. -/
theorem reaching_demRaw {ch : Key → Key} (hch : ClassChoice w ch) {π₀ : Place}
    (h : DemRaw w ch π₀ σ) : Reaching w π₀ σ := by
  induction h with
  | refl => exact .entry
  | tail _ hs ih =>
    rcases hs with ⟨π, hc, hd⟩ | ⟨R, hm, hw⟩ | ⟨π, τ, hc, hq, hc'⟩
    · exact .demand (.canon hch ih hc) hd
    · exact .walk hch ih hm hw
    · exact .canon hch (.demand (.canon hch ih hc) (.read (Ren.openRead_mayRead hq))) hc'

/-- A canonical place of a place that `query` asks for (`DemCanon`) is reached. -/
theorem reaching_demCanon {ch : Key → Key} (hch : ClassChoice w ch) {π₀ : Place}
    (h : DemCanon w ch π₀ σ) : Reaching w π₀ σ :=
  let ⟨_, hr, hc⟩ := h
  .canon hch (reaching_demRaw hch hr) hc

/-- A place that `must` asks for (`MustDem`) is reached. -/
theorem reaching_mustDem {ch : Key → Key} (hch : ClassChoice w ch) {π₀ : Place}
    (h : MustDem w ch π₀ σ) : Reaching w π₀ σ := by
  obtain ⟨ρ, hρ, hd⟩ := h
  have hr : Reaching w π₀ ρ := by
    clear hd
    induction hρ with
    | refl => exact .entry
    | tail _ hs ih =>
      obtain ⟨π, hc, hn⟩ := hs
      exact .must (.canon hch ih hc) hn
  clear hρ
  induction hd with
  | refl => exact hr
  | tail _ hs ih =>
    rcases hs with ⟨π, hc, hd⟩ | ⟨R, hm, hw⟩ | ⟨π, τ, hc, hq, hc'⟩
    · exact .demand (.canon hch ih hc) hd
    · exact .walk hch ih hm hw
    · exact .canon hch (.demand (.canon hch ih hc) (.read (Ren.openRead_mayRead hq))) hc'

/-! ## What a demand of a read needs -/

/-- **A read that a place demands by its rule (`MayRead'.step`) comes with a complete step of the
rule**: the place has the outcome of that step, so within `World.depthLimit` when it is
`AStep.step` (`MayOut.depth`). So the place that `abstract_step` reports is demanded only when the
rule of the place has a complete step through it over outcomes of the world: the reported place,
and every place the rule reads after it, need outcomes too, and the outcome of the place must nest
within the limit. -/
theorem read_step_outcome {M : Memo} {rs : List Place} {o : Outcome} (h : AStep w M π rs o)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') : MayOut w π o :=
  MayOut.step h hr

/-! ## Run 6: the read through a complete step, and what it rests on

`reached_has_outcome` alone does not give the demand of a read that `abstract_step` reports: a
demand of a read by the rule (`MayRead'.step`) needs a complete step of the rule through it, over
outcomes of the world, within the depth limit (`read_step_outcome`). `StepThrough` is that: when
the rule of `π` reads `σ` after outcomes of the world (`ReadsAfter`), some complete step of the
rule (`AStep`) over outcomes of the world (`Valid`) reads `σ`. The outcomes of the prefix need not
be kept: an unsettled place may have an ill-typed rigid value, after which the rule may have no
complete step (`QueryOutcomeProgressCex.lean`, run 4a).

`ReachedThrough` is what the demand of the query uses (`Proofs/Query/OutcomeDemand.lean`): at every
reached place, `StepThrough` for every place and some outcome. It is proven from four parts in
`Proofs/QueryOutcomeProgress.lean` (`reachedThrough_of`): typed progress (`WorldProgressTyped`),
typed prefixes (`TypedPrefix`), and the two below, `WorldDepth` and `ReadsBelow`. -/

/-- **A read through a complete step**: if the rule of `π` reads `σ` after outcomes of the world,
a complete step of the rule over outcomes of the world (within `World.depthLimit`) reads `σ`. -/
def StepThrough (w : World) (π σ : Place) : Prop :=
  ReadsAfter w π σ →
    ∃ (M : Memo) (rs : List Place) (o : Outcome), AStep w M π rs o ∧ Valid w M rs ∧ σ ∈ rs

/-- **Premise (world depth)**: a step over outcomes of the world at a reached place that is no
unknown element and no list operator whose list may change nests at most `World.depthLimit`
deep. -/
def WorldDepth (w : World) (A : Annotations) : Prop :=
  ∀ (π : Place) (M : Memo) (rs : List Place) (o : Outcome), Reached w A π → ¬ π.IsElement →
    (∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) →
    Step w.ctx M π rs o → Valid w M rs → o.DepthLE w.depthLimit

/-- **Premise (the reads after outcomes of the world are below)**: a place that the rule of a
reached place may read after outcomes of the world is below it in `μ`. -/
def ReadsBelow (w : World) (A : Annotations) : Prop :=
  ∀ π ρ, Reached w A π → ReadsAfter w π ρ → μ w A ρ < μ w A π

/-- **What the demand of the query rests on**: at every reached place, every read after outcomes
of the world is read by a complete step over outcomes of the world (`StepThrough`), and the place
has an outcome. -/
def ReachedThrough (w : World) (A : Annotations) : Prop :=
  ∀ π, Reached w A π → (∀ σ, StepThrough w π σ) ∧ ∃ o, MayOut w π o

/-- Some outcome of a place that is an unknown element, or a list operator whose list may change:
a violation (`MayOut.unknown`, `MayOut.changing`). -/
theorem outcome_of_free (π : Place)
    (h : π.IsElement ∨ ∃ l b, π.expr.bodyOp? = some (l, b) ∧ w.Changes ⟨π.frame, l⟩) :
    ∃ o, MayOut w π o := by
  have hv : ∀ v, w.ctx.raise π.frame .present = .val v → v.Rigid := by
    intro v hv
    simp [Ctx.raise] at hv
  rcases h with he | ⟨l, b, hb, hc⟩
  · exact ⟨_, MayOut.unknown he hv⟩
  · obtain ⟨Φ, e⟩ := π
    exact ⟨_, MayOut.changing hb hc hv⟩

/-- **A read through a complete step is a read of the rule** (`MayRead'.step`). -/
theorem stepThrough_mayRead (hT : StepThrough w π σ) (hr : ReadsAfter w π σ) :
    MayRead' w π σ := by
  obtain ⟨M, rs, o, hA, hV, hσ⟩ := hT hr
  exact MayRead'.step hA hV hσ

/-- **A reached place has an outcome** (run 2's goal). -/
theorem reached_has_outcome (hR : ReachedThrough w A) (h : Reached w A π) : ∃ o, MayOut w π o :=
  (hR π h).2

/-- **A read after outcomes of the world at a reached place is demanded.** -/
theorem readsAfter_demands (hR : ReachedThrough w A) (h : Reached w A π)
    (hr : ReadsAfter w π σ) : Demands w π σ :=
  .read (stepThrough_mayRead ((hR π h).1 σ) hr)

end OutcomeReach

end Lemma.Ir
