module

public import Proofs.QueryOutcomeDepth

/-! Part OE of goal 5, run 5: **the premise `NestRoom`** (`Proofs/QueryOutcomeDepth.lean`), the
interface of a count.

D1 (`answer_depth`) bounds the depth of a value by the number of the places of the pending thunks
in it (`QueryDepth.vc_depth`, `tc_depth`, `ic_depth`): the places of a chain of nested thunks are
distinct, as their frames shrink. So what `Makes` asks of a step (the instance of the frame, a ready
thunk of the frame, the thunks that `apply`, `list` and `map` make) nests within `n` when it is
covered (`BoundProof.TC`, `VC`, `IC`) by a set of at most `n` places (`Counted`). A thunk that a
rule makes is the pending thunk of a place `⟨Φ, e⟩` (or `⟨Φ.extend op t (j + 1), b⟩`); that place is
in the set and not among the places of its frame, so the set leaves the one level `NestRoom` needs
beyond the frame.

`NestCount` is `NestRoom` with every part counted: at a reached place, for a step over outcomes of
the world, each part of `Makes` is covered by at most `World.depthLimit` places. It gives
`NestRoom` (`nestRoom_of_nestCount`), hence `WorldDepth`. -/

@[expose] public section

namespace Lemma.Ir

open Classical QueryDepth BoundProof OutcomeDepth

namespace OutcomeNest

variable {n : Nat}

/-- **A thunk covered by at most `n` places**: its pending thunks, through its frames, instances and
values, are at places of a set of at most `n` places. -/
def CountedT (n : Nat) (t : Thunk) : Prop :=
  ∃ C : Finset Place, C.card ≤ n ∧ TC (· ∈ C) (fun _ => True) t

/-- **A value covered by at most `n` places.** -/
def CountedV (n : Nat) (v : Value) : Prop :=
  ∃ C : Finset Place, C.card ≤ n ∧ VC (· ∈ C) (fun _ => True) v

/-- **An instance covered by at most `n` places.** -/
def CountedI (n : Nat) (i : Instance) : Prop :=
  ∃ C : Finset Place, C.card ≤ n ∧ IC (· ∈ C) (fun _ => True) i

theorem countedT_depth {t : Thunk} (h : CountedT n t) : Thunk.DepthLE n t := by
  obtain ⟨C, hC, ht⟩ := h
  obtain ⟨X, hX, hd⟩ := tc_depth ht
  exact thunk_mono hd ((Finset.card_le_card fun π hπ => (hX π hπ).1).trans hC)

theorem countedV_depth {v : Value} (h : CountedV n v) : Value.DepthLE n v := by
  obtain ⟨C, hC, hv⟩ := h
  obtain ⟨X, hX, hd⟩ := vc_depth hv
  exact value_mono hd ((Finset.card_le_card fun π hπ => (hX π hπ).1).trans hC)

theorem countedI_depth {i : Instance} (h : CountedI n i) : Instance.DepthLE n i := by
  obtain ⟨C, hC, hi⟩ := h
  obtain ⟨X, hX, hd⟩ := ic_depth hi
  exact inst_mono hd ((Finset.card_le_card fun π hπ => (hX π hπ).1).trans hC)

/-- **What the rule of `π` takes from its frame, or makes, is covered by at most `n` places**: each
part of `Makes`, as there. -/
def Counts (n : Nat) (M : Memo) (π : Place) : Prop :=
  match π.expr with
  | .self => CountedI n π.frame.instance
  | .binder k => ∀ v, π.frame.binders[k]? = some (.ready v) → CountedV n v
  | .given l _ => ∀ v, π.frame.instance.argument l = some (.ready v) → CountedV n v
  | .apply _ _ args => ∀ a ∈ args, CountedT n (.pending a.2 π.frame)
  | .list es _ => ∀ e ∈ es, CountedT n (.pending e π.frame)
  | .map l b => ∀ (v : Value) (ts : List Thunk), M ⟨π.frame, l⟩ = some (.val v) →
      v.asList? = some ts → ∀ (j : Nat) (t : Thunk), ts[j]? = some t →
        CountedT n (.pending b (π.frame.extend (.map l b) t (j + 1)))
  | _ => True

/-- What is counted nests within the count. -/
theorem makes_of_counts {M : Memo} {π : Place} (h : Counts n M π) : Makes n M π := by
  obtain ⟨Φ, e⟩ := π
  cases e with
  | self => exact countedI_depth h
  | binder k => exact fun v hv => countedV_depth (h v hv)
  | given l fb => exact fun v hv => countedV_depth (h v hv)
  | apply f k args => exact fun a ha => countedT_depth (h a ha)
  | list es ty => exact fun x hx => countedT_depth (h x hx)
  | map l b => exact fun v ts hl hv j t ht => countedT_depth (h v ts hl hv j t ht)
  | _ => trivial

end OutcomeNest

namespace OutcomeReach

open OutcomeNest OutcomeDepth Demand QueryDepthW.Family

variable {w : World} {A : Annotations}

/-- **`NestRoom` with every part counted**: at a reached place that is no unknown element and no
list operator whose list may change, for a step of its rule over outcomes of the world, each part of
`Makes` is covered by at most `World.depthLimit` places. -/
def NestCount (w : World) (A : Annotations) : Prop :=
  ∀ (π : Place) (M : Memo) (rs : List Place) (o : Outcome), Reached w A π → ¬ π.IsElement →
    (∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) →
    Step w.ctx M π rs o → Valid w M rs → Counts w.depthLimit M π

theorem nestRoom_of_nestCount (h : NestCount w A) : NestRoom w A :=
  fun π M rs o hπ he hc hs hV => makes_of_counts (h π M rs o hπ he hc hs hV)

theorem worldDepth_of_nestCount (h : NestCount w A) : WorldDepth w A :=
  worldDepth_of_nestRoom (nestRoom_of_nestCount h)

end OutcomeReach

end Lemma.Ir
