module

public import Proofs.QueryOutcomeReach
public import Proofs.Query.RustSearchTotalExt

/-! Part OE of goal 5, run 6: **`ReachedThrough` from typed progress** (`reachedThrough_of`).

Run 4a (`QueryOutcomeProgressCex.lean`) showed that a step prefix over outcomes of the world need
not complete over outcomes of the world: an unsettled place may have an ill-typed rigid value
(`x + 5` with `x = true`). What the demand of a read needs is weaker (`StepThrough`): some complete
step over outcomes of the world reads the place, whatever its prefix. It rests on four parts:

- `TypedPrefix`: a place that the rule of a reached place reads after outcomes of the world is also
  read after outcomes that the completion can take (`TypedOut`): typed for their places (`OutAll`,
  rigid values included, as `MemoTyW` asks), positive numbers at the size of a unit (`SizeMemo`), and
  at the places of the walk to an instance what their rules give (`WalkN`). A place that may have an
  ill-typed rigid value may have a `present` source (`pinned_typed`), so any violation; the rule
  reads on past a violation where it reads on past that value.
- `WorldProgressTyped`: at a reached place whose reads after outcomes of the world have such
  outcomes, the rule has a step, and every step prefix over such outcomes completes over such
  outcomes through the place read at its end (the totals of `RustSearchTotal*`, over the memo that
  keeps the prefix and has such an outcome elsewhere, and `Step.read_forced`). The outcome is one
  the completion can take at the place (`OutOk`).
- `WorldDepth` (run 4b: exactly `NestRoom`) and `ReadsBelow`, as before.

The induction on `μ` gives every reached place an outcome the completion can take, so its reads
after such outcomes have them, which is the premise of `WorldProgressTyped`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeReach

open Demand QueryDepthW.Family QueryDepthW.TS

variable {w : World} {A : Annotations} {π σ : Place}

/-- **An outcome that the completion of a step can take at `ρ`**, besides being an outcome of the
world: its value is typed at the place (`OutAll`, as `MemoTyW` asks), a positive number at the
size of a unit (`SizeMemo`), and at a place of the walk to an instance (`WalkPlace`) it is what the
rule gives from every memo (`WalkN`). -/
def OutOk (w : World) (A : Annotations) (ρ : Place) (o : Outcome) : Prop :=
  (∀ v, o = .val v → OutAll w A ρ v) ∧
    (∀ m u v, ρ.expr = .sizeOf m u → o = .val v → ∃ q, numOf v = some q ∧ 0 < q) ∧
    (WalkPlace w.ctx ρ → ∀ M, Step w.ctx M ρ [] o)

/-- An outcome of the world at `ρ` that the completion of a step can take. -/
def TypedOut (w : World) (A : Annotations) (ρ : Place) (o : Outcome) : Prop :=
  MayOut w ρ o ∧ OutOk w A ρ o

/-- **Premise (typed prefixes)**: a place that the rule of a reached place reads after outcomes of
the world is read by a step of the rule after outcomes that the completion can take. -/
def TypedPrefix (w : World) (A : Annotations) : Prop :=
  ∀ π σ, Reached w A π → ReadsAfter w π σ →
    ∃ (M : Memo) (rs : List Place) (o : Outcome) (k : Nat), Step w.ctx M π rs o ∧
      rs[k]? = some σ ∧ ∀ j < k, ∀ r o', rs[j]? = some r → M r = some o' → TypedOut w A r o'

/-- **Premise (typed progress)**: at a reached place that is no unknown element and no list
operator whose list may change, and whose reads after outcomes of the world have outcomes that the
completion can take, the rule has a step, and every step prefix over such outcomes completes over
such outcomes: a step reads the place read at the end of the prefix, every outcome it reads is one
the completion can take, and its outcome is one the completion can take at the place. -/
def WorldProgressTyped (w : World) (A : Annotations) : Prop :=
  ∀ π, Reached w A π → ¬ π.IsElement →
    (∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) →
    (∀ ρ, ReadsAfter w π ρ → ∃ o, TypedOut w A ρ o) →
    (∃ (M : Memo) (rs : List Place) (o : Outcome), Step w.ctx M π rs o) ∧
    ∀ (M : Memo) (rs : List Place) (o : Outcome) (k : Nat), Step w.ctx M π rs o →
      (∀ j < k, ∀ r o', rs[j]? = some r → M r = some o' → TypedOut w A r o') →
      ∃ (M' : Memo) (rs' : List Place) (o' : Outcome), Step w.ctx M' π rs' o' ∧
        (∀ r ∈ rs', ∀ o'', M' r = some o'' → TypedOut w A r o'') ∧
        (∀ σ, rs[k]? = some σ → σ ∈ rs') ∧ OutOk w A π o'

theorem TypedOut.valid {M : Memo} {rs : List Place}
    (h : ∀ r ∈ rs, ∀ o, M r = some o → TypedOut w A r o) : Valid w M rs :=
  fun r hr o ho => (h r hr o ho).1

/-- A place that is an unknown element, or a list operator whose list may change, is no place of
the walk to an instance. -/
theorem not_walkPlace (π : Place)
    (h : π.IsElement ∨ ∃ l b, π.expr.bodyOp? = some (l, b) ∧ w.Changes ⟨π.frame, l⟩) :
    ¬ WalkPlace w.ctx π := by
  obtain ⟨Φ, e⟩ := π
  rintro (⟨f, n, args, he⟩ | ⟨l, fb, he, -⟩) <;> simp only at he <;> subst he <;>
    rcases h with ⟨k, hk, -⟩ | ⟨l', b, hb, -⟩ <;> simp_all [Expr.bodyOp?]

/-- A violation is an outcome the completion can take at a place of no walk. -/
theorem outOk_violation {ρ : Place} {o : Outcome} (hn : o.NoValue) (hw : ¬ WalkPlace w.ctx ρ) :
    OutOk w A ρ o :=
  ⟨fun v hv => absurd hv (fun h => hn v h), fun _ _ v _ hv => absurd hv (fun h => hn v h),
    fun h => absurd h hw⟩

/-- **`ReachedThrough`, and an outcome the completion can take at every reached place**, from the
four parts. -/
theorem reached_through (hP : WorldProgressTyped w A) (hT : TypedPrefix w A)
    (hD : WorldDepth w A) (hB : ReadsBelow w A) :
    ∀ π, Reached w A π → (∀ σ, StepThrough w π σ) ∧ ∃ o, TypedOut w A π o := by
  intro π
  induction π using (InvImage.wf (μ w A) wellFounded_lt).induction with
  | _ π ih =>
    intro hπ
    have hout : ∀ ρ, ReadsAfter w π ρ → ∃ o, TypedOut w A ρ o := fun ρ hr =>
      (ih ρ (hB π ρ hπ hr) (reached_reads hπ hr)).2
    refine ⟨fun σ hr => ?_, ?_⟩
    · have ⟨he, hc, _⟩ := hr
      obtain ⟨M, rs, o, k, hs, hk, hpre⟩ := hT π σ hπ hr
      obtain ⟨M', rs', o', hs', hty, hσ, -⟩ := (hP π hπ he hc hout).2 M rs o k hs hpre
      have hV := TypedOut.valid hty
      exact ⟨M', rs', o', AStep.step hs' he hc (hD π M' rs' o' hπ he hc hs' hV), hV, hσ σ hk⟩
    · by_cases hf : π.IsElement ∨ ∃ l b, π.expr.bodyOp? = some (l, b) ∧ w.Changes ⟨π.frame, l⟩
      · have hn : (w.ctx.raise π.frame .present).NoValue := fun v hv => by simp [Ctx.raise] at hv
        have hv : ∀ v, w.ctx.raise π.frame .present = .val v → v.Rigid := fun v hv =>
          absurd hv (fun h => hn v h)
        have hm : MayOut w π (w.ctx.raise π.frame .present) := by
          rcases hf with he | ⟨l, b, hb, hc⟩
          · exact MayOut.unknown he hv
          · obtain ⟨Φ, e⟩ := π
            exact MayOut.changing hb hc hv
        exact ⟨_, hm, outOk_violation hn (not_walkPlace π hf)⟩
      · have he : ¬ π.IsElement := fun h => hf (Or.inl h)
        have hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩ :=
          fun l b hb hch => hf (Or.inr ⟨l, b, hb, hch⟩)
        obtain ⟨M, rs, o, hs⟩ := (hP π hπ he hc hout).1
        obtain ⟨M', rs', o', hs', hty, -, hok⟩ := (hP π hπ he hc hout).2 M rs o 0 hs
          (fun j hj => absurd hj (by omega))
        have hV := TypedOut.valid hty
        exact ⟨o', MayOut.step (AStep.step hs' he hc (hD π M' rs' o' hπ he hc hs' hV)) hV, hok⟩

/-- **`ReachedThrough` from the four parts.** -/
theorem reachedThrough_of (hP : WorldProgressTyped w A) (hT : TypedPrefix w A)
    (hD : WorldDepth w A) (hB : ReadsBelow w A) : ReachedThrough w A := fun π h =>
  have r := reached_through hP hT hD hB π h
  ⟨r.1, let ⟨o, ho⟩ := r.2; ⟨o, ho.1⟩⟩

/-! ## What is proven of `TypedPrefix`: an untyped value of a good place leaves room for a violation

An outcome of the world that the completion cannot take, at a good place, is a value that is not
typed (`OutAll`) or a size that is not positive; then the place may have a `present` source, so it
may have every violation (`MayOut.free`), and a violation is an outcome the completion can take at a
place of no walk. What is left of `TypedPrefix` is per rule: the rule reads on past a violation
where it reads on past that value, and where it reads on only past a boolean (`choose`, `find`), the
boolean is typed at the condition (`hcond` of `memoTyW_witnesses` is the same open point); at the
places of the walk, a value that is not what the rule gives stops the walk. -/

section Untyped

open QueryDepthW.QueryTwo

variable {L : Limits}

/-- A place that may have a `present` source may have every outcome with no value. -/
theorem mayOut_noValue_of_present {ρ : Place} (hp : MayBePresent w ρ) {o : Outcome}
    (hn : o.NoValue) : MayOut w ρ o :=
  let ⟨_, hm, hpp⟩ := hp
  MayOut.free hm hpp (fun v hv => absurd hv (fun h => hn v h))

/-- The rule of the size of a unit gives a positive number when it gives a value. -/
theorem step_sizeOf_val {c : Ctx} {M : Memo} {Φ : Frame} {m u : Nat} {rs : List Place}
    {o : Outcome} (hs : Step c M ⟨Φ, .sizeOf m u⟩ rs o) :
    ∀ v, o = .val v → ∃ q, numOf v = some q ∧ 0 < q := by
  cases hs with
  | sizeOf hΦ hD he hh ho =>
    intro v hv
    subst hv
    rename_i oe
    cases oe with
    | violation => simp [sizeOut] at ho
    | val x =>
      simp only [sizeOut] at ho
      split at ho
      · next q hq =>
        split_ifs at ho with hle
        · simp [Ctx.raise] at ho
        · cases ho
          exact ⟨q, hq, lt_of_not_ge hle⟩
      · cases ho

/-- A value at the size of a unit is a positive number, or the place may have a `present`
source. -/
theorem size_or_present {ρ : Place} {m u : Nat} (he : ρ.expr = .sizeOf m u) {v : Value}
    (h : MayOut w ρ (.val v)) : (∃ q, numOf v = some q ∧ 0 < q) ∨ MayBePresent w ρ := by
  rcases classify h with hp | ⟨M, rs, hA, -⟩
  · exact Or.inr hp
  · left
    obtain ⟨Φ, e⟩ := ρ
    simp only at he
    subst he
    cases hA with
    | step hs _ _ _ => exact step_sizeOf_val hs v rfl
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

/-- **A value of a good place is typed, and a positive number at a size, or the place may have a
`present` source** (`pinned_typed`). -/
theorem typedVal_or_present (H : Hyp w A L) {ρ : Place} (hg : GoodP w A ρ) {v : Value}
    (h : MayOut w ρ (.val v)) :
    (OutAll w A ρ v ∧ ∀ m u, ρ.expr = .sizeOf m u → ∃ q, numOf v = some q ∧ 0 < q) ∨
      MayBePresent w ρ := by
  by_cases hp : MayBePresent w ρ
  · exact Or.inr hp
  · refine Or.inl ⟨pinned_typed H ρ hg v h hp, fun m u he => ?_⟩
    rcases size_or_present he h with hq | hq
    · exact hq
    · exact absurd hq hp

/-- **Every good place with an outcome has one that is typed and positive at a size**: its own, or
a violation of its `present` source. -/
theorem typed_exists (H : Hyp w A L) {ρ : Place} (hg : GoodP w A ρ) {o : Outcome}
    (h : MayOut w ρ o) : ∃ o', MayOut w ρ o' ∧ (∀ v, o' = .val v → OutAll w A ρ v) ∧
      ∀ m u v, ρ.expr = .sizeOf m u → o' = .val v → ∃ q, numOf v = some q ∧ 0 < q := by
  cases o with
  | violation S hS =>
    refine ⟨_, h, ?_, ?_⟩
    · intro v hv
      cases hv
    · intro _ _ v _ hv
      cases hv
  | val v =>
    rcases typedVal_or_present H hg h with ⟨hty, hsz⟩ | hp
    · refine ⟨_, h, fun v' hv' => ?_, fun m u v' he hv' => ?_⟩
      · cases hv'; exact hty
      · cases hv'; exact hsz m u he
    · obtain ⟨p, hm, hpp⟩ := hp
      have hn := hasPresent_noValue hpp
      exact ⟨p, hm, fun v hv => absurd hv (fun h' => hn v h'),
        fun _ _ v _ hv => absurd hv (fun h' => hn v h')⟩

end Untyped

end OutcomeReach

end Lemma.Ir
