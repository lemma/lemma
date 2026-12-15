module

public import Proofs.QueryOutcomeReach
public import Proofs.Steps.PinnedTyped
public import Proofs.ReadsSupExists

/-! Part OE of goal 5, run 4a: **`WorldProgress` and `StepCompletes` are false as stated.**

A place that may still change may have any rigid value (`MayOut.opened`, `free`, `split`,
`unknown`, `pickFree`, `changing`), also one of another type than its expression's. A strict
operator whose first operand has such a value and whose second operand has only a value of its type
has a step only when the second operand is a violation: `strict` applies the operation when every
operand is a value, and the primitive has no result for operands of two types
(`Op.apply`: `add` of a boolean and a number is `none`). So the step prefix that reads the first
operand at the boolean `true` (an outcome of the world) and the second at a violation (any memo) has
no completion over outcomes of the world: the second operand, the number literal `5`, has only the
number `5` (`mayOut_number`).

- `stepCompletes_false`: in every world, at `⟨Φ, prim add [x, number 5]⟩` where `⟨Φ, x⟩` may be the
  boolean `true`, `StepCompletes` fails (`k = 1`).
- `worldProgress_false`: if such a place is reached, `WorldProgress` fails: the reads after outcomes
  of the world (`ReadsAfter`) are the two operands, which have outcomes, so its premise holds, and its
  second conjunct is the same completion.
- `name_true_of_unsettled`: the name of a member whose expression is a `given` that no argument binds
  and whose value may still change (`World.Unsettled`) may be the boolean `true` (`MayOut.opened`,
  then `Step.name`); `accepting_unsettled`: in the accepting world every member that a request can
  supply (`KeyOf`, at a key with no position `0`) is unsettled.

So for a program with a member `x: given` of a number type and a member `r: x + 5`, the place of
`r` in the root frame, in the accepting world of a setup, has no `StepCompletes`, and when it is
reached (the place of an entry of `total`) `WorldProgress` fails. Not checked in Lean: that some
`Setup c A L` has such a program and an entry at that place.

Run 6 removed both statements from `QueryOutcomeReach.lean` (replaced by `StepThrough`, which keeps
no prefix outcome, and the typed progress of `QueryOutcomeProgress.lean`); they are stated here, as
they were, for the counterexample. -/

@[expose] public section

namespace Lemma.Ir.OutcomeReach

open Classical QueryDepthW.TS QueryDepthW.Family

variable {w : World} {A : Annotations}

/-! ## The two statements refuted (run 3's, removed from `QueryOutcomeReach.lean` in run 6) -/

/-- **Step completion at `π`** (run 3): every step of the rule of `π` (no unknown element, no list
operator whose list may change) whose reads before the position `k` have outcomes of the world in
its memo completes: a rule step `AStep` over a memo of outcomes of the world (`Valid`) reads the
same places up to and with the position `k`, with the same outcomes before it. -/
def StepCompletes (w : World) (π : Place) : Prop :=
  ∀ (M : Memo) (rs : List Place) (o : Outcome) (k : Nat), Step w.ctx M π rs o →
    ¬ π.IsElement → (∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) →
    (∀ j < k, ∀ r o', rs[j]? = some r → M r = some o' → MayOut w r o') →
    ∃ (M' : Memo) (rs' : List Place) (o' : Outcome), AStep w M' π rs' o' ∧ Valid w M' rs' ∧
      rs'.take (k + 1) = rs.take (k + 1) ∧ ∀ j < k, ∀ r, rs[j]? = some r → M' r = M r

/-- **World progress** (run 3): at a reached place that is no unknown element and no list operator
whose list may change, and whose possible reads after outcomes of the world (`ReadsAfter`) have
outcomes, the rule has a step, and every step prefix over outcomes of the world completes to a step
over outcomes of the world that reads the same places up to and with the position `k`, with the
same outcomes before it. -/
def WorldProgress (w : World) (A : Annotations) : Prop :=
  ∀ π, Reached w A π → ¬ π.IsElement →
    (∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) →
    (∀ ρ, ReadsAfter w π ρ → ∃ o, MayOut w ρ o) →
    (∃ (M : Memo) (rs : List Place) (o : Outcome), Step w.ctx M π rs o) ∧
    ∀ (M : Memo) (rs : List Place) (o : Outcome) (k : Nat), Step w.ctx M π rs o →
      (∀ j < k, ∀ r o', rs[j]? = some r → M r = some o' → MayOut w r o') →
      ∃ (M' : Memo) (rs' : List Place) (o' : Outcome), Step w.ctx M' π rs' o' ∧
        Valid w M' rs' ∧ rs'.take (k + 1) = rs.take (k + 1) ∧
        ∀ j < k, ∀ r, rs[j]? = some r → M' r = M r

/-- `add` of a boolean and a number has no result. -/
theorem primOut_add_bool_num (c : Ctx) (Φ : Frame) (b : Bool) (q : ℚ) :
    primOut c Φ .add [.bool b, .num q] = none := by
  simp [primOut, Op.apply, view]

/-- The place of the counterexample: `x + 5` in the frame `Φ`. -/
def cexPlace (Φ : Frame) (x : Expr) : Place := ⟨Φ, .prim .add [x, .number 5]⟩

theorem cex_not_element (Φ : Frame) (x : Expr) : ¬ (cexPlace Φ x).IsElement := by
  rintro ⟨k, hk, -⟩
  cases hk

theorem cex_no_body (Φ : Frame) (x : Expr) :
    ∀ l b, (cexPlace Φ x).expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨(cexPlace Φ x).frame, l⟩ := by
  intro l b hb
  simp [cexPlace, Expr.bodyOp?] at hb

/-- The memo of the prefix: `true` at `⟨Φ, x⟩`, a violation elsewhere. -/
noncomputable def cexMemo (c : Ctx) (Φ : Frame) (x : Expr) : Memo := fun r =>
  if r = ⟨Φ, x⟩ then some (.val (.bool true)) else some (c.raise Φ .present)

/-- The operand `x` is not the literal `5` when it may be `true`. -/
theorem cex_ne (hx : MayOut w ⟨Φ, x⟩ (.val (.bool true))) : x ≠ .number 5 := by
  intro he
  have := mayOut_number hx he
  cases this

/-- The step of the prefix: `true`, then a violation, gives the violation. -/
theorem cex_step (hx : MayOut w ⟨Φ, x⟩ (.val (.bool true))) :
    ∃ o, Step w.ctx (cexMemo w.ctx Φ x) (cexPlace Φ x) [⟨Φ, x⟩, ⟨Φ, .number 5⟩] o := by
  have hne : (⟨Φ, .number 5⟩ : Place) ≠ ⟨Φ, x⟩ := by
    intro h
    cases h
    exact cex_ne hx rfl
  have hg : Gets (cexMemo w.ctx Φ x) ([x, .number 5].map fun e => (⟨Φ, e⟩ : Place))
      [.val (.bool true), w.ctx.raise Φ .present] := by
    refine Gets.cons (by simp [cexMemo]) (Gets.cons ?_ Gets.nil)
    simp [cexMemo, hne]
  obtain ⟨o, ho⟩ := combined_isSome (os := [.val (.bool true), w.ctx.raise Φ .present])
    (by simp [Ctx.raise, Outcome.IsVal])
  refine ⟨o, Step.prim hg ?_⟩
  unfold strict
  split
  · next h => simp [Ctx.raise, Outcome.IsVal] at h
  · exact ho

/-- No step of `x + 5` over a memo with `true` at `⟨Φ, x⟩` whose read of the literal is an outcome
of the world. -/
theorem cex_no_completion {M' : Memo} {rs' : List Place} {o' : Outcome}
    (hs : Step w.ctx M' (cexPlace Φ x) rs' o') (hV : Valid w M' rs')
    (hx : M' ⟨Φ, x⟩ = some (.val (.bool true))) : False := by
  simp only [cexPlace] at hs
  cases hs with
  | prim hg ho =>
    cases hg with
    | cons h1 hr =>
      cases hr with
      | cons h2 hr2 =>
        cases hr2
        rw [hx] at h1
        cases h1
        have hy := mayOut_number (hV _ (by simp) _ h2) rfl
        subst hy
        unfold strict at ho
        simp [Outcome.IsVal, Outcome.value?, primOut_add_bool_num] at ho

/-- **`StepCompletes` is false** at `x + 5` when `⟨Φ, x⟩` may be `true`, in every world. -/
theorem stepCompletes_false (hx : MayOut w ⟨Φ, x⟩ (.val (.bool true))) :
    ¬ StepCompletes w (cexPlace Φ x) := by
  intro hC
  obtain ⟨o, hs⟩ := cex_step hx
  obtain ⟨M', rs', o', hA, hV, -, hag⟩ := hC _ _ o 1 hs (cex_not_element Φ x) (cex_no_body Φ x)
    (fun j hj r o'' hr hM => by
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
      subst hr
      simp [cexMemo] at hM
      subst hM
      exact hx)
  have hx' : M' ⟨Φ, x⟩ = some (.val (.bool true)) := by
    rw [hag 0 (by omega) _ rfl]
    simp [cexMemo]
  cases hA with
  | step h _ _ _ => exact cex_no_completion h hV hx'
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

/-- The reads of `x + 5` after outcomes of the world are its operands, which have outcomes. -/
theorem cex_reads_out (hx : MayOut w ⟨Φ, x⟩ (.val (.bool true))) :
    ∀ ρ, ReadsAfter w (cexPlace Φ x) ρ → ∃ o, MayOut w ρ o := by
  rintro ρ ⟨-, -, M, rs, o, k, hs, hk, -⟩
  simp only [cexPlace] at hs
  cases hs with
  | prim _ _ =>
    simp only [List.map_cons, List.map_nil] at hk
    rcases k with _ | _ | k
    · cases hk; exact ⟨_, hx⟩
    · cases hk
      refine ⟨_, MayOut.step (M := fun _ => none) (rs := [])
        (AStep.step Step.number ?_ (fun l b hb => by simp [Expr.bodyOp?] at hb) Value.DepthLE.num)
        (fun r hr => by cases hr)⟩
      rintro ⟨k, hk', -⟩
      cases hk'
    · simp at hk

/-- **`WorldProgress` is false** when `x + 5` is reached and `⟨Φ, x⟩` may be `true`. -/
theorem worldProgress_false (hR : Reached w A (cexPlace Φ x))
    (hx : MayOut w ⟨Φ, x⟩ (.val (.bool true))) : ¬ WorldProgress w A := by
  intro hP
  obtain ⟨o, hs⟩ := cex_step hx
  obtain ⟨M', rs', o', hs', hV, -, hag⟩ :=
    (hP _ hR (cex_not_element Φ x) (cex_no_body Φ x) (cex_reads_out hx)).2 _ _ o 1 hs
      (fun j hj r o'' hr hM => by
        have hj0 : j = 0 := by omega
        subst hj0
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
        subst hr
        simp [cexMemo] at hM
        subst hM
        exact hx)
  have hx' : M' ⟨Φ, x⟩ = some (.val (.bool true)) := by
    rw [hag 0 (by omega) _ rfl]
    simp [cexMemo]
  exact cex_no_completion hs' hV hx'

/-- **The name of an unsettled `given` may be `true`**: `MayOut.opened` at the member, then
`Step.name`. -/
theorem name_true_of_unsettled {Φ : Frame} {l : Nat} {D : Definition} {m : MemberDecl}
    {fb : Option Expr} (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D)
    (hm : D.member l = some m) (hg : m.expr = .given l fb) (hb : Φ.instance.argument l = none)
    (hs : w.Unsettled (Φ.instance.frame l) l m.ty) :
    MayOut w ⟨Φ, .name l⟩ (.val (.bool true)) := by
  have hmem : MayOut w ⟨Φ.instance.frame l, m.expr⟩ (.val (.bool true)) := by
    rw [hg]
    exact MayOut.opened (Φ := Φ.instance.frame l) (fb := fb) (D := D) (m := m)
      (by simpa [Instance.frame, Frame.instance] using hb)
      (by simpa [Instance.frame, Frame.instance] using hD) hm hs
      (fun v hv => by cases hv; exact Value.Rigid.scalar (by simp [view]))
  refine MayOut.step (M := fun r => if r = ⟨Φ.instance.frame l, m.expr⟩ then
      some (.val (.bool true)) else none)
    (AStep.step (Step.name hD hm (by simp)) ?_ (fun l b hb => by simp [Expr.bodyOp?] at hb)
      Value.DepthLE.bool) ?_
  · rintro ⟨k, hk, -⟩
    cases hk
  · intro r hr o ho
    simp only [List.mem_singleton] at hr
    subst hr
    simp at ho
    subst ho
    exact hmem

/-- A key with no position `0` matches itself. -/
theorem key_matches_self : ∀ (k : Key), (∀ s ∈ k, s ≠ .position 0) → Key.Matches k k
  | [], _ => List.Forall₂.nil
  | s :: k, h => by
    refine List.Forall₂.cons ?_ (key_matches_self k fun s' hs' => h s' (by simp [hs']))
    have hs := h s (by simp)
    unfold Segment.Matches
    split <;> simp_all

/-- **In the accepting world, a member that a request can supply is unsettled.** -/
theorem accepting_unsettled {c : Ctx} {L : Limits} {Ch : Place → Prop} {Φ : Frame} {l : Nat}
    {T : Ty} (hk : c.evidence.KeyOf c.prog (Φ.keyOf l))
    (hz : ∀ s ∈ Φ.keyOf l, s ≠ .position 0) : (c.acceptingCh A L Ch).Unsettled Φ l T :=
  Or.inl ⟨Φ.keyOf l, key_matches_self _ hz, hk⟩

end Lemma.Ir.OutcomeReach
