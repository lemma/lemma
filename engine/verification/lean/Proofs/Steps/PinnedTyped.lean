module
public import Proofs.QueryTwo
public import Proofs.Steps.WorldSide
public import Proofs.Stability
public import Proofs.QueryFamilyRows

/-! In a world of a plan (`Hyp`: the widening world
and the accepting world), a good place that may have no `present` source has values that are typed,
rigid ones included.

A value that is not rigid is typed by world type soundness (`mayOut_ok`). A rigid value comes from a rule
of the place (`QueryTwo.classify`), as every other way of a place gives it a `present` source. The
proof is by induction on `μ`, as `QueryTwo.two_good`:

- `member`, `head`, `tail`, `found` pass on the value of one place `ρ`, below the place. When `ρ`
  may be `present`, so may the place; otherwise its value is typed by induction, and the transport
  lemmas of world type soundness carry the type over.
- `keys` gives a boolean (`unique`) or a table (`index`).
- `step` (`step_kept`, shared with `pinned_keyed`): the memo that keeps the values of the run that
  are typed and has a `present` outcome at the other reads (`keptMemo`) still runs the rule
  (`Step.keep`); it keeps what the run owes (`Step.ob`), so its outcome is the value of the run or
  has a `present` source, and the second makes the place `present`. A rule whose memo of typed values gives a rigid value gives a typed one
  (`RigidStepTS`). The rules that `Step.keep` leaves out (`Special`) give typed rigid values from any
  memo (`RigidSpecialTS`).

`RigidStepTS` and `RigidSpecialTS` are the rigid step type soundness (part c of G2a); they are
stated here and proven family by family. -/

@[expose] public section

namespace Lemma.Ir.QueryDepthW.TS

open Classical QueryTwo

variable {A : Annotations}

/-- A value is typed at a place: it has every type of the expression of the place, at every scope in
which the place is well typed. -/
def OutAll (w : World) (A : Annotations) (π : Place) (v : Value) : Prop :=
  ∀ d Γ a, PlaceTyW w.ctx.prog A π d Γ a → ∀ T, Typed w.ctx.prog Γ π.expr T →
    ValTyW w.ctx.prog A π.frame v T

/-- Rigid step type soundness, for a memo of typed values: a rigid value that a rule gives is typed. -/
def RigidStepTS (w : Late.World) (A : Annotations) : Prop :=
  ∀ (M : Memo) (π : Place) (rs : List Place) (v : Value), Step w.ctx M π rs (.val v) →
    ¬ π.IsElement → v.Rigid → MemoTyW w.ctx.prog A M → LitMemo M → OutAll w A π v

/-- Rigid step type soundness of the rules that `Step.keep` leaves out, for any memo. -/
def RigidSpecialTS (w : Late.World) (A : Annotations) : Prop :=
  ∀ (M : Memo) (π : Place) (rs : List Place) (v : Value), Step w.ctx M π rs (.val v) →
    Special w.ctx M π → v.Rigid → OutAll w A π v

/-! ## The place of a literal number -/

/-- The place of a literal number has only that number. -/
theorem mayOut_number {w : Late.World} {q : ℚ} :
    ∀ {π : Place} {o : Outcome}, Late.MayOut w π o → π.expr = .number q → o = .val (.num q)
  | ⟨_, _⟩, _, .step h _, he => by
    simp only at he
    subst he
    cases h with
    | step hs _ _ => cases hs; rfl
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  | _, _, .free h₁ hp _, he =>
    absurd ((mayOut_number h₁ he) ▸ hp) (fun h => Lemma.Ir.QuerySimStepBasic.hasPresent_noValue h _ rfl)
  | _, _, .split h₁ h₂ hne _, he =>
    absurd ((mayOut_number h₁ he).trans (mayOut_number h₂ he).symm) hne.1
  | _, _, .opened .., he => by simp at he
  | _, _, .unknown ⟨_, hk, _⟩ _, he => by rw [he] at hk; cases hk
  | _, _, .element .., he => by simp at he
  | _, _, .pick hx .., he => by simp only at he; subst he; cases hx
  | _, _, .pickFree hx .., he => by simp only at he; subst he; cases hx
  | _, _, .product .., he => by simp at he
  | _, _, .changing hb .., he => by simp only at he; subst he; cases hb
  | _, _, .lateMember .., he => by simp at he

/-- A literal number is typed at its place. -/
theorem outAll_number {w : World} {Φ : Frame} {q : ℚ} : OutAll w A ⟨Φ, .number q⟩ (.num q) := by
  intro d Γ a _ T hT
  obtain ⟨T', hs, hP⟩ := Typed.principal hT
  cases hP with
  | number hf => exact valTyW_sub (ValTyW.scalar (E := .number) hf) hs

/-! ## The memo of the values of a run that have a property -/

/-- The run of a rule reads `rs` from `M`: the memo that keeps the values that have `Q` and has `P`
at the reads whose value has not. -/
noncomputable def keptMemo (Q : Place → Value → Prop) (M : Memo) (rs : List Place)
    (P : Place → Outcome) : Memo := fun r =>
  if r ∈ rs ∧ ∃ v, M r = some (.val v) ∧ ¬ Q r v then some (P r)
  else if r ∈ rs then M r else none

theorem keptMemo_cases {Q : Place → Value → Prop} {M : Memo} {rs : List Place}
    {P : Place → Outcome} {r : Place} {o : Outcome} (h : keptMemo Q M rs P r = some o) :
    r ∈ rs ∧ ((o = P r ∧ ∃ v, M r = some (.val v) ∧ ¬ Q r v) ∨
      (M r = some o ∧ ∀ v, M r = some (.val v) → Q r v)) := by
  unfold keptMemo at h
  split_ifs at h with h1 h2
  · cases h
    exact ⟨h1.1, Or.inl ⟨rfl, h1.2⟩⟩
  · refine ⟨h2, Or.inr ⟨h, fun v hv => ?_⟩⟩
    by_contra hn
    exact h1 ⟨h2, v, hv, hn⟩

/-! ## The induction -/

section

/-- A rule of a place that reads one place `ρ` and passes on its outcome: when `ρ` may be `present`,
so may the place. -/
theorem present_of_single {w : Late.World} {π ρ : Place} {p : Outcome} {rs : List Place}
    (hA : Late.AStep w (single ρ p) π rs p) (hp : Late.MayOut w ρ p) (hpp : p.HasPresent) :
    Late.MayBePresent w π :=
  ⟨p, Late.MayOut.step hA (single_reads hp rs), hpp⟩

/-- The values of a place are typed when they are not rigid (`mayOut_ok`). -/
theorem outAll_of_not_rigid {w : Late.World} (S : w.Sound) (H : Hyp w A) {π : Place} {v : Value}
    (h : Late.MayOut w π (.val v)) (hr : ¬ v.Rigid) : OutAll w A π v :=
  fun d Γ a hP T hT => mayOut_ok H (h.sound S) v rfl hr d Γ a hP T hT

/-- A forced thunk passes on the value of its place, or a ready value. -/
theorem forces_cases {M : Memo} {t : Thunk} {rt : List Place} {v : Value}
    (h : Forces M t rt (.val v)) :
    (t = .ready v ∧ rt = []) ∨ ∃ e Ψ, t = .pending e Ψ ∧ rt = [⟨Ψ, e⟩] ∧ M ⟨Ψ, e⟩ = some (.val v) := by
  cases h with
  | ready => exact Or.inl ⟨rfl, rfl⟩
  | pending hm => exact Or.inr ⟨_, _, rfl, rfl, hm⟩

/-- A forced value of a read that is typed is forced from a memo whose values are all typed. -/
theorem pick_memo {w : Late.World} {M : Memo} {t : Thunk} {rt : List Place} {v : Value}
    (h : Forces M t rt (.val v))
    (hρ : ∀ e Ψ, t = .pending e Ψ → rt = [⟨Ψ, e⟩] → M ⟨Ψ, e⟩ = some (.val v) →
      OutAll w A ⟨Ψ, e⟩ v) :
    ∃ M' : Memo, Forces M' t rt (.val v) ∧
      ∀ r o', M' r = some o' → OutOKP (fun _ => True) w A r o' := by
  rcases forces_cases h with ⟨rfl, rfl⟩ | ⟨e, Ψ, rfl, rfl, hM⟩
  · exact ⟨fun _ => none, Forces.ready, fun r o' h => by cases h⟩
  · refine ⟨single ⟨Ψ, e⟩ (.val v), forces_single, fun r o' hm => ?_⟩
    obtain ⟨rfl, rfl⟩ := single_some hm
    intro x hx _
    cases hx
    exact hρ e Ψ rfl rfl hM

/-- `unique` gives a boolean, `index` a table. -/
theorem keyedOut_val {c : Ctx} {Φ : Frame} {b : Bool} {vs : List Value} {v : Value}
    (h : keyedOut c Φ b vs = some (.val v)) :
    (b = false ∧ ∃ x, v = .bool x) ∨ (b = true ∧ ∃ rows, v = .keyed rows) := by
  unfold keyedOut at h
  obtain ⟨rows, -, h⟩ := Option.bind_eq_some_iff.mp h
  by_cases h1 : emptyParts rows ≠ [] ∨ (b = true ∧ ¬ Distinct rows)
  · simp only [h1, ↓reduceIte] at h
    unfold Ctx.raiseAll at h
    exact absurd rfl (Lemma.Ir.RankFamE.violationOf_noValue h v)
  · simp only [h1, ↓reduceIte] at h
    by_cases hd : Distinct rows
    · simp only [hd, ↓reduceIte] at h
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Outcome.val.injEq] at h
        subst h
        exact Or.inl ⟨rfl, _, rfl⟩
      · simp only [↓reduceIte, Option.some.injEq, Outcome.val.injEq] at h
        subst h
        exact Or.inr ⟨rfl, _, rfl⟩
    · simp only [hd, ↓reduceIte, Option.some.injEq, Outcome.val.injEq] at h
      subst h
      cases b
      · exact Or.inl ⟨rfl, _, rfl⟩
      · exact absurd (Or.inr ⟨rfl, hd⟩) h1

end

/-- **The step case of the pinned inductions**: a property `Q` of the values of places holds for a
value `v` that the rule of a place that may have no `present` source gives from outcomes that its
reads may have, when it holds for the values of the reads that may have no `present` source
(`hT`), for the number of a literal (`hlit`), for every run of the rule from a memo whose values
all have `Q` (`hst`), and for the rules that `Step.keep` leaves out (`hsp`). The memo that keeps the
values of the run with `Q` and has a `present` outcome at the other reads (`keptMemo`) still runs
the rule (`Step.keep`) and keeps what the run owes (`Step.ob`): its outcome is `v`, or has a
`present` source, and the second makes the place `present`. -/
theorem step_kept {w : Late.World} (Q : Place → Value → Prop) (hlit : ∀ Φ q, Q ⟨Φ, .number q⟩ (.num q))
    {π : Place} {v : Value}
    (hst : ∀ (M : Memo) (rs : List Place), Step w.ctx M π rs (.val v) →
      (∀ ρ x, M ρ = some (.val x) → Q ρ x) → LitMemo M → Q π v)
    (hsp : ∀ (M : Memo) (rs : List Place), Step w.ctx M π rs (.val v) → Special w.ctx M π →
      Q π v)
    {M : Memo} {rs : List Place} (hs : Step w.ctx M π rs (.val v)) (he : ¬ π.IsElement)
    (hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩)
    (hl : ∀ x, π.expr.through? = some x → w.CutAt π.frame x →
      ∃ t ks, π.expr = .lookup t ks)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → Late.MayOut w r o') (hnp : ¬ Late.MayBePresent w π)
    (hT : ∀ r ∈ rs, ∀ v', M r = some (.val v') → ¬ Late.MayBePresent w r → Q r v') : Q π v := by
  by_cases hspc : Special w.ctx M π
  · exact hsp M rs hs hspc
  let P : Place → Outcome := fun r =>
    if h : Late.MayBePresent w r then Classical.choose h else w.ctx.raise r.frame .present
  have hPs : ∀ r ∈ rs, ∀ v', M r = some (.val v') → ¬ Q r v' →
      Late.MayOut w r (P r) ∧ (P r).HasPresent := by
    intro r hm v' hM hn
    have hmp : Late.MayBePresent w r := by
      by_contra h
      exact hn (hT r hm v' hM h)
    have hPr : P r = Classical.choose hmp := by simp [P, hmp]
    rw [hPr]
    exact Classical.choose_spec hmp
  let M' := keptMemo Q M rs P
  have hk : Keeps M M' rs := by
    intro r hm
    by_cases h1 : ∃ v', M r = some (.val v') ∧ ¬ Q r v'
    · obtain ⟨v', hM, hn⟩ := h1
      have hval : M' r = some (P r) := by
        show keptMemo Q M rs P r = some (P r)
        unfold keptMemo
        split_ifs with h2
        · rfl
        · exact absurd ⟨hm, v', hM, hn⟩ h2
      exact Or.inr ⟨P r, hval, Lemma.Ir.QuerySimStepBasic.hasPresent_noValue (hPs r hm v' hM hn).2⟩
    · left
      show keptMemo Q M rs P r = M r
      unfold keptMemo
      split_ifs with h2
      · exact absurd h2.2 h1
      · rfl
  obtain ⟨rs', o', h'⟩ := Step.keep hk hspc hs
  have hv' : ∀ r ∈ rs', ∀ y, M' r = some y → Late.MayOut w r y := by
    intro r _ y hy
    obtain ⟨hm, (⟨rfl, v', hM, hn⟩ | ⟨hM, -⟩)⟩ := keptMemo_cases hy
    · exact (hPs r hm v' hM hn).1
    · exact hr r hm y hM
  let Mr : Memo := fun r => if r ∈ rs then M r else none
  have hsr : Step w.ctx Mr π rs (.val v) := Step.congr hs (fun r hr' => by simp [Mr, hr'])
  have hRel : M'.Rel Mr := by
    intro r a b ha hb
    obtain ⟨hm, (⟨rfl, v', hM, hn⟩ | ⟨hM, -⟩)⟩ := keptMemo_cases ha
    · have hp := (hPs r hm v' hM hn).2
      exact Ob.triv (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp) (hasPresent_not_allFinal hp)
    · simp only [Mr, hm, ↓reduceIte] at hb
      rw [hM] at hb
      cases hb
      exact Ob.refl _
  have hext : ∀ k x, w.ctx.req k = some x → w.ctx.req k = some x := fun _ _ h => h
  have hnew : NewKeysOk w.ctx w.ctx.req := fun _ h1 h2 => absurd h1 h2
  have ob := Step.ob hRel hext hnew (fun _ _ _ _ h => h) h' hsr
  by_cases hAF : o'.AllFinal
  · have ho' : o' = .val v := (ob.2 hAF).symm
    subst ho'
    refine hst M' rs' h' (fun ρ x hx => ?_) (fun Φ q o hx => ?_)
    · obtain ⟨hm, (⟨hP, v', hM, hn⟩ | ⟨hM, hall⟩)⟩ := keptMemo_cases hx
      · exact absurd hP.symm (fun h => Lemma.Ir.QuerySimStepBasic.hasPresent_noValue (hPs ρ hm v' hM hn).2 x h)
      · exact hall x hM
    · obtain ⟨hm, (⟨rfl, v', hM, hn⟩ | ⟨hM, -⟩)⟩ := keptMemo_cases hx
      · have hq := mayOut_number (hr _ hm _ hM) rfl
        cases hq
        exact absurd (hlit _ _) hn
      · exact mayOut_number (hr _ hm _ hM) rfl
  · have hp := hasPresent_of_not_allFinal hAF
    exact absurd ⟨o', Late.MayOut.step (Late.AStep.step h' he hc
      fun x hx h => Late.Short.none (Or.inr (hl x hx h)) (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp)) hv', hp⟩ hnp


/-- **G2a, from rigid step type soundness**: in a world of a plan, a good place that may have no
`present` source has only typed values. -/
theorem pinned_typed_of {w : Late.World} (F : Family.FamWorld w A) (hst : RigidStepTS w A)
    (hsp : RigidSpecialTS w A) :
    ∀ π, Late.GoodP w A π → ∀ v, Late.MayOut w π (.val v) → ¬ Late.MayBePresent w π → OutAll w A π v := by
  have H := F.hyp
  have hR := F.ranked
  intro π
  induction π using (InvImage.wf (μ w A) wellFounded_lt).induction with
  | _ π IH =>
  intro hg v hv hnp
  by_cases hrig : v.Rigid
  swap
  · exact outAll_of_not_rigid F.sound H hv hrig
  rcases classify F.tops hv with hp | ⟨M, rs, hA, hr⟩
  · exact absurd hp hnp
  have hT : ∀ r ∈ rs, ∀ v', M r = some (.val v') → ¬ Late.MayBePresent w r → OutAll w A r v' :=
    fun r hm v' hM hn =>
      have h := hR.step hg hA hr r hm
      IH r h.2 h.1 v' (hr r hm _ hM) hn
  -- a read that passes its value on: typed by induction, or `present` and so is the place
  have hpass : ∀ ρ ∈ rs, M ρ = some (.val v) → (∀ p, Late.MayOut w ρ p → p.HasPresent →
      Late.MayBePresent w π) → OutAll w A ρ v := by
    intro ρ hρ hM hpres
    by_cases hmp : Late.MayBePresent w ρ
    · obtain ⟨p, hp, hpp⟩ := hmp
      exact absurd (hpres p hp hpp) hnp
    · exact hT ρ hρ v hM hmp
  cases hA with
  | step hs he hc =>
    exact step_kept (fun ρ x => OutAll w A ρ x) (fun _ _ => outAll_number)
      (fun M' rs' h' hM hL => hst M' π rs' v h' he hrig hM hL)
      (fun M' rs' h' hspc => hsp M' π rs' v h' hspc hrig) hs he hc
      (Family.through_lookup F.tops hnp) hr hnp hT
  | supplied hb hD hm hs _ =>
    exact absurd (present_of fun _ hv => Late.MayOut.opened hb hD hm hs hv) hnp
  | member hj hD hm hM hcut =>
    have hρ := hpass _ (by simp) hM (fun p hp hpp =>
      present_of_single (Late.AStep.member hj hD hm (single_eq _ p) hcut) hp hpp)
    have hOe : OutOK w A _ (.val (.inst _)) := mayOut_ok H (hj.sound F.sound)
    refine (aStep_member_ok H (R := fun _ => True) hOe hD hm (single_eq _ (.val v))
      (fun r _ o' h => ?_)).2 v rfl trivial
    obtain ⟨rfl, rfl⟩ := single_some h
    intro x hx _
    cases hx
    exact hρ
  | head hl hvl hF hcut =>
    obtain ⟨M', hF', hr'⟩ := pick_memo hF fun e Ψ ht' hrt hM => by
      subst ht' hrt
      exact hpass _ (by simp) hM (fun p hp hpp =>
        present_of_single (Late.AStep.head hl hvl forces_single) hp hpp)
    exact (aStep_pick_ok H (R := fun _ => True) (Or.inl rfl) (mayOut_ok H (hl.sound F.sound)) hvl
      List.mem_cons_self hF' (fun r _ o' h => hr' r o' h)).2 v rfl trivial
  | tail hl hvl ht hF hcut =>
    obtain ⟨M', hF', hr'⟩ := pick_memo hF fun e Ψ ht' hrt hM => by
      subst ht' hrt
      exact hpass _ (by simp) hM (fun p hp hpp =>
        present_of_single (Late.AStep.tail hl hvl ht forces_single) hp hpp)
    exact (aStep_pick_ok H (R := fun _ => True) (Or.inr rfl) (mayOut_ok H (hl.sound F.sound)) hvl
      (List.mem_of_getLast? ht) hF' (fun r _ o' h => hr' r o' h)).2 v rfl trivial
  | found hl hvl ht hf hc hF hch =>
    obtain ⟨M', hF', hr'⟩ := pick_memo hF fun e Ψ ht' hrt hM => by
      subst ht' hrt
      exact hpass _ (List.mem_append_right _ (List.mem_singleton_self _)) hM (fun p hp hpp =>
        present_of_single (Late.AStep.found hl hvl ht hf hc forces_single hch) hp hpp)
    exact (aStep_found_ok H (R := fun _ => True) (mayOut_ok H (hl.sound F.sound)) hvl ht hF'
      (fun r _ o' h => hr' r o' h)).2 v rfl trivial
  | keys hx hl hvl hK ho =>
    rcases Family.strict_cases ho with ⟨vs, -, hf⟩ | hn
    · rcases keyedOut_val hf with ⟨rfl, x, rfl⟩ | ⟨rfl, rows, rfl⟩
      · rcases hx with ⟨rfl, -⟩ | ⟨-, h⟩
        · intro d Γ a _ T hT
          obtain ⟨T', hs, hP⟩ := Typed.principal hT
          cases hP with
          | unique => exact valTyW_sub (ValTyW.scalar (E := .boolean) trivial) hs
        · cases h
      · exact absurd hrig (keyed_not_rigid rows)
    · exact absurd rfl (hn v)

end Lemma.Ir.QueryDepthW.TS
