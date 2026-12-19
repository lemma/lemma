module
public import Proofs.QueryRank
public import Proofs.QueryLateAbs
public import Proofs.QueryStepFacts
public import Proofs.Defined
public import Proofs.ReadsSupExists
public import Proofs.QueryTwoDefs

/-! The common facts: what F1 says of a place
(`Two`), outcomes with a `present` source, the ways a place may be that give it a `present` source at
once (`classify`), and an element forced on its own (`ElemOut`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace QueryTwo

/-- Two different outcomes of the place give it a `present` source. -/
def Two (w : Late.World) (ρ : Place) : Prop :=
  ∀ a b, Late.MayOut w ρ a → Late.MayOut w ρ b → a ≠ b → Late.MayBePresent w ρ

/-! ## Outcomes with a `present` source -/

theorem hasPresent_violation {o : Outcome} (h : o.HasPresent) :
    ∃ S hS, o = .violation S hS := by
  cases o with
  | val v =>
    obtain ⟨s, hs, -⟩ := h
    simp [Outcome.sources] at hs
  | violation S hS => exact ⟨S, hS, rfl⟩

theorem hasPresent_noValue {o : Outcome} (h : o.HasPresent) : o.NoValue := by
  obtain ⟨S, hS, rfl⟩ := hasPresent_violation h
  exact Outcome.NoValue.violation

theorem hasPresent_not_allFinal {o : Outcome} (h : o.HasPresent) : ¬ o.AllFinal := by
  obtain ⟨s, hs, hr⟩ := h
  intro hA
  have := hA s hs
  unfold Source.IsFinal at this
  rw [hr] at this
  cases this

theorem hasPresent_of_not_allFinal {o : Outcome} (h : ¬ o.AllFinal) : o.HasPresent := by
  unfold Outcome.AllFinal at h
  push Not at h
  obtain ⟨s, hs, hf⟩ := h
  refine ⟨s, hs, ?_⟩
  unfold Source.IsFinal at hf
  cases hr : s.requirement <;> simp_all

theorem raise_not_val (c : Ctx) (Φ : Frame) (r : Requirement) (v : Value) :
    c.raise Φ r ≠ .val v := by
  unfold Ctx.raise
  intro h
  cases h

theorem raise_rigid (c : Ctx) (Φ : Frame) (r : Requirement) :
    ∀ v, c.raise Φ r = .val v → v.Rigid :=
  fun v h => absurd h (raise_not_val c Φ r v)

/-- A place that may be `present` by a rule that gives any violation. -/
theorem present_of {w : Late.World} {π : Place}
    (h : ∀ o, (∀ v, o = .val v → v.Rigid) → Late.MayOut w π o) : Late.MayBePresent w π :=
  ⟨_, h _ (raise_rigid w.ctx π.frame .present),
    Outcome.raise_present_hasPresent w.ctx π.frame⟩

/-! ## Memos of one place -/

/-- The memo that has one outcome, at one place. -/
noncomputable def single (ρ : Place) (o : Outcome) : Memo := fun r => if r = ρ then some o else none

theorem single_eq (ρ : Place) (o : Outcome) : single ρ o ρ = some o := by
  simp [single]

theorem single_some {ρ r : Place} {o o' : Outcome} (h : single ρ o r = some o') : r = ρ ∧ o' = o := by
  unfold single at h
  split_ifs at h with hr
  · exact ⟨hr, (Option.some.inj h).symm⟩

/-- Reads from a memo of one place are outcomes of the world when its outcome is one of the place. -/
theorem single_reads {w : Late.World} {ρ : Place} {o : Outcome} (h : Late.MayOut w ρ o) (rs : List Place) :
    ∀ r ∈ rs, ∀ o', single ρ o r = some o' → Late.MayOut w r o' := by
  intro r _ o' hs
  obtain ⟨rfl, rfl⟩ := single_some hs
  exact h

theorem none_reads {w : Late.World} (rs : List Place) :
    ∀ r ∈ rs, ∀ o', (fun _ => none : Memo) r = some o' → Late.MayOut w r o' := by
  intro r _ o' h
  cases h

/-! ## Ways that give a `present` source at once -/

theorem isElement_of_bound {Φ : Frame} {k : Nat} {t : Thunk} {op : Expr}
    (hk : Φ.bound[k]? = some ((t, 0), op)) : Place.IsElement ⟨Φ, .binder k⟩ := by
  refine ⟨k, rfl, ?_⟩
  unfold Frame.positions
  simp [List.getElem?_map, hk]

/-- An outcome of a place gives it a `present` source at once, or it is what a rule of the place
gives from outcomes that the places it reads may have. -/
theorem classify {w : Late.World} (T : w.Tops) {π : Place} {o : Outcome} (h : Late.MayOut w π o) :
    Late.MayBePresent w π ∨ ∃ M rs, Late.AStep w M π rs o ∧ ∀ r ∈ rs, ∀ o', M r = some o' → Late.MayOut w r o' := by
  cases h with
  | step hA hr => exact Or.inr ⟨_, _, hA, hr⟩
  | free h₁ hp _ => exact Or.inl (present_of fun _ hv => Late.MayOut.free h₁ hp hv)
  | split h₁ h₂ hne _ => exact Or.inl (present_of fun _ hv => Late.MayOut.split h₁ h₂ hne hv)
  | opened hb hD hm hs _ => exact Or.inl (present_of fun _ hv => Late.MayOut.opened hb hD hm hs hv)
  | unknown he _ => exact Or.inl (present_of fun _ hv => Late.MayOut.unknown he hv)
  | element hk _ _ =>
    exact Or.inl (present_of fun _ hv => Late.MayOut.unknown (isElement_of_bound hk) hv)
  | pick hx h₁ hp _ _ => exact Or.inl (present_of fun _ hv => Late.MayOut.pickFree hx h₁ hp hv)
  | pickFree hx h₁ hp _ => exact Or.inl (present_of fun _ hv => Late.MayOut.pickFree hx h₁ hp hv)
  | @lateMember Φ e _ _ _ _ _ _ _ hl =>
    obtain ⟨p, hp, hpp⟩ := T hl.1 _ hl.2
    exact Or.inl ⟨p, Late.MayOut.step (M := single ⟨Φ, e⟩ p)
      (Late.AStep.step (Step.projectNone (single_eq _ _) (hasPresent_noValue hpp))
        (by rintro ⟨k, hk, -⟩; cases hk) (by simp [Expr.bodyOp?])
        fun x hx _ => Late.Short.none (by simp_all [Expr.through?]) (hasPresent_noValue hpp))
      (single_reads hp _), hpp⟩
  | changing hb hc _ => exact Or.inl (present_of fun _ hv => Late.MayOut.changing hb hc hv)
  | @product Φ l b o₁ _ h₁ hp _ =>
    left
    by_cases hc : w.Changes ⟨Φ, l⟩
    · exact present_of fun _ hv => Late.MayOut.changing (rfl : (Expr.product l b).bodyOp? = _) hc hv
    · refine ⟨o₁, Late.MayOut.step (M := single ⟨Φ, l⟩ o₁)
        (Late.AStep.step (Step.productNone (single_eq _ _) (hasPresent_noValue hp)) ?_ ?_)
        (single_reads h₁ _), hp⟩
      · rintro ⟨k, hk, -⟩
        cases hk
      · intro l' b' hb
        simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, -⟩ := hb
        exact hc

/-! ## An element forced on its own -/

/-- What forcing an element may give, with F1 at its place: a ready value is itself; an expression
is an outcome of its place. -/
def ElemOut (w : Late.World) (t : Thunk) (o : Outcome) : Prop :=
  (∃ u, t = .ready u ∧ o = .val u) ∨
    ∃ e Ψ, t = .pending e Ψ ∧ Late.MayOut w ⟨Ψ, e⟩ o ∧ Two w ⟨Ψ, e⟩

theorem elemOut_of_forces {w : Late.World} {M : Memo} {t : Thunk} {rt rs : List Place} {o : Outcome}
    (h : Forces M t rt o) (hsub : ∀ r ∈ rt, r ∈ rs)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → Late.MayOut w r o') (hT : ∀ r ∈ rs, Two w r) :
    ElemOut w t o := by
  cases h with
  | ready => exact Or.inl ⟨_, rfl, rfl⟩
  | pending hm =>
    have hmem := hsub _ (List.mem_singleton_self _)
    exact Or.inr ⟨_, _, rfl, hr _ hmem _ hm, hT _ hmem⟩

/-- Two different outcomes of forcing one element: the element is an expression, whose place may be
`present`; forcing it may give that. -/
theorem elemOut_two {w : Late.World} {t : Thunk} {o₁ o₂ : Outcome} (h₁ : ElemOut w t o₁)
    (h₂ : ElemOut w t o₂) (hne : o₁ ≠ o₂) :
    ∃ e Ψ p, t = .pending e Ψ ∧ Late.MayOut w ⟨Ψ, e⟩ p ∧ p.HasPresent := by
  rcases h₁ with ⟨u, rfl, rfl⟩ | ⟨e, Ψ, rfl, ho₁, hT⟩
  · rcases h₂ with ⟨u', hu, rfl⟩ | ⟨e, Ψ, he, -, -⟩
    · cases hu
      exact absurd rfl hne
    · cases he
  · rcases h₂ with ⟨u', hu, -⟩ | ⟨e', Ψ', he, ho₂, -⟩
    · cases hu
    · cases he
      obtain ⟨p, hp, hpp⟩ := hT _ _ ho₁ ho₂ hne
      exact ⟨e, Ψ, p, rfl, hp, hpp⟩

/-- Forcing an expression whose place may have an outcome, from the memo of that place alone. -/
theorem forces_single {e : Expr} {Ψ : Frame} {p : Outcome} :
    Forces (single ⟨Ψ, e⟩ p) (.pending e Ψ) [⟨Ψ, e⟩] p :=
  Forces.pending (single_eq _ _)

/-- A thunk forced to an outcome of the world gives it in the world. -/
theorem forceOutC_of_forces {w : Late.World} {M : Memo} {t : Thunk} {rt rs : List Place} {o : Outcome}
    (h : Forces M t rt o) (hsub : ∀ r ∈ rt, r ∈ rs)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → Late.MayOut w r o') : Late.ForceOut w t o ∧ rt = t.reads := by
  cases h with
  | ready => exact ⟨Late.ForceOut.ready, rfl⟩
  | pending hm => exact ⟨Late.ForceOut.pending (hr _ (hsub _ (List.mem_singleton_self _)) _ hm), rfl⟩

end QueryTwo

end QueryDepthW

end Lemma.Ir
