module
public import Proofs.QueryTwoBase
public import Proofs.CommonRust

/-! The rules that read a value through a value
they read: `project` (`Step.project`, `projectNone`, `AStep.member`), `first` and `last` (`Step.first`,
`last`, their `Empty` and `None` rules, `AStep.head`, `tail`), and `unique` and `index` (`Step.unique`,
`index`, their `None` rules, `AStep.keys`). Two different outcomes of such a place differ first at
the value read (the instance, the list), or at what is read through it (the member, the element,
an element or a member of a key); F1 there gives that place a `present` source, and the rule then
gives one to the place. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace QueryTwo

variable {w : Late.World}

theorem no_body {Φ : Frame} {x : Expr} (hx : x.bodyOp? = none) :
    ∀ l b, x.bodyOp? = some (l, b) → ¬ w.Changes ⟨Φ, l⟩ := by
  intro l b h
  rw [hx] at h
  cases h

/-- A place whose rule, at a memo of one outcome with a `present` source, gives that outcome. -/
theorem present_by_step {π ρ : Place} {p : Outcome} (hp : Late.MayOut w ρ p) (hpp : p.HasPresent)
    {rs : List Place} (hS : Step w.ctx (single ρ p) π rs p) (he : ¬ π.IsElement)
    (hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩)
    (hl : ∀ x, π.expr.through? = some x → rs = [⟨π.frame, x⟩] := by simp [Expr.through?]) :
    Late.MayBePresent w π :=
  ⟨p, Late.MayOut.step (Late.AStep.step hS he hc fun x hx _ =>
    Late.Short.none (Or.inl (hl x hx)) (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpp)) (single_reads hp _), hpp⟩

/-! ## `project` -/

/-- The ways of a projection: its operand has no value, which is the outcome; or its operand is an
instance and the outcome is one of the member. -/
theorem proj_view {M : Memo} {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
    {rs : List Place} {o : Outcome} (hA : Late.AStep w M ⟨Φ, .project e l ds ty⟩ rs o)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → Late.MayOut w r o') (hT : ∀ r ∈ rs, Two w r) :
    Two w ⟨Φ, e⟩ ∧ ((Late.MayOut w ⟨Φ, e⟩ o ∧ o.NoValue) ∨
      ∃ j D m, Late.MayOut w ⟨Φ, e⟩ (.val (.inst j)) ∧ w.ctx.prog.definitions[j.definition]? = some D ∧
        D.member l = some m ∧ Late.MayOut w ⟨j.frame l, m.expr⟩ o ∧ Two w ⟨j.frame l, m.expr⟩) := by
  cases hA with
  | step hS _ _ =>
    cases hS with
    | project he hD hm hh =>
      exact ⟨hT _ (by simp), Or.inr ⟨_, _, _, hr _ (by simp) _ he, hD, hm, hr _ (by simp) _ hh,
        hT _ (by simp)⟩⟩
    | projectNone he hn => exact ⟨hT _ (by simp), Or.inl ⟨hr _ (by simp) _ he, hn⟩⟩
  | member hj hD hm h =>
    exact ⟨hT _ (by simp), Or.inr ⟨_, _, _, hj, hD, hm, hr _ (by simp) _ h, hT _ (by simp)⟩⟩
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

theorem proj_none {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
    (hp : Late.MayBePresent w ⟨Φ, e⟩) : Late.MayBePresent w ⟨Φ, .project e l ds ty⟩ := by
  obtain ⟨p, hp, hpp⟩ := hp
  exact present_by_step hp hpp (Step.projectNone (single_eq _ _) (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpp))
    (not_element fun _ h => by cases h) (no_body rfl)

theorem proj_two (T : w.Tops) {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {o₁ o₂ : Outcome}
    (h₁ : Two w ⟨Φ, e⟩ ∧ ((Late.MayOut w ⟨Φ, e⟩ o₁ ∧ o₁.NoValue) ∨
      ∃ j D m, Late.MayOut w ⟨Φ, e⟩ (.val (.inst j)) ∧ w.ctx.prog.definitions[j.definition]? = some D ∧
        D.member l = some m ∧ Late.MayOut w ⟨j.frame l, m.expr⟩ o₁ ∧ Two w ⟨j.frame l, m.expr⟩))
    (h₂ : Two w ⟨Φ, e⟩ ∧ ((Late.MayOut w ⟨Φ, e⟩ o₂ ∧ o₂.NoValue) ∨
      ∃ j D m, Late.MayOut w ⟨Φ, e⟩ (.val (.inst j)) ∧ w.ctx.prog.definitions[j.definition]? = some D ∧
        D.member l = some m ∧ Late.MayOut w ⟨j.frame l, m.expr⟩ o₂ ∧ Two w ⟨j.frame l, m.expr⟩))
    (hne : o₁ ≠ o₂) : Late.MayBePresent w ⟨Φ, .project e l ds ty⟩ := by
  by_cases hcut : w.CutAt Φ e
  · exact proj_none (T hcut.1 _ hcut.2)
  obtain ⟨hT, h₁⟩ := h₁
  obtain ⟨-, h₂⟩ := h₂
  rcases h₁ with ⟨ha₁, hn₁⟩ | ⟨j₁, D₁, m₁, hj₁, hD₁, hm₁, ho₁, hT₁⟩ <;>
    rcases h₂ with ⟨ha₂, hn₂⟩ | ⟨j₂, D₂, m₂, hj₂, hD₂, hm₂, ho₂, -⟩
  · exact proj_none (hT _ _ ha₁ ha₂ hne)
  · exact proj_none (hT _ _ ha₁ hj₂ (hn₁ _))
  · exact proj_none (hT _ _ hj₁ ha₂ (fun h => hn₂ _ h.symm))
  · by_cases hj : j₁ = j₂
    · subst hj
      rw [hD₁] at hD₂
      cases hD₂
      rw [hm₁] at hm₂
      cases hm₂
      obtain ⟨p, hp, hpp⟩ := hT₁ _ _ ho₁ ho₂ hne
      exact ⟨p, Late.MayOut.step (Late.AStep.member hj₁ hD₁ hm₁ (single_eq _ _) fun h => absurd h hcut) (single_reads hp _), hpp⟩
    · exact proj_none (hT _ _ hj₁ hj₂ (fun h => hj (by cases h; rfl)))

/-! ## `first` and `last` -/

theorem first_view {M : Memo} {Φ : Frame} {l : Expr} {rs : List Place} {o : Outcome}
    (hA : Late.AStep w M ⟨Φ, .first l⟩ rs o)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → Late.MayOut w r o') (hT : ∀ r ∈ rs, Two w r) :
    Two w ⟨Φ, l⟩ ∧ ((Late.MayOut w ⟨Φ, l⟩ o ∧ o.NoValue) ∨
      ∃ v, Late.MayOut w ⟨Φ, l⟩ (.val v) ∧ ((v.asList? = some [] ∧ o = w.ctx.raise Φ .listNotEmpty) ∨
        ∃ t ts, v.asList? = some (t :: ts) ∧ ElemOut w t o)) := by
  cases hA with
  | step hS _ _ =>
    cases hS with
    | first hl hv hF =>
      exact ⟨hT _ (by simp), Or.inr ⟨_, hr _ (by simp) _ hl, Or.inr ⟨_, _, hv,
        elemOut_of_forces hF (fun r hm => List.mem_cons_of_mem _ hm) hr hT⟩⟩⟩
    | firstEmpty hl hv => exact ⟨hT _ (by simp), Or.inr ⟨_, hr _ (by simp) _ hl, Or.inl ⟨hv, rfl⟩⟩⟩
    | firstNone hl hn => exact ⟨hT _ (by simp), Or.inl ⟨hr _ (by simp) _ hl, hn⟩⟩
  | head hl hv hF =>
    exact ⟨hT _ (by simp), Or.inr ⟨_, hl, Or.inr ⟨_, _, hv,
      elemOut_of_forces hF (fun r hm => List.mem_cons_of_mem _ hm) hr hT⟩⟩⟩
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

theorem first_none {Φ : Frame} {l : Expr} (hp : Late.MayBePresent w ⟨Φ, l⟩) :
    Late.MayBePresent w ⟨Φ, .first l⟩ := by
  obtain ⟨p, hp, hpp⟩ := hp
  exact present_by_step hp hpp (Step.firstNone (single_eq _ _) (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpp))
    (not_element fun _ h => by cases h) (no_body rfl)

theorem first_two (T : w.Tops) {Φ : Frame} {l : Expr} {o₁ o₂ : Outcome}
    (h₁ : Two w ⟨Φ, l⟩ ∧ ((Late.MayOut w ⟨Φ, l⟩ o₁ ∧ o₁.NoValue) ∨
      ∃ v, Late.MayOut w ⟨Φ, l⟩ (.val v) ∧ ((v.asList? = some [] ∧ o₁ = w.ctx.raise Φ .listNotEmpty) ∨
        ∃ t ts, v.asList? = some (t :: ts) ∧ ElemOut w t o₁)))
    (h₂ : Two w ⟨Φ, l⟩ ∧ ((Late.MayOut w ⟨Φ, l⟩ o₂ ∧ o₂.NoValue) ∨
      ∃ v, Late.MayOut w ⟨Φ, l⟩ (.val v) ∧ ((v.asList? = some [] ∧ o₂ = w.ctx.raise Φ .listNotEmpty) ∨
        ∃ t ts, v.asList? = some (t :: ts) ∧ ElemOut w t o₂)))
    (hne : o₁ ≠ o₂) : Late.MayBePresent w ⟨Φ, .first l⟩ := by
  by_cases hcut : w.CutAt Φ l
  · exact first_none (T hcut.1 _ hcut.2)
  obtain ⟨hT, h₁⟩ := h₁
  obtain ⟨-, h₂⟩ := h₂
  rcases h₁ with ⟨ha₁, hn₁⟩ | ⟨v₁, hl₁, hc₁⟩ <;> rcases h₂ with ⟨ha₂, hn₂⟩ | ⟨v₂, hl₂, hc₂⟩
  · exact first_none (hT _ _ ha₁ ha₂ hne)
  · exact first_none (hT _ _ ha₁ hl₂ (hn₁ _))
  · exact first_none (hT _ _ hl₁ ha₂ (fun h => hn₂ _ h.symm))
  · by_cases hv : v₁ = v₂
    · subst hv
      rcases hc₁ with ⟨he₁, rfl⟩ | ⟨t₁, ts₁, he₁, ht₁⟩ <;>
        rcases hc₂ with ⟨he₂, rfl⟩ | ⟨t₂, ts₂, he₂, ht₂⟩
      · exact absurd rfl hne
      · rw [he₁] at he₂
        cases he₂
      · rw [he₁] at he₂
        cases he₂
      · rw [he₁] at he₂
        cases he₂
        obtain ⟨e, Ψ, p, rfl, hp, hpp⟩ := elemOut_two ht₁ ht₂ hne
        exact ⟨p, Late.MayOut.step (Late.AStep.head hl₁ he₁ forces_single hcut) (single_reads hp _), hpp⟩
    · exact first_none (hT _ _ hl₁ hl₂ (fun h => hv (by cases h; rfl)))

theorem last_view {M : Memo} {Φ : Frame} {l : Expr} {rs : List Place} {o : Outcome}
    (hA : Late.AStep w M ⟨Φ, .last l⟩ rs o)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → Late.MayOut w r o') (hT : ∀ r ∈ rs, Two w r) :
    Two w ⟨Φ, l⟩ ∧ ((Late.MayOut w ⟨Φ, l⟩ o ∧ o.NoValue) ∨
      ∃ v, Late.MayOut w ⟨Φ, l⟩ (.val v) ∧ ((v.asList? = some [] ∧ o = w.ctx.raise Φ .listNotEmpty) ∨
        ∃ ts t, v.asList? = some ts ∧ ts.getLast? = some t ∧ ElemOut w t o)) := by
  cases hA with
  | step hS _ _ =>
    cases hS with
    | last hl hv ht hF =>
      exact ⟨hT _ (by simp), Or.inr ⟨_, hr _ (by simp) _ hl, Or.inr ⟨_, _, hv, ht,
        elemOut_of_forces hF (fun r hm => List.mem_cons_of_mem _ hm) hr hT⟩⟩⟩
    | lastEmpty hl hv => exact ⟨hT _ (by simp), Or.inr ⟨_, hr _ (by simp) _ hl, Or.inl ⟨hv, rfl⟩⟩⟩
    | lastNone hl hn => exact ⟨hT _ (by simp), Or.inl ⟨hr _ (by simp) _ hl, hn⟩⟩
  | tail hl hv ht hF =>
    exact ⟨hT _ (by simp), Or.inr ⟨_, hl, Or.inr ⟨_, _, hv, ht,
      elemOut_of_forces hF (fun r hm => List.mem_cons_of_mem _ hm) hr hT⟩⟩⟩
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

theorem last_none {Φ : Frame} {l : Expr} (hp : Late.MayBePresent w ⟨Φ, l⟩) :
    Late.MayBePresent w ⟨Φ, .last l⟩ := by
  obtain ⟨p, hp, hpp⟩ := hp
  exact present_by_step hp hpp (Step.lastNone (single_eq _ _) (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpp))
    (not_element fun _ h => by cases h) (no_body rfl)

theorem last_two (T : w.Tops) {Φ : Frame} {l : Expr} {o₁ o₂ : Outcome}
    (h₁ : Two w ⟨Φ, l⟩ ∧ ((Late.MayOut w ⟨Φ, l⟩ o₁ ∧ o₁.NoValue) ∨
      ∃ v, Late.MayOut w ⟨Φ, l⟩ (.val v) ∧ ((v.asList? = some [] ∧ o₁ = w.ctx.raise Φ .listNotEmpty) ∨
        ∃ ts t, v.asList? = some ts ∧ ts.getLast? = some t ∧ ElemOut w t o₁)))
    (h₂ : Two w ⟨Φ, l⟩ ∧ ((Late.MayOut w ⟨Φ, l⟩ o₂ ∧ o₂.NoValue) ∨
      ∃ v, Late.MayOut w ⟨Φ, l⟩ (.val v) ∧ ((v.asList? = some [] ∧ o₂ = w.ctx.raise Φ .listNotEmpty) ∨
        ∃ ts t, v.asList? = some ts ∧ ts.getLast? = some t ∧ ElemOut w t o₂)))
    (hne : o₁ ≠ o₂) : Late.MayBePresent w ⟨Φ, .last l⟩ := by
  by_cases hcut : w.CutAt Φ l
  · exact last_none (T hcut.1 _ hcut.2)
  obtain ⟨hT, h₁⟩ := h₁
  obtain ⟨-, h₂⟩ := h₂
  rcases h₁ with ⟨ha₁, hn₁⟩ | ⟨v₁, hl₁, hc₁⟩ <;> rcases h₂ with ⟨ha₂, hn₂⟩ | ⟨v₂, hl₂, hc₂⟩
  · exact last_none (hT _ _ ha₁ ha₂ hne)
  · exact last_none (hT _ _ ha₁ hl₂ (hn₁ _))
  · exact last_none (hT _ _ hl₁ ha₂ (fun h => hn₂ _ h.symm))
  · by_cases hv : v₁ = v₂
    · subst hv
      rcases hc₁ with ⟨he₁, rfl⟩ | ⟨ts₁, t₁, he₁, hl₁', ht₁⟩ <;>
        rcases hc₂ with ⟨he₂, rfl⟩ | ⟨ts₂, t₂, he₂, hl₂', ht₂⟩
      · exact absurd rfl hne
      · rw [he₁] at he₂
        cases he₂
        simp at hl₂'
      · rw [he₁] at he₂
        cases he₂
        simp at hl₁'
      · rw [he₁] at he₂
        cases he₂
        rw [hl₁'] at hl₂'
        cases hl₂'
        obtain ⟨e, Ψ, p, rfl, hp, hpp⟩ := elemOut_two ht₁ ht₂ hne
        exact ⟨p, Late.MayOut.step (Late.AStep.tail hl₁ he₁ hl₁' forces_single hcut) (single_reads hp _), hpp⟩
    · exact last_none (hT _ _ hl₁ hl₂ (fun h => hv (by cases h; rfl)))

/-! ## `unique` and `index` -/

theorem gets_index {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    ∀ (n : Nat) p x, ps[n]? = some p → os[n]? = some x → M p = some x := by
  induction h with
  | nil => intro n p x hp; simp at hp
  | cons hm _ ih =>
    intro n p x hp hx
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hx
      subst hp hx
      exact hm
    | succ n =>
      simp only [List.getElem?_cons_succ] at hp hx
      exact ih n p x hp hx

/-- The outcomes that `Keys` reads from outcomes of the world are outcomes that `KeysW` reads. -/
theorem keysWC_of_keys {M : Memo} {rs : List Place}
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → Late.MayOut w r o') :
    ∀ {ts : List Thunk} {rs' : List Place} {os : List Outcome}, Keys w.ctx M ts rs' os →
      (∀ r ∈ rs', r ∈ rs) → Late.KeysW w ts rs' os
  | _, _, _, .nil, _ => Late.KeysW.nil
  | _, _, _, .cons hF hp hk hr', hsub => by
    obtain ⟨hF', rfl⟩ := forceOutC_of_forces hF (fun r hm => hsub r (by simp [hm])) hr
    exact Late.KeysW.cons hF' hp (Gets.length_eq hk)
      (fun n p x hpn hx => hr p (hsub p (by simp [List.mem_of_getElem? hpn]))
        x (gets_index hk n p x hpn hx))
      (keysWC_of_keys hr hr' (fun r hm => hsub r (by simp [hm])))
  | _, _, _, .none hF hn hr', hsub => by
    obtain ⟨hF', rfl⟩ := forceOutC_of_forces hF (fun r hm => hsub r (by simp [hm])) hr
    exact Late.KeysW.none hF' hn (keysWC_of_keys hr hr' (fun r hm => hsub r (by simp [hm])))

/-- Two different outcomes of forcing one thunk: its place may have a `present` source, and forcing
it may give that. -/
theorem forceOut_two {t : Thunk} {a b : Outcome} (ha : Late.ForceOut w t a) (hb : Late.ForceOut w t b)
    (hne : a ≠ b) (hT : ∀ r ∈ t.reads, Two w r) : ∃ p, Late.ForceOut w t p ∧ p.HasPresent := by
  cases ha with
  | ready =>
    cases hb with
    | ready => exact absurd rfl hne
  | pending ha =>
    cases hb with
    | pending hb =>
      obtain ⟨p, hp, hpp⟩ := hT _ (by simp [Thunk.reads]) _ _ ha hb hne
      exact ⟨p, Late.ForceOut.pending hp, hpp⟩

/-- Two lists of one length that differ differ at an index. -/
theorem list_diff {α : Type} {a b : List α} (hl : a.length = b.length) (hne : a ≠ b) :
    ∃ (n : Nat) (x y : α), a[n]? = some x ∧ b[n]? = some y ∧ x ≠ y := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact absurd rfl hne
    | cons => simp at hl
  | cons x a ih =>
    cases b with
    | nil => simp at hl
    | cons y b =>
      by_cases hxy : x = y
      · subst hxy
        have hne' : a ≠ b := fun h => hne (by rw [h])
        obtain ⟨n, u, v, hu, hv, huv⟩ := ih (by simpa using hl) hne'
        exact ⟨n + 1, u, v, by simpa using hu, by simpa using hv, huv⟩
      · exact ⟨0, x, y, rfl, rfl, hxy⟩

/-- Two different outcome lists of `KeysW` over one list: an element or a member of a key whose
outcomes differ may have a `present` source, and `KeysW` may read that. -/
theorem keysW_two :
    ∀ {ts : List Thunk} {rs₁ rs₂ : List Place} {os₁ os₂ : List Outcome},
      Late.KeysW w ts rs₁ os₁ → Late.KeysW w ts rs₂ os₂ → (∀ r ∈ rs₁, Two w r) → os₁ ≠ os₂ →
      ∃ rs₃ os₃, Late.KeysW w ts rs₃ os₃ ∧ ∃ x ∈ os₃, x.HasPresent
  | _, _, _, _, _, .nil, .nil, _, hne => absurd rfl hne
  | _, _, _, _, _, .cons hf₁ hp₁ hl₁ hk₁ hr₁, .cons hf₂ hp₂ hl₂ hk₂ hr₂, hT, hne => by
    rename_i t rest j₁ ps₁ rr₁ oks₁ os₁ j₂ ps₂ rr₂ oks₂ os₂
    by_cases hj : j₁ = j₂
    · subst hj
      rw [hp₁] at hp₂
      cases hp₂
      by_cases hoks : oks₁ = oks₂
      · subst hoks
        have hne' : os₁ ≠ os₂ := fun h => hne (by rw [h])
        obtain ⟨rs₃, os₃, hK, x, hx, hxp⟩ :=
          keysW_two hr₁ hr₂ (fun r hm => hT r (by simp [hm])) hne'
        exact ⟨_, _, Late.KeysW.cons hf₁ hp₁ hl₁ hk₁ hK, x, by simp [hx], hxp⟩
      · obtain ⟨n, a, b, ha, hb, hab⟩ := list_diff (hl₁.trans hl₂.symm) hoks
        obtain ⟨p, hpn⟩ : ∃ p, ps₁[n]? = some p := by
          have hlt : n < ps₁.length := by
            rw [← hl₁]
            exact (List.getElem?_eq_some_iff.mp ha).1
          exact ⟨ps₁[n], List.getElem?_eq_getElem hlt⟩
        have hpT : Two w p := hT p (by simp [List.mem_of_getElem? hpn])
        obtain ⟨q, hq, hqp⟩ := hpT _ _ (hk₁ n p a hpn ha) (hk₂ n p b hpn hb) hab
        refine ⟨_, _, Late.KeysW.cons (oks := oks₁.set n q) hf₁ hp₁ (by rw [List.length_set]; exact hl₁) ?_ hr₁, q, ?_, hqp⟩
        · intro n' p' x hp' hx
          by_cases hn : n' = n
          · subst hn
            rw [hpn] at hp'
            cases hp'
            rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp ha).1] at hx
            cases hx
            exact hq
          · rw [List.getElem?_set_ne (Ne.symm hn)] at hx
            exact hk₁ n' p' x hp' hx
        · have hlt : n < oks₁.length := (List.getElem?_eq_some_iff.mp ha).1
          simp only [List.mem_cons, List.mem_append]
          exact Or.inr (Or.inl (List.mem_iff_getElem?.mpr ⟨n, List.getElem?_set_self hlt⟩))
    · obtain ⟨p, hp, hpp⟩ := forceOut_two hf₁ hf₂ (fun h => hj (by cases h; rfl))
        (fun r hm => hT r (by simp [hm]))
      exact ⟨_, _, Late.KeysW.none hp (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpp) hr₁, p, by simp, hpp⟩
  | _, _, _, _, _, .cons hf₁ hp₁ hl₁ hk₁ hr₁, .none hf₂ hn₂ hr₂, hT, hne => by
    obtain ⟨p, hp, hpp⟩ := forceOut_two hf₁ hf₂ (fun h => hn₂ _ h.symm)
      (fun r hm => hT r (by simp [hm]))
    exact ⟨_, _, Late.KeysW.none hp (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpp) hr₁, p, by simp, hpp⟩
  | _, _, _, _, _, .none hf₁ hn₁ hr₁, .cons hf₂ hp₂ hl₂ hk₂ hr₂, hT, hne => by
    obtain ⟨p, hp, hpp⟩ := forceOut_two hf₁ hf₂ (hn₁ _)
      (fun r hm => hT r (by simp [hm]))
    exact ⟨_, _, Late.KeysW.none hp (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpp) hr₁, p, by simp, hpp⟩
  | _, _, _, _, _, .none hf₁ hn₁ hr₁, .none hf₂ hn₂ hr₂, hT, hne => by
    rename_i t rest o₁ rr₁ os₁ o₂ rr₂ os₂
    by_cases ho : o₁ = o₂
    · subst ho
      have hne' : os₁ ≠ os₂ := fun h => hne (by rw [h])
      obtain ⟨rs₃, os₃, hK, x, hx, hxp⟩ :=
        keysW_two hr₁ hr₂ (fun r hm => hT r (by simp [hm])) hne'
      exact ⟨_, _, Late.KeysW.none hf₁ hn₁ hK, x, by simp [hx], hxp⟩
    · obtain ⟨p, hp, hpp⟩ := forceOut_two hf₁ hf₂ ho (fun r hm => hT r (by simp [hm]))
      exact ⟨_, _, Late.KeysW.none hp (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpp) hr₁, p, by simp, hpp⟩

/-- The ways of `unique` and `index`: the list has no value, which is the outcome; or the outcome is
what `KeysW` reads of a list it may be. -/
theorem keys_view {M : Memo} {Φ : Frame} {x l : Expr} {b : Bool} {rs : List Place} {o : Outcome}
    (hA : Late.AStep w M ⟨Φ, x⟩ rs o) (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → Late.MayOut w r o') (hT : ∀ r ∈ rs, Two w r) :
    Two w ⟨Φ, l⟩ ∧ ((Late.MayOut w ⟨Φ, l⟩ o ∧ o.NoValue) ∨
      ∃ v ts rs' os, Late.MayOut w ⟨Φ, l⟩ (.val v) ∧ v.asList? = some ts ∧ Late.KeysW w ts rs' os ∧
        (∀ r ∈ rs', Two w r) ∧ strict os (keyedOut w.ctx Φ b) = some o) := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases hA with
    | step hS _ _ =>
      cases hS with
      | unique hl hv hK ho =>
        exact ⟨hT _ (by simp), Or.inr ⟨_, _, _, _, hr _ (by simp) _ hl, hv,
          keysWC_of_keys hr hK (fun r hm => List.mem_cons_of_mem _ hm),
          fun r hm => hT r (List.mem_cons_of_mem _ hm), ho⟩⟩
      | uniqueNone hl hn => exact ⟨hT _ (by simp), Or.inl ⟨hr _ (by simp) _ hl, hn⟩⟩
    | keys hx hl hv hK ho =>
      rcases hx with ⟨h, rfl⟩ | ⟨h, -⟩ <;> cases h
      exact ⟨hT _ (by simp), Or.inr ⟨_, _, _, _, hl, hv, hK,
        fun r hm => hT r (List.mem_cons_of_mem _ hm), ho⟩⟩
  · cases hA with
    | step hS _ _ =>
      cases hS with
      | index hl hv hK ho =>
        exact ⟨hT _ (by simp), Or.inr ⟨_, _, _, _, hr _ (by simp) _ hl, hv,
          keysWC_of_keys hr hK (fun r hm => List.mem_cons_of_mem _ hm),
          fun r hm => hT r (List.mem_cons_of_mem _ hm), ho⟩⟩
      | indexNone hl hn => exact ⟨hT _ (by simp), Or.inl ⟨hr _ (by simp) _ hl, hn⟩⟩
    | keys hx hl hv hK ho =>
      rcases hx with ⟨h, -⟩ | ⟨h, rfl⟩ <;> cases h
      exact ⟨hT _ (by simp), Or.inr ⟨_, _, _, _, hl, hv, hK,
        fun r hm => hT r (List.mem_cons_of_mem _ hm), ho⟩⟩

theorem keys_none {Φ : Frame} {x l : Expr} {b : Bool}
    (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hp : Late.MayBePresent w ⟨Φ, l⟩) : Late.MayBePresent w ⟨Φ, x⟩ := by
  obtain ⟨p, hp, hpp⟩ := hp
  rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact present_by_step hp hpp (Step.uniqueNone (single_eq _ _) (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpp))
      (not_element fun _ h => by cases h) (no_body rfl)
  · exact present_by_step hp hpp (Step.indexNone (single_eq _ _) (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpp))
      (not_element fun _ h => by cases h) (no_body rfl)

theorem keys_two (T : w.Tops) {Φ : Frame} {x l : Expr} {b : Bool} {o₁ o₂ : Outcome}
    (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (h₁ : Two w ⟨Φ, l⟩ ∧ ((Late.MayOut w ⟨Φ, l⟩ o₁ ∧ o₁.NoValue) ∨
      ∃ v ts rs' os, Late.MayOut w ⟨Φ, l⟩ (.val v) ∧ v.asList? = some ts ∧ Late.KeysW w ts rs' os ∧
        (∀ r ∈ rs', Two w r) ∧ strict os (keyedOut w.ctx Φ b) = some o₁))
    (h₂ : Two w ⟨Φ, l⟩ ∧ ((Late.MayOut w ⟨Φ, l⟩ o₂ ∧ o₂.NoValue) ∨
      ∃ v ts rs' os, Late.MayOut w ⟨Φ, l⟩ (.val v) ∧ v.asList? = some ts ∧ Late.KeysW w ts rs' os ∧
        (∀ r ∈ rs', Two w r) ∧ strict os (keyedOut w.ctx Φ b) = some o₂))
    (hne : o₁ ≠ o₂) : Late.MayBePresent w ⟨Φ, x⟩ := by
  by_cases hcut : w.CutAt Φ l
  · exact keys_none hx (T hcut.1 _ hcut.2)
  obtain ⟨hT, h₁⟩ := h₁
  obtain ⟨-, h₂⟩ := h₂
  rcases h₁ with ⟨ha₁, hn₁⟩ | ⟨v₁, ts₁, rs₁, os₁, hl₁, hv₁, hK₁, hT₁, ho₁⟩ <;>
    rcases h₂ with ⟨ha₂, hn₂⟩ | ⟨v₂, ts₂, rs₂, os₂, hl₂, hv₂, hK₂, -, ho₂⟩
  · exact keys_none hx (hT _ _ ha₁ ha₂ hne)
  · exact keys_none hx (hT _ _ ha₁ hl₂ (hn₁ _))
  · exact keys_none hx (hT _ _ hl₁ ha₂ (fun h => hn₂ _ h.symm))
  · by_cases hv : v₁ = v₂
    · subst hv
      rw [hv₁] at hv₂
      cases hv₂
      have hos : os₁ ≠ os₂ := by
        intro h
        subst h
        rw [ho₁] at ho₂
        exact hne (Option.some.inj ho₂)
      obtain ⟨rs₃, os₃, hK₃, y, hy, hyp⟩ := keysW_two hK₁ hK₂ hT₁ hos
      have hnv : ¬ os₃.all Outcome.IsVal = true := by
        intro hall
        obtain ⟨u, hu⟩ := Outcome.eq_val_of_isVal (List.all_eq_true.mp hall y hy)
        exact Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hyp u hu
      obtain ⟨o₃, ho₃⟩ := combined_isSome hnv
      have hs : strict os₃ (keyedOut w.ctx Φ b) = some o₃ := by
        simp only [strict, hnv]
        exact ho₃
      exact ⟨o₃, Late.MayOut.step (M := fun _ => none) (Late.AStep.keys hx hl₁ hv₁ hK₃ hs hcut) (none_reads _),
        strict_hasPresent hs hy hyp⟩
    · exact keys_none hx (hT _ _ hl₁ hl₂ (fun h => hv (by cases h; rfl)))

end QueryTwo

end QueryDepthW

end Lemma.Ir
