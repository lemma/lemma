module
public import Proofs.QueryTwoFam
public import Proofs.CommonRust

/-! `find` (`Step.find`, `findNone`,
`AStep.found`). Both ways read the conditions in order from the first element, each on its own in
the world (`FindsW`); two different outcomes differ first at the list, at a condition, or at the
element found, whose place F1 then gives a `present` source, and `find` gives one too: through
`findNone`, through `Step.find` with the condition `present` (`Finds.other`), or through `found` with
the element `present`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace QueryTwo

variable {w : Late.World}

/-- The conditions of `find` read in order from the position `k`, each an outcome of the world with
F1 at its place: the first true one gives what its element may be; one with no value is the
outcome; none true gives `match`. -/
inductive FindsW (w : Late.World) (op : Expr) (Φ : Frame) (cond : Expr) :
    Nat → List Thunk → Outcome → Prop where
  | nil {k : Nat} : FindsW w op Φ cond k [] (w.ctx.raise Φ (.match_ []))
  | isTrue {k : Nat} {t : Thunk} {rest : List Thunk} {o : Outcome}
      (hc : Late.MayOut w ⟨Φ.extend op t k, cond⟩ (.val (.bool true)))
      (hT : Two w ⟨Φ.extend op t k, cond⟩) (he : ElemOut w t o) :
      FindsW w op Φ cond k (t :: rest) o
  | isFalse {k : Nat} {t : Thunk} {rest : List Thunk} {o : Outcome}
      (hc : Late.MayOut w ⟨Φ.extend op t k, cond⟩ (.val (.bool false)))
      (hT : Two w ⟨Φ.extend op t k, cond⟩) (hr : FindsW w op Φ cond (k + 1) rest o) :
      FindsW w op Φ cond k (t :: rest) o
  | other {k : Nat} {t : Thunk} {rest : List Thunk} {o : Outcome}
      (hc : Late.MayOut w ⟨Φ.extend op t k, cond⟩ o) (hT : Two w ⟨Φ.extend op t k, cond⟩)
      (hn : o.NoValue) : FindsW w op Φ cond k (t :: rest) o

/-! ## Frames of elements -/

theorem extend_pos {Φ : Frame} {op : Expr} {t t' : Thunk} {k k' : Nat}
    (h : Φ.extend op t k = Φ.extend op t' k') : k = k' := by
  have := congrArg Frame.bound h
  simp [Frame.extend, Frame.bound] at this
  tauto

theorem elem_mem {op : Expr} {Φ : Frame} {ts : List Thunk} {cond : Expr} {k k' : Nat} {t' : Thunk}
    (hk : k' ≤ k) (ht : ts[k']? = some t') :
    (⟨Φ.extend op t' (k' + 1), cond⟩ : Place) ∈ elementPlaces op Φ (ts.take (k + 1)) cond := by
  have h : (elementPlaces op Φ (ts.take (k + 1)) cond)[k']? =
      some (⟨Φ.extend op t' (k' + 1), cond⟩ : Place) := by
    unfold elementPlaces
    rw [List.getElem?_mapIdx, List.getElem?_take_of_lt (by omega), ht]
    rfl
  exact List.mem_of_getElem? h

/-! ## The two ways as `FindsW` -/

theorem findsW_of_finds {M : Memo} {rs : List Place}
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → Late.MayOut w r o') (hT : ∀ r ∈ rs, Two w r)
    {op : Expr} {Φ : Frame} {cond : Expr} {k : Nat} {ts : List Thunk} {rs' : List Place}
    {o : Outcome} (h : Finds w.ctx M op Φ cond k ts rs' o) (hsub : ∀ r ∈ rs', r ∈ rs) :
    FindsW w op Φ cond k ts o := by
  induction h with
  | nil => exact FindsW.nil
  | isTrue hc hF =>
    exact FindsW.isTrue (hr _ (hsub _ (by simp)) _ hc) (hT _ (hsub _ (by simp)))
      (elemOut_of_forces hF (fun r hm => hsub r (by simp [hm])) hr hT)
  | isFalse hc _ ih =>
    exact FindsW.isFalse (hr _ (hsub _ (by simp)) _ hc) (hT _ (hsub _ (by simp)))
      (ih (fun r hm => hsub r (by simp [hm])))
  | other hc hn =>
    exact FindsW.other (hr _ (hsub _ (by simp)) _ hc) (hT _ (hsub _ (by simp))) hn

theorem findsW_of_found {op : Expr} {Φ : Frame} {cond : Expr} {o : Outcome} :
    ∀ (ts : List Thunk) (n k : Nat) (t : Thunk), ts[k]? = some t →
      (∀ k' t', k' < k → ts[k']? = some t' →
        Late.MayOut w ⟨Φ.extend op t' (k' + n), cond⟩ (.val (.bool false)) ∧
          Two w ⟨Φ.extend op t' (k' + n), cond⟩) →
      Late.MayOut w ⟨Φ.extend op t (k + n), cond⟩ (.val (.bool true)) →
      Two w ⟨Φ.extend op t (k + n), cond⟩ → ElemOut w t o → FindsW w op Φ cond n ts o
  | [], _, _, _, ht, _, _, _, _ => by simp at ht
  | t₀ :: rest, n, 0, t, ht, _, hc, hT, he => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ht
    subst ht
    rw [Nat.zero_add] at hc hT
    exact FindsW.isTrue hc hT he
  | t₀ :: rest, n, k + 1, t, ht, hf, hc, hT, he => by
    simp only [List.getElem?_cons_succ] at ht
    obtain ⟨hc₀, hT₀⟩ := hf 0 t₀ (by omega) rfl
    rw [Nat.zero_add] at hc₀ hT₀
    refine FindsW.isFalse hc₀ hT₀ (findsW_of_found rest (n + 1) k t ht ?_ ?_ ?_ he)
    · intro k' t' hk' ht'
      have := hf (k' + 1) t' (by omega) (by simpa using ht')
      rw [show k' + 1 + n = k' + (n + 1) by omega] at this
      exact this
    · rw [show k + (n + 1) = k + 1 + n by omega]
      exact hc
    · rw [show k + (n + 1) = k + 1 + n by omega]
      exact hT

theorem find_view {M : Memo} {Φ : Frame} {l cond : Expr} {rs : List Place} {o : Outcome}
    (hA : Late.AStep w M ⟨Φ, .find l cond⟩ rs o)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → Late.MayOut w r o') (hT : ∀ r ∈ rs, Two w r) :
    Two w ⟨Φ, l⟩ ∧ ((Late.MayOut w ⟨Φ, l⟩ o ∧ o.NoValue) ∨
      ∃ v ts, Late.MayOut w ⟨Φ, l⟩ (.val v) ∧ v.asList? = some ts ∧
        FindsW w (.find l cond) Φ cond 1 ts o) := by
  cases hA with
  | step hS _ _ =>
    cases hS with
    | find hl hv hF =>
      exact ⟨hT _ (by simp), Or.inr ⟨_, _, hr _ (by simp) _ hl, hv,
        findsW_of_finds hr hT hF (fun r hm => List.mem_cons_of_mem _ hm)⟩⟩
    | findNone hl hn => exact ⟨hT _ (by simp), Or.inl ⟨hr _ (by simp) _ hl, hn⟩⟩
  | found hl hv ht hf hc hF _ =>
    refine ⟨hT _ (by simp), Or.inr ⟨_, _, hl, hv, findsW_of_found _ 1 _ _ ht ?_ hc ?_ ?_⟩⟩
    · intro k' t' hk' ht'
      exact ⟨hf k' t' hk' ht', hT _ (by
        simp only [List.cons_append, List.mem_cons, List.mem_append]
        exact Or.inr (Or.inl (elem_mem (by omega) ht')))⟩
    · exact hT _ (by
        simp only [List.cons_append, List.mem_cons, List.mem_append]
        exact Or.inr (Or.inl (elem_mem (le_refl _) ht)))
    · exact elemOut_of_forces hF (fun r hm => by simp [hm]) hr hT
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

/-! ## Two outcomes of `FindsW` -/

theorem elemOut_present {t : Thunk} {o₁ o₂ : Outcome} (h₁ : ElemOut w t o₁) (h₂ : ElemOut w t o₂)
    (hne : o₁ ≠ o₂) : ∃ p, ElemOut w t p ∧ p.HasPresent := by
  obtain ⟨e, Ψ, p, rfl, hp, hpp⟩ := elemOut_two h₁ h₂ hne
  rcases h₁ with ⟨u, hu, -⟩ | ⟨e', Ψ', he, -, hT⟩
  · cases hu
  · cases he
    exact ⟨p, Or.inr ⟨e, Ψ, rfl, hp, hT⟩, hpp⟩

theorem bool_ne_noValue {b : Bool} {x : Outcome} (hn : x.NoValue) : Outcome.val (.bool b) ≠ x :=
  fun h => hn _ h.symm

theorem findsW_two {op : Expr} {Φ : Frame} {cond : Expr} {n : Nat} {ts : List Thunk}
    {o₁ o₂ : Outcome} (h₁ : FindsW w op Φ cond n ts o₁) (h₂ : FindsW w op Φ cond n ts o₂)
    (hne : o₁ ≠ o₂) : ∃ o₃, FindsW w op Φ cond n ts o₃ ∧ o₃.HasPresent := by
  induction h₁ generalizing o₂ with
  | nil =>
    cases h₂ with
    | nil => exact absurd rfl hne
  | isTrue hc hT he =>
    cases h₂ with
    | isTrue _ _ he₂ =>
      obtain ⟨p, hp, hpp⟩ := elemOut_present he he₂ hne
      exact ⟨p, FindsW.isTrue hc hT hp, hpp⟩
    | isFalse hc₂ _ _ =>
      obtain ⟨p, hp, hpp⟩ := hT _ _ hc hc₂ (by simp)
      exact ⟨p, FindsW.other hp hT (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpp), hpp⟩
    | other hc₂ _ hn₂ =>
      obtain ⟨p, hp, hpp⟩ := hT _ _ hc hc₂ (bool_ne_noValue hn₂)
      exact ⟨p, FindsW.other hp hT (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpp), hpp⟩
  | isFalse hc hT hr ih =>
    cases h₂ with
    | isTrue hc₂ _ _ =>
      obtain ⟨p, hp, hpp⟩ := hT _ _ hc hc₂ (by simp)
      exact ⟨p, FindsW.other hp hT (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpp), hpp⟩
    | isFalse _ _ hr₂ =>
      obtain ⟨o₃, h₃, hp₃⟩ := ih hr₂ hne
      exact ⟨o₃, FindsW.isFalse hc hT h₃, hp₃⟩
    | other hc₂ _ hn₂ =>
      obtain ⟨p, hp, hpp⟩ := hT _ _ hc hc₂ (bool_ne_noValue hn₂)
      exact ⟨p, FindsW.other hp hT (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpp), hpp⟩
  | other hc hT hn =>
    cases h₂ with
    | isTrue hc₂ _ _ =>
      obtain ⟨p, hp, hpp⟩ := hT _ _ hc hc₂ (fun h => bool_ne_noValue hn h.symm)
      exact ⟨p, FindsW.other hp hT (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpp), hpp⟩
    | isFalse hc₂ _ _ =>
      obtain ⟨p, hp, hpp⟩ := hT _ _ hc hc₂ (fun h => bool_ne_noValue hn h.symm)
      exact ⟨p, FindsW.other hp hT (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpp), hpp⟩
    | other hc₂ _ _ =>
      obtain ⟨p, hp, hpp⟩ := hT _ _ hc hc₂ hne
      exact ⟨p, FindsW.other hp hT (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpp), hpp⟩

/-! ## An outcome of `FindsW` with a `present` source is one of `find` -/

theorem match_not_present (c : Ctx) (Φ : Frame) : ¬ (c.raise Φ (.match_ [])).HasPresent := by
  rintro ⟨s, hs, hr⟩
  simp [Ctx.raise, Outcome.sources] at hs
  subst hs
  cases hr

/-- `Finds` passes a prefix whose conditions are `false` in the memo. -/
theorem finds_pre {c : Ctx} {M : Memo} {op : Expr} {Φ : Frame} {cond : Expr} {rest : List Thunk}
    {rs : List Place} {o : Outcome} :
    ∀ (pre : List Thunk) (n : Nat),
      (∀ k' t', pre[k']? = some t' →
        M ⟨Φ.extend op t' (k' + n), cond⟩ = some (.val (.bool false))) →
      Finds c M op Φ cond (pre.length + n) rest rs o →
      ∃ rs', Finds c M op Φ cond n (pre ++ rest) rs' o
  | [], n, _, h => ⟨rs, by simpa using h⟩
  | t₀ :: pre, n, hp, h => by
    have h' : Finds c M op Φ cond (pre.length + (n + 1)) rest rs o := by
      rw [show pre.length + (n + 1) = (t₀ :: pre).length + n by simp; omega]
      exact h
    obtain ⟨rs', hF⟩ := finds_pre pre (n + 1) (fun k' t' ht' => by
      have := hp (k' + 1) t' (by simpa using ht')
      rw [show k' + 1 + n = k' + (n + 1) by omega] at this
      exact this) h'
    have h0 := hp 0 t₀ rfl
    rw [Nat.zero_add] at h0
    exact ⟨_, Finds.isFalse h0 hF⟩

theorem findsW_out {Φ : Frame} {l cond : Expr} {v : Value} (hl : Late.MayOut w ⟨Φ, l⟩ (.val v))
    (hch : ¬ w.Changes ⟨Φ, l⟩) :
    ∀ (rest pre : List Thunk) (o : Outcome), v.asList? = some (pre ++ rest) →
      (∀ k' t', pre[k']? = some t' →
        Late.MayOut w ⟨Φ.extend (.find l cond) t' (k' + 1), cond⟩ (.val (.bool false))) →
      FindsW w (.find l cond) Φ cond (pre.length + 1) rest o → o.HasPresent →
      Late.MayOut w ⟨Φ, .find l cond⟩ o
  | [], pre, o, _, _, h, hp => by
    cases h with
    | nil => exact absurd hp (match_not_present _ _)
  | t :: rest, pre, o, hv, hpre, h, hp => by
    cases h with
    | isTrue hc _ he =>
      have ht : (pre ++ t :: rest)[pre.length]? = some t := by simp
      have hf : ∀ k' t', k' < pre.length → (pre ++ t :: rest)[k']? = some t' →
          Late.MayOut w ⟨Φ.extend (.find l cond) t' (k' + 1), cond⟩ (.val (.bool false)) := by
        intro k' t' hk ht'
        rw [List.getElem?_append_left hk] at ht'
        exact hpre k' t' ht'
      rcases he with ⟨u, rfl, rfl⟩ | ⟨e, Ψ, rfl, ho, -⟩
      · exact absurd hp (fun h => Lemma.Ir.QuerySimStepBasic.hasPresent_noValue h u rfl)
      · exact Late.MayOut.step (Late.AStep.found hl hv ht hf hc forces_single hch) (single_reads ho _)
    | isFalse hc _ hr =>
      refine findsW_out hl hch rest (pre ++ [t]) o (by rw [List.append_assoc]; exact hv) ?_
        (by rw [List.length_append, List.length_singleton]; exact hr) hp
      intro k' t' ht'
      by_cases hk : k' < pre.length
      · rw [List.getElem?_append_left hk] at ht'
        exact hpre k' t' ht'
      · rw [List.getElem?_append_right (by omega)] at ht'
        have hk' : k' - pre.length = 0 := by
          cases hi : k' - pre.length with
          | zero => rfl
          | succ i =>
            rw [hi] at ht'
            simp at ht'
        rw [hk'] at ht'
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ht'
        subst ht'
        rw [show k' = pre.length by omega]
        exact hc
    | other hc _ hn =>
      let op := Expr.find l cond
      let ct : Place := ⟨Φ.extend op t (pre.length + 1), cond⟩
      let M : Memo := fun r =>
        if r = ⟨Φ, l⟩ then some (.val v)
        else if r = ct then some o
        else if ∃ k' t', pre[k']? = some t' ∧ r = ⟨Φ.extend op t' (k' + 1), cond⟩ then
          some (.val (.bool false))
        else none
      have hctl : ct ≠ ⟨Φ, l⟩ := by
        intro h
        exact Lemma.Ir.QuerySimStepList.extend_ne _ _ _ _ (congrArg Place.frame h)
      have hMl : M ⟨Φ, l⟩ = some (.val v) := by simp [M]
      have hMc : M ct = some o := by simp [M, hctl]
      have hMp : ∀ k' t', pre[k']? = some t' →
          M ⟨Φ.extend op t' (k' + 1), cond⟩ = some (.val (.bool false)) := by
        intro k' t' ht'
        have hk : k' < pre.length := (List.getElem?_eq_some_iff.mp ht').1
        have h1 : (⟨Φ.extend op t' (k' + 1), cond⟩ : Place) ≠ ⟨Φ, l⟩ := by
          intro h
          exact Lemma.Ir.QuerySimStepList.extend_ne _ _ _ _ (congrArg Place.frame h)
        have h2 : (⟨Φ.extend op t' (k' + 1), cond⟩ : Place) ≠ ct := by
          intro h
          have := extend_pos (congrArg Place.frame h)
          omega
        simp only [M]
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨k', t', ht', rfl⟩)]
      obtain ⟨rs', hF⟩ := finds_pre (c := w.ctx) (M := M) (op := op) (Φ := Φ) (cond := cond)
        (rest := t :: rest) pre 1 hMp (Finds.other hMc hn)
      have hstep : Step w.ctx M ⟨Φ, .find l cond⟩ (⟨Φ, l⟩ :: rs') o := Step.find hMl hv hF
      refine Late.MayOut.step (Late.AStep.step hstep (not_element fun _ h => by cases h) ?_) ?_
      · intro l' b' hb
        simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, -⟩ := hb
        exact hch
      · intro r _ o' hr
        by_cases h1 : r = ⟨Φ, l⟩
        · subst h1
          rw [hMl] at hr
          cases hr
          exact hl
        · by_cases h2 : r = ct
          · subst h2
            rw [hMc] at hr
            cases hr
            exact hc
          · by_cases h3 : ∃ k' t', pre[k']? = some t' ∧ r = ⟨Φ.extend op t' (k' + 1), cond⟩
            · obtain ⟨k', t', ht', rfl⟩ := h3
              rw [hMp k' t' ht'] at hr
              cases hr
              exact hpre k' t' ht'
            · simp [M, h1, h2, h3] at hr

theorem find_none {Φ : Frame} {l cond : Expr} (hp : Late.MayBePresent w ⟨Φ, l⟩) :
    Late.MayBePresent w ⟨Φ, .find l cond⟩ := by
  by_cases hch : w.Changes ⟨Φ, l⟩
  · exact present_of fun _ hv => Late.MayOut.changing (rfl : (Expr.find l cond).bodyOp? = _) hch hv
  · obtain ⟨p, hp, hpp⟩ := hp
    refine present_by_step hp hpp (Step.findNone (single_eq _ _) (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpp))
      (not_element fun _ h => by cases h) ?_
    intro l' b' hb
    simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    exact hch

theorem find_two {Φ : Frame} {l cond : Expr} {o₁ o₂ : Outcome}
    (h₁ : Two w ⟨Φ, l⟩ ∧ ((Late.MayOut w ⟨Φ, l⟩ o₁ ∧ o₁.NoValue) ∨
      ∃ v ts, Late.MayOut w ⟨Φ, l⟩ (.val v) ∧ v.asList? = some ts ∧
        FindsW w (.find l cond) Φ cond 1 ts o₁))
    (h₂ : Two w ⟨Φ, l⟩ ∧ ((Late.MayOut w ⟨Φ, l⟩ o₂ ∧ o₂.NoValue) ∨
      ∃ v ts, Late.MayOut w ⟨Φ, l⟩ (.val v) ∧ v.asList? = some ts ∧
        FindsW w (.find l cond) Φ cond 1 ts o₂))
    (hne : o₁ ≠ o₂) : Late.MayBePresent w ⟨Φ, .find l cond⟩ := by
  obtain ⟨hT, h₁⟩ := h₁
  obtain ⟨-, h₂⟩ := h₂
  rcases h₁ with ⟨ha₁, hn₁⟩ | ⟨v₁, ts₁, hl₁, hv₁, hF₁⟩ <;>
    rcases h₂ with ⟨ha₂, hn₂⟩ | ⟨v₂, ts₂, hl₂, hv₂, hF₂⟩
  · exact find_none (hT _ _ ha₁ ha₂ hne)
  · exact find_none (hT _ _ ha₁ hl₂ (hn₁ _))
  · exact find_none (hT _ _ hl₁ ha₂ (fun h => hn₂ _ h.symm))
  · by_cases hv : v₁ = v₂
    · subst hv
      rw [hv₁] at hv₂
      cases hv₂
      obtain ⟨o₃, hF₃, hp₃⟩ := findsW_two hF₁ hF₂ hne
      by_cases hch : w.Changes ⟨Φ, l⟩
      · exact present_of fun _ hv =>
          Late.MayOut.changing (rfl : (Expr.find l cond).bodyOp? = _) hch hv
      · exact ⟨o₃, findsW_out hl₁ hch ts₁ [] o₃ (by rw [List.nil_append]; exact hv₁) (by simp)
          hF₃ hp₃, hp₃⟩
    · exact find_none (hT _ _ hl₁ hl₂ (fun h => hv (by cases h; rfl)))

end QueryTwo

end QueryDepthW

end Lemma.Ir
