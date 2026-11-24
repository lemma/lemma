import Specification.Meaning

/-! The rules of the meaning give a term at most one outcome. Nothing here depends on how a program
is stored or evaluated. -/

namespace Lemma.Meaning

variable {D : Definition} {σ : Request}

/-- A strict operator has one outcome. -/
theorem Strict.unique {f : List Value → Option Outcome} {os : List Outcome} {o o' : Outcome}
    (h : Strict f os o) (h' : Strict f os o') : o = o' := by
  cases h with
  | stop hl hh =>
    cases h' with
    | stop hl' _ => rw [hl] at hl'; exact Option.some.inj hl'
    | missing hn _ => exact absurd hh (hn _ (List.mem_of_getLast? hl))
    | value hv =>
      obtain ⟨v, -, hv⟩ := List.mem_map.mp (List.mem_of_getLast? hl)
      cases hv
  | missing hn he =>
    obtain ⟨r, hr⟩ := he
    cases h' with
    | stop hl' hh => exact absurd hh (hn _ (List.mem_of_getLast? hl'))
    | missing _ _ => rfl
    | value hv =>
      obtain ⟨v, -, hv⟩ := List.mem_map.mp hr
      cases hv
  | @value vs _ hv =>
    generalize hos : vs.map Outcome.value = os at h'
    cases h' with
    | stop hl _ =>
      rw [← hos] at hl
      obtain ⟨v, -, hv⟩ := List.mem_map.mp (List.mem_of_getLast? hl)
      cases hv
    | missing _ he =>
      obtain ⟨r, hr⟩ := he
      rw [← hos] at hr
      obtain ⟨v, -, hv⟩ := List.mem_map.mp hr
      cases hv
    | value hv' =>
      have := (List.map_inj_right fun a b hab => Outcome.value.inj hab).mp hos
      subst this
      rw [hv] at hv'
      exact Option.some.inj hv'

/-- `and` and `or` have one outcome. -/
theorem Junction.unique {β : Bool} {os : List Outcome} {o o' : Outcome} (h : Junction β os o)
    (h' : Junction β os o') : o = o' := by
  have hne : ∀ o : Outcome, o = .value (.boolean !β) → o ≠ .value (.boolean β) := by
    rintro o rfl he
    simp at he
  have first : ∀ (b1 b2 a1 a2 : List Outcome) (r1 r2 : Reason),
      (∀ o ∈ b1, ∃ v, o = .value v) → (∀ o ∈ b2, ∃ v, o = .value v) →
      b1 ++ .veto r1 :: a1 = b2 ++ .veto r2 :: a2 → r1 = r2 := by
    intro b1
    induction b1 with
    | nil =>
      intro b2 a1 a2 r1 r2 _ h2 he
      cases b2 with
      | nil => simp at he; exact he.1
      | cons x b2 =>
        obtain ⟨v, rfl⟩ := h2 x (by simp)
        simp at he
    | cons x b1 ih =>
      intro b2 a1 a2 r1 r2 h1 h2 he
      cases b2 with
      | nil =>
        obtain ⟨v, rfl⟩ := h1 x (by simp)
        simp at he
      | cons y b2 =>
        simp only [List.cons_append, List.cons.injEq] at he
        exact ih b2 a1 a2 r1 r2 (fun o ho => h1 o (by simp [ho])) (fun o ho => h2 o (by simp [ho]))
          he.2
  cases h with
  | absorbed ha =>
    cases h' with
    | absorbed _ => rfl
    | veto hn _ _ => exact absurd ha hn
    | all hall => exact absurd rfl (hne _ (hall _ ha))
  | veto hn he hb =>
    cases h' with
    | absorbed ha => exact absurd ha hn
    | veto _ he' hb' => rw [first _ _ _ _ _ _ hb hb' (he.symm.trans he')]
    | all hall =>
      have := hall _ (he ▸ List.mem_append_right _ List.mem_cons_self)
      cases this
  | all hall =>
    cases h' with
    | absorbed ha => exact absurd rfl (hne _ (hall _ ha))
    | veto _ he' _ =>
      have := hall _ (he' ▸ List.mem_append_right _ List.mem_cons_self)
      cases this
    | all _ => rfl

/-- A term has one outcome. -/
theorem Evaluates.unique {ρ : List Value} {t : Term} {o o' : Outcome} (h : Evaluates D σ ρ t o)
    (h' : Evaluates D σ ρ t o') : o = o' := by
  induction h using Evaluates.rec
    (motive_2 := fun ρ es os _ => ∀ os', Walks D σ ρ es os' → os = os')
    (motive_3 := fun f v cs os _ => ∀ os', Checks D σ f v cs os' → os = os')
    (motive_4 := fun ρ β es os _ => ∀ os', Joins D σ ρ β es os' → os = os')
    (motive_5 := fun ρ bs d o _ => ∀ o', Chooses D σ ρ bs d o' → o = o')
    generalizing o' with
  | boolean => cases h'; rfl
  | number => cases h'; rfl
  | binder hv => cases h' with | binder hv' => rw [hv] at hv'; cases hv'; rfl
  | given hp hv _ hs ih =>
    cases h' with
    | given hp' hv' hc' hs' =>
      rw [hp] at hp'; cases hp'; rw [hv] at hv'; cases hv'
      rw [ih _ hc'] at hs
      exact hs.unique hs'
    | default hp' hn _ _ _ _ => rw [hp] at hp'; cases hp'; rw [hv] at hn; cases hn
    | noDefault hp' hn _ _ => rw [hp] at hp'; cases hp'; rw [hv] at hn; cases hn
    | missing hp' hn _ => rw [hp] at hp'; cases hp'; rw [hv] at hn; cases hn
  | default hp hn hd _ _ hs ih1 ih2 =>
    cases h' with
    | given hp' hv _ _ => rw [hp] at hp'; cases hp'; rw [hn] at hv; cases hv
    | default hp' _ hd' he hc' hs' =>
      rw [hp] at hp'; cases hp'; rw [hd] at hd'; cases hd'
      cases ih1 he
      rw [ih2 _ hc'] at hs
      exact hs.unique hs'
    | noDefault hp' _ hd' he => rw [hp] at hp'; cases hp'; rw [hd] at hd'; cases hd'; cases ih1 he
    | missing hp' _ hd' => rw [hp] at hp'; cases hp'; rw [hd] at hd'; cases hd'
  | noDefault hp hn hd _ ih =>
    cases h' with
    | given hp' hv _ _ => rw [hp] at hp'; cases hp'; rw [hn] at hv; cases hv
    | default hp' _ hd' he _ _ => rw [hp] at hp'; cases hp'; rw [hd] at hd'; cases hd'; cases ih he
    | noDefault hp' _ hd' he => rw [hp] at hp'; cases hp'; rw [hd] at hd'; cases hd'; exact ih he
    | missing hp' _ hd' => rw [hp] at hp'; cases hp'; rw [hd] at hd'; cases hd'
  | missing hp hn hd =>
    cases h' with
    | given hp' hv _ _ => rw [hp] at hp'; cases hp'; rw [hn] at hv; cases hv
    | default hp' _ hd' _ _ _ => rw [hp] at hp'; cases hp'; rw [hd] at hd'; cases hd'
    | noDefault hp' _ hd' _ => rw [hp] at hp'; cases hp'; rw [hd] at hd'; cases hd'
    | missing hp' _ _ => rw [hp] at hp'; cases hp'; rfl
  | result hr _ ih =>
    cases h' with
    | result hr' he => rw [hr] at hr'; cases hr'; exact ih he
  | primitive _ hs ih =>
    cases h' with
    | primitive hw hs' => rw [ih _ hw] at hs; exact hs.unique hs'
  | junction _ hs ih =>
    cases h' with
    | junction hw hs' => rw [ih _ hw] at hs; exact hs.unique hs'
  | choose _ ih => cases h' with | choose hc => exact ih _ hc
  | user => cases h'; rfl
  | computation => cases h'; rfl
  | isValue _ ih =>
    cases h' with
    | isValue _ => rfl
    | isVeto he => cases ih he
  | isVeto _ ih =>
    cases h' with
    | isValue he => cases ih he
    | isVeto _ => rfl
  | done => rename_i os' hw; cases hw; rfl
  | hard _ hh ih =>
    rename_i os' hw
    cases hw with
    | hard he _ => cases ih he; rfl
    | goes he _ => cases ih he
    | lacks he _ => cases ih he; exact absurd hh id
  | goes _ _ ih1 ih2 =>
    rename_i os' hw
    cases hw with
    | hard he _ => cases ih1 he
    | goes he hw => cases ih1 he; rw [ih2 _ hw]
    | lacks he _ => cases ih1 he
  | lacks _ _ ih1 ih2 =>
    rename_i os' hw
    cases hw with
    | hard he hh => cases ih1 he; exact absurd hh id
    | goes he _ => cases ih1 he
    | lacks he hw => cases ih1 he; rw [ih2 _ hw]
  | all => rename_i os' hw; cases hw; rfl
  | fails _ hk hh ih =>
    rename_i os' hw
    cases hw with
    | fails he hk' _ => cases ih he; rw [hk] at hk'; cases hk'; rfl
    | holds he hk' _ => cases ih he; rw [hk] at hk'; cases hk'
    | waits he hk' _ => cases ih he; rw [hk] at hk'; cases hk'; exact absurd hh id
  | holds _ hk _ ih1 ih2 =>
    rename_i os' hw
    cases hw with
    | fails he hk' _ => cases ih1 he; rw [hk] at hk'; cases hk'
    | holds he hk' hw => cases ih1 he; rw [hk] at hk'; cases hk'; rw [ih2 _ hw]
    | waits he hk' _ => cases ih1 he; rw [hk] at hk'; cases hk'
  | waits _ hk _ ih1 ih2 =>
    rename_i os' hw
    cases hw with
    | fails he hk' hh => cases ih1 he; rw [hk] at hk'; cases hk'; exact absurd hh id
    | holds he hk' _ => cases ih1 he; rw [hk] at hk'; cases hk'
    | waits he hk' hw => cases ih1 he; rw [hk] at hk'; cases hk'; rw [ih2 _ hw]
  | empty => rename_i os' hw; cases hw; rfl
  | absorbs _ ih =>
    rename_i os' hw
    cases hw with
    | absorbs _ => rfl
    | passes he _ => have := ih he; simp at this
    | vetoed he _ => cases ih he
  | passes _ _ ih1 ih2 =>
    rename_i os' hw
    cases hw with
    | absorbs he => have := ih1 he; simp at this
    | passes _ hw => rw [ih2 _ hw]
    | vetoed he _ => cases ih1 he
  | vetoed _ _ ih1 ih2 =>
    rename_i os' hw
    cases hw with
    | absorbs he => cases ih1 he
    | passes he _ => cases ih1 he
    | vetoed he hw => cases ih1 he; rw [ih2 _ hw]
  | otherwise _ ih => rename_i o' hc; cases hc with | otherwise he => exact ih he
  | yes _ _ ih1 ih2 =>
    rename_i o' hc
    cases hc with
    | yes _ hb => exact ih2 hb
    | no hc _ => have := ih1 hc; simp at this
    | refused hc => cases ih1 hc
  | no _ _ ih1 ih2 =>
    rename_i o' hc
    cases hc with
    | yes hc _ => have := ih1 hc; simp at this
    | no _ hr => exact ih2 _ hr
    | refused hc => cases ih1 hc
  | refused _ ih =>
    rename_i o' hc
    cases hc with
    | yes hc _ => cases ih hc
    | no hc _ => cases ih hc
    | refused hc => cases ih hc; rfl

end Lemma.Meaning
