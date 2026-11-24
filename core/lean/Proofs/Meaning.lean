import Specification.Meaning

/-! The rules of the meaning give a term at most one outcome. Nothing here depends on how a program
is stored or evaluated. -/

namespace Lemma.Meaning

variable {P : Program} {σ : Request}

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

/-- A term has one outcome in a frame. -/
theorem Evaluates.unique {Φ : Frame} {t : Term} {o o' : Outcome} (h : Evaluates P σ Φ t o)
    (h' : Evaluates P σ Φ t o') : o = o' := by
  induction h using Evaluates.rec
    (motive_2 := fun i x p f o _ => ∀ f' o', Gives P σ i x p f' o' → f = f' ∧ o = o')
    (motive_3 := fun i f cs o o1 _ => ∀ o2, Refines P σ i f cs o o2 → o1 = o2)
    (motive_4 := fun i f v cs os _ => ∀ os', Checks P σ i f v cs os' → os = os')
    (motive_5 := fun Φ es os _ => ∀ os', Walks P σ Φ es os' → os = os')
    (motive_6 := fun Φ β es os _ => ∀ os', Joins P σ Φ β es os' → os = os')
    (motive_7 := fun Φ bs d o _ => ∀ o', Chooses P σ Φ bs d o' → o = o')
    generalizing o' with
  | boolean => cases h'; rfl
  | number => cases h'; rfl
  | binder hv => cases h' with | binder hv' => rw [hv] at hv'; cases hv'; rfl
  | parameter hi hD hp _ _ ih1 ih2 =>
    cases h' with
    | parameter hi' hD' hp' hg hr =>
      rw [hi] at hi'; cases hi'; rw [hD] at hD'; cases hD'; rw [hp] at hp'; cases hp'
      obtain ⟨rfl, rfl⟩ := ih1 _ _ hg
      exact ih2 _ hr
  | result hi hD hr _ ih =>
    cases h' with
    | result hi' hD' hr' he =>
      rw [hi] at hi'; cases hi'; rw [hD] at hD'; cases hD'; rw [hr] at hr'; cases hr'
      exact ih he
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
  | self hi => cases h' with | self hi' => rw [hi] at hi'; cases hi'; rfl
  | project _ hD ht _ ih1 ih2 =>
    cases h' with
    | project he hD' ht' ho =>
      cases ih1 he
      rw [hD] at hD'; cases hD'; rw [ht] at ht'; cases ht'
      exact ih2 ho
    | noInstance he => cases ih1 he
  | noInstance _ ih =>
    cases h' with
    | project he _ _ _ => cases ih he
    | noInstance he => exact ih he
  | apply => cases h'; rfl
  | implicit hb _ ih =>
    cases h' with
    | implicit hb' he => rw [hb] at hb'; cases hb'; exact ih he
    | rootBinding hb' _ _ => rw [hb] at hb'; cases hb'
  | rootBinding hb ht _ ih =>
    cases h' with
    | implicit hb' _ => rw [hb] at hb'; cases hb'
    | rootBinding _ ht' he => rw [ht] at ht'; cases ht'; exact ih he
  | argument ha _ ih =>
    rename_i f' o' hg
    cases hg with
    | argument ha' he => rw [ha] at ha'; cases ha'; exact ⟨rfl, ih he⟩
    | request hn _ => rw [ha] at hn; cases hn
    | default hn _ _ _ => rw [ha] at hn; cases hn
    | nothing hn _ _ => rw [ha] at hn; cases hn
  | request hn hv =>
    rename_i f' o' hg
    cases hg with
    | argument ha _ => rw [hn] at ha; cases ha
    | request _ hv' => rw [hv] at hv'; cases hv'; exact ⟨rfl, rfl⟩
    | default _ hv' _ _ => rw [hv] at hv'; cases hv'
    | nothing _ hv' _ => rw [hv] at hv'; cases hv'
  | default hn hv hd _ ih =>
    rename_i f' o' hg
    cases hg with
    | argument ha _ => rw [hn] at ha; cases ha
    | request _ hv' => rw [hv] at hv'; cases hv'
    | default _ _ hd' he => rw [hd] at hd'; cases hd'; exact ⟨rfl, ih he⟩
    | nothing _ _ hd' => rw [hd] at hd'; cases hd'
  | nothing hn hv hd =>
    rename_i f' o' hg
    cases hg with
    | argument ha _ => rw [hn] at ha; cases ha
    | request _ hv' => rw [hv] at hv'; cases hv'
    | default _ _ hd' _ => rw [hd] at hd'; cases hd'
    | nothing _ _ _ => exact ⟨rfl, rfl⟩
  | veto => rename_i o2 hr; cases hr; rfl
  | value _ hs ih =>
    rename_i o2 hr
    cases hr with
    | value hc hs' => rw [ih _ hc] at hs; exact hs.unique hs'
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
