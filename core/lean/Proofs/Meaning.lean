import Specification.Meaning

/-! The rules of the meaning give a term at most one outcome. Nothing here depends on how a program
is stored or evaluated. -/

namespace Lemma.Meaning

variable {P : Program} {σ : Request}

/-- A strict operator has one outcome. -/
theorem Strict.unique {f : List Value → Option Outcome} {os : List Outcome} {o o' : Outcome}
    (h : Strict f os o) (h' : Strict f os o') : o = o' := by
  cases h with
  | stop hl =>
    cases h' with
    | stop hl' => rw [hl] at hl'; exact Option.some.inj hl'
    | waits hn _ => exact absurd (List.mem_of_getLast? hl) (hn _)
    | value hv =>
      obtain ⟨v, -, hv⟩ := List.mem_map.mp (List.mem_of_getLast? hl)
      cases hv
  | waits hn he =>
    obtain ⟨N, hN⟩ := he
    cases h' with
    | stop hl' => exact absurd (List.mem_of_getLast? hl') (hn _)
    | waits _ _ => rfl
    | value hv =>
      obtain ⟨v, -, hv⟩ := List.mem_map.mp hN
      cases hv
  | @value vs _ hv =>
    generalize hos : vs.map Outcome.value = os at h'
    cases h' with
    | stop hl =>
      rw [← hos] at hl
      obtain ⟨v, -, hv⟩ := List.mem_map.mp (List.mem_of_getLast? hl)
      cases hv
    | waits _ he =>
      obtain ⟨N, hN⟩ := he
      rw [← hos] at hN
      obtain ⟨v, -, hv⟩ := List.mem_map.mp hN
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
  have first : ∀ (b1 b2 a1 a2 : List Outcome) (m1 m2 : Cause),
      (∀ o ∈ b1, ∃ v, o = .value v) → (∀ o ∈ b2, ∃ v, o = .value v) →
      b1 ++ .veto m1 :: a1 = b2 ++ .veto m2 :: a2 → m1 = m2 := by
    intro b1
    induction b1 with
    | nil =>
      intro b2 a1 a2 m1 m2 _ h2 he
      cases b2 with
      | nil => simp at he; exact he.1
      | cons x b2 =>
        obtain ⟨v, rfl⟩ := h2 x (by simp)
        simp at he
    | cons x b1 ih =>
      intro b2 a1 a2 m1 m2 h1 h2 he
      cases b2 with
      | nil =>
        obtain ⟨v, rfl⟩ := h1 x (by simp)
        simp at he
      | cons y b2 =>
        simp only [List.cons_append, List.cons.injEq] at he
        exact ih b2 a1 a2 m1 m2 (fun o ho => h1 o (by simp [ho])) (fun o ho => h2 o (by simp [ho]))
          he.2
  cases h with
  | absorbed ha =>
    cases h' with
    | absorbed _ => rfl
    | waits hn _ => exact absurd ha hn
    | veto hn _ _ _ => exact absurd ha hn
    | all hall => exact absurd rfl (hne _ (hall _ ha))
  | waits hn he =>
    obtain ⟨N, hN⟩ := he
    cases h' with
    | absorbed ha => exact absurd ha hn
    | waits _ _ => rfl
    | veto _ hw _ _ => exact absurd hN (hw N)
    | all hall => cases hall _ hN
  | veto hn hw he hb =>
    cases h' with
    | absorbed ha => exact absurd ha hn
    | waits _ he' =>
      obtain ⟨N, hN⟩ := he'
      exact absurd hN (hw N)
    | veto _ _ he' hb' => rw [first _ _ _ _ _ _ hb hb' (he.symm.trans he')]
    | all hall => cases hall _ (he ▸ List.mem_append_right _ List.mem_cons_self)
  | all hall =>
    cases h' with
    | absorbed ha => exact absurd rfl (hne _ (hall _ ha))
    | waits _ he =>
      obtain ⟨N, hN⟩ := he
      cases hall _ hN
    | veto _ _ he' _ => cases hall _ (he' ▸ List.mem_append_right _ List.mem_cons_self)
    | all _ => rfl

/-- Determinism (12, guarantee 10): a term has at most one outcome in a frame. -/
theorem Evaluates.unique {Φ : Frame} {t : Term} {o o' : Outcome} (h : Evaluates P σ Φ t o)
    (h' : Evaluates P σ Φ t o') : o = o' := by
  revert o'
  apply @Evaluates.rec P σ
    (fun Φ t o _ => ∀ {o'}, Evaluates P σ Φ t o' → o = o')
    (fun Φ ω x _ => ∀ x', Owns P σ Φ ω x' → x = x')
    (fun F w us f o _ => ∀ o', Scaled P σ F w us f o' → o = o')
    (fun ℓ o _ => ∀ o', Forces P σ ℓ o' → o = o')
    (fun es o _ => ∀ o', Finds P σ es o' → o = o')
    (fun i x p f o _ => ∀ f' o', Gives P σ i x p f' o' → f = f' ∧ o = o')
    (fun i f cs o o1 _ => ∀ o2, Refines P σ i f cs o o2 → o1 = o2)
    (fun i f v cs os _ => ∀ os', Checks P σ i f v cs os' → os = os')
    (fun es os _ => ∀ os', Walks P σ es os' → os = os')
    (fun β es os _ => ∀ os', Joins P σ β es os' → os = os')
    (fun Φ bs d o _ => ∀ o', Chooses P σ Φ bs d o' → o = o')
  case t => exact h
  case boolean =>
    intros
    rename_i h'
    cases h'; rfl
  case number =>
    intros
    rename_i h'
    cases h'; rfl
  case ratio =>
    intros
    rename_i h'
    cases h'; rfl
  case text =>
    intros
    rename_i h'
    cases h'; rfl
  case date =>
    intros
    rename_i h'
    cases h'; rfl
  case time =>
    intros
    rename_i h'
    cases h'; rfl
  case instant =>
    intros
    rename_i h'
    cases h'; rfl
  case binder =>
    intros
    rename_i hv _ ih o' h'
    cases h' with | binder hv' hf => rw [hv] at hv'; cases hv'; exact ih _ hf
  case parameter =>
    intros
    rename_i hi hD hp _ _ ih1 ih2 o' h'
    cases h' with
    | parameter hi' hD' hp' hg hr =>
      rw [hi] at hi'; cases hi'; rw [hD] at hD'; cases hD'; rw [hp] at hp'; cases hp'
      obtain ⟨rfl, rfl⟩ := ih1 _ _ hg
      exact ih2 _ hr
  case result =>
    intros
    rename_i hi hD hr _ ih o' h'
    cases h' with
    | result hi' hD' hr' he =>
      rw [hi] at hi'; cases hi'; rw [hD] at hD'; cases hD'; rw [hr] at hr'; cases hr'
      exact ih he
  case primitive =>
    intros
    rename_i _ hs ih o' h'
    cases h' with
    | primitive hw hs' => rw [ih _ hw] at hs; exact hs.unique hs'
  case junction =>
    intros
    rename_i _ hs ih o' h'
    cases h' with
    | junction hw hs' => rw [ih _ hw] at hs; exact hs.unique hs'
  case choose =>
    intros
    rename_i _ ih o' h'
    cases h' with | choose hc => exact ih _ hc
  case veto =>
    intros
    rename_i h'
    cases h'; rfl
  case isValue =>
    intros
    rename_i _ ih o' h'
    cases h' with
    | isValue _ => rfl
    | isVeto he => cases ih he
    | isWaits he => cases ih he
  case isVeto =>
    intros
    rename_i _ ih o' h'
    cases h' with
    | isValue he => cases ih he
    | isVeto _ => rfl
    | isWaits he => cases ih he
  case isWaits =>
    intros
    rename_i _ ih o' h'
    cases h' with
    | isValue he => cases ih he
    | isVeto he => cases ih he
    | isWaits he => cases ih he; rfl
  case self =>
    intros
    rename_i hi o' h'
    cases h' with | self hi' => rw [hi] at hi'; cases hi'; rfl
  case project =>
    intros
    rename_i _ hD ht _ ih1 ih2 o' h'
    cases h' with
    | project he hD' ht' ho =>
      cases ih1 he
      rw [hD] at hD'; cases hD'; rw [ht] at ht'; cases ht'
      exact ih2 ho
    | noInstance he hn => cases ih1 he; exact absurd rfl (hn _)
  case noInstance =>
    intros
    rename_i _ hn ih o' h'
    cases h' with
    | project he _ _ _ => cases ih he; exact absurd rfl (hn _)
    | noInstance he _ => exact ih he
  case apply =>
    intros
    rename_i h'
    cases h'; rfl
  case implicit =>
    intros
    rename_i hb _ ih o' h'
    cases h' with
    | implicit hb' he => rw [hb] at hb'; cases hb'; exact ih he
    | rootBinding hb' _ _ => rw [hb] at hb'; cases hb'
  case rootBinding =>
    intros
    rename_i hb ht _ ih o' h'
    cases h' with
    | implicit hb' _ => rw [hb] at hb'; cases hb'
    | rootBinding _ ht' he => rw [ht] at ht'; cases ht'; exact ih he
  case list =>
    intros
    rename_i h'
    cases h'; rfl
  case noList =>
    intros
    rename_i _ hn ih o' h'
    cases h' with
    | noList he _ => exact ih he
    | map he => cases ih he; exact absurd rfl (hn _)
    | collect _ he _ _ => cases ih he; exact absurd rfl (hn _)
    | find he _ => cases ih he; exact absurd rfl (hn _)
    | quantifier he _ _ => cases ih he; exact absurd rfl (hn _)
  case map =>
    intros
    rename_i _ ih o' h'
    cases h' with
    | noList he hn => cases ih he; exact absurd rfl (hn _)
    | map he => cases ih he; rfl
    | collect hop _ _ _ => rcases hop with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | h <;> cases h
  case collect =>
    intros
    rename_i hop _ _ hs ih1 ih2 o' h'
    cases h' with
    | noList he hn => cases ih1 he; exact absurd rfl (hn _)
    | map _ => rcases hop with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | h <;> cases h
    | collect _ he hw hs' =>
      cases ih1 he
      rw [ih2 _ hw] at hs
      exact hs.unique hs'
    | find _ _ => rcases hop with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | h <;> cases h
    | quantifier _ _ _ => rcases hop with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | h <;> cases h
  case find =>
    intros
    rename_i _ _ ih1 ih2 o' h'
    cases h' with
    | noList he hn => cases ih1 he; exact absurd rfl (hn _)
    | collect hop _ _ _ => rcases hop with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | h <;> cases h
    | find he hf => cases ih1 he; exact ih2 _ hf
  case quantifier =>
    intros
    rename_i _ _ hs ih1 ih2 o' h'
    cases h' with
    | noList he hn => cases ih1 he; exact absurd rfl (hn _)
    | collect hop _ _ _ => rcases hop with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | h <;> cases h
    | quantifier he hj hs' =>
      cases ih1 he
      rw [ih2 _ hj] at hs
      exact hs.unique hs'
  case noEnd =>
    intros
    rename_i _ hn ih o' h'
    cases h' with
    | noEnd he _ => exact ih he
    | «end» he _ _ => cases ih he; exact absurd rfl (hn _)
    | empty he => cases ih he; exact absurd rfl (hn _)
  case «end» =>
    intros
    rename_i _ hℓ _ ih1 ih2 o' h'
    cases h' with
    | noEnd he hn => cases ih1 he; exact absurd rfl (hn _)
    | «end» he hℓ' hf => cases ih1 he; rw [hℓ] at hℓ'; cases hℓ'; exact ih2 _ hf
    | empty he => cases ih1 he; simp at hℓ
  case empty =>
    intros
    rename_i _ ih o' h'
    cases h' with
    | noEnd he hn => cases ih he; exact absurd rfl (hn _)
    | «end» he hℓ _ => cases ih he; simp at hℓ
    | empty _ => rfl
  case quantity =>
    intros
    rename_i _ _ ih1 ih2 o' h'
    cases h' with
    | quantity hw hs => cases ih1 _ hw; exact ih2 _ hs
    | noQuantity hw => cases ih1 _ hw
  case noQuantity =>
    intros
    rename_i _ ih o' h'
    cases h' with
    | quantity hw _ => cases ih _ hw
    | noQuantity hw => cases ih _ hw; rfl
  case magnitude =>
    intros
    rename_i _ _ ih1 ih2 o' h'
    cases h' with
    | magnitude he hs => cases ih1 he; exact ih2 _ hs
    | noMagnitude he hn => cases ih1 he; exact absurd rfl (hn _)
  case noMagnitude =>
    intros
    rename_i _ hn ih o' h'
    cases h' with
    | magnitude he _ => cases ih he; exact absurd rfl (hn _)
    | noMagnitude he _ => exact ih he
  case keep =>
    intros
    rename_i _ hs ih o' h'
    cases h' with
    | keep hw hs' => rw [ih _ hw] at hs; exact hs.unique hs'
  case fresh =>
    intros
    rename_i _ _ hs ih1 ih2 o' h'
    cases h' with
    | fresh hw hk hs' =>
      cases ih1 _ hw
      rw [ih2 _ hk] at hs
      exact hs.unique hs'
    | noFresh hw => cases ih1 _ hw
  case noFresh =>
    intros
    rename_i _ ih o' h'
    cases h' with
    | fresh hw _ _ => cases ih _ hw
    | noFresh hw => cases ih _ hw; rfl
  case total =>
    intros
    rename_i _ _ _ hs ih1 ih2 ih3 o' h'
    cases h' with
    | total he hw hk hs' =>
      cases ih1 he
      cases ih2 _ hw
      rw [ih3 _ hk] at hs
      exact hs.unique hs'
    | noAddends he hn => cases ih1 he; exact absurd rfl (hn _)
    | noTotal he hw => cases ih2 _ hw
  case noAddends =>
    intros
    rename_i _ hn ih o' h'
    cases h' with
    | total he _ _ _ => cases ih he; exact absurd rfl (hn _)
    | noAddends he _ => exact ih he
    | noTotal he _ => cases ih he; exact absurd rfl (hn _)
  case noTotal =>
    intros
    rename_i _ _ ih1 ih2 o' h'
    cases h' with
    | total he hw _ _ => cases ih2 _ hw
    | noAddends he hn => cases ih1 he; exact absurd rfl (hn _)
    | noTotal he hw => cases ih2 _ hw; rfl
  case nobody =>
    intros
    rename_i x' hw
    cases hw; rfl
  case somebody =>
    intros
    rename_i _ ih x' hw
    cases hw with
    | somebody he => cases ih he; rfl
    | unknown he hn => cases ih he; exact absurd rfl (hn _)
  case unknown =>
    intros
    rename_i _ hn ih x' hw
    cases hw with
    | somebody he => cases ih he; exact absurd rfl (hn _)
    | unknown he _ => cases ih he; rfl
  case literals =>
    intros
    rename_i hf o' hs
    cases hs with
    | literals hf' => rw [hf] at hf'; exact Option.some.inj hf'
  case scales =>
    intros
    rename_i _ hs ih o' hs'
    cases hs' with
    | scales hw hs'' => rw [ih _ hw] at hs; exact hs.unique hs''
  case ready =>
    intros
    rename_i o' hf
    cases hf; rfl
  case term =>
    intros
    rename_i _ ih o' hf
    cases hf with | term he => exact ih he
  case nowhere =>
    intros
    rename_i o' hf
    cases hf; rfl
  case here =>
    intros
    rename_i _ _ ih1 ih2 o' hf
    cases hf with
    | here _ hℓ => exact ih2 _ hℓ
    | later he _ => have := ih1 he; simp at this
    | stops he hn => cases ih1 he; exact absurd rfl (hn _)
  case later =>
    intros
    rename_i _ _ ih1 ih2 o' hf
    cases hf with
    | here he _ => have := ih1 he; simp at this
    | later _ hr => exact ih2 _ hr
    | stops he hn => cases ih1 he; exact absurd rfl (hn _)
  case stops =>
    intros
    rename_i _ hn ih o' hf
    cases hf with
    | here he _ => cases ih he; exact absurd rfl (hn _)
    | later he _ => cases ih he; exact absurd rfl (hn _)
    | stops he _ => cases ih he; rfl
  case argument =>
    intros
    rename_i ha _ ih f' o' hg
    cases hg with
    | argument ha' he => rw [ha] at ha'; cases ha'; exact ⟨rfl, ih he⟩
    | request hn _ _ _ _ => rw [ha] at hn; cases hn
    | measures hn _ _ _ _ _ => rw [ha] at hn; cases hn
    | noMeasures hn _ _ _ _ => rw [ha] at hn; cases hn
    | rows hn _ _ _ => rw [ha] at hn; cases hn
    | invalid hn _ => rw [ha] at hn; cases hn
    | default hn _ _ _ => rw [ha] at hn; cases hn
    | noElements hn _ _ _ => rw [ha] at hn; cases hn
    | nothing hn _ _ _ => rw [ha] at hn; cases hn
  case request =>
    intros
    rename_i hn hv hm _ hp f' o' hg
    cases hg with
    | argument ha _ => rw [hn] at ha; cases ha
    | request _ hv' _ _ hp' =>
      rw [hv] at hv'; cases hv'
      rw [hp] at hp'; cases hp'
      exact ⟨rfl, rfl⟩
    | measures _ _ _ hm' _ _ => rw [hm] at hm'; cases hm'
    | noMeasures _ _ _ hm' _ => rw [hm] at hm'; cases hm'
    | rows _ hv' _ _ => rw [hv] at hv'; cases hv'; cases hp
    | invalid _ hv' => rw [hv] at hv'; cases hv'; cases hp
    | default _ hv' _ _ => rw [hv] at hv'; cases hv'
    | noElements _ hv' _ _ => rw [hv] at hv'; cases hv'
    | nothing _ hv' _ _ => rw [hv] at hv'; cases hv'
  case measures =>
    intros
    rename_i hn hv hi hm _ _ ih1 ih2 f' o' hg
    cases hg with
    | argument ha _ => rw [hn] at ha; cases ha
    | request _ _ hm' _ _ => rw [hm] at hm'; cases hm'
    | measures _ hv' _ hm' hw hs =>
      rw [hv] at hv'; cases hv'
      rw [hm] at hm'; cases hm'
      cases ih1 _ hw
      exact ⟨rfl, ih2 _ hs⟩
    | noMeasures _ hv' _ hm' hw =>
      rw [hm] at hm'; cases hm'
      cases ih1 _ hw
    | rows _ _ _ hm' => rw [hm] at hm'; cases hm'
    | invalid _ hv' => rw [hv] at hv'; cases hv'; exact absurd hi id
    | default _ hv' _ _ => rw [hv] at hv'; cases hv'
    | noElements _ hv' _ _ => rw [hv] at hv'; cases hv'
    | nothing _ hv' _ _ => rw [hv] at hv'; cases hv'
  case noMeasures =>
    intros
    rename_i hn hv hi hm _ ih f' o' hg
    cases hg with
    | argument ha _ => rw [hn] at ha; cases ha
    | request _ _ hm' _ _ => rw [hm] at hm'; cases hm'
    | measures _ _ _ hm' hw _ =>
      rw [hm] at hm'; cases hm'
      cases ih _ hw
    | noMeasures _ _ _ hm' hw =>
      rw [hm] at hm'; cases hm'
      cases ih _ hw
      exact ⟨rfl, rfl⟩
    | rows _ _ _ hm' => rw [hm] at hm'; cases hm'
    | invalid _ hv' => rw [hv] at hv'; cases hv'; exact absurd hi id
    | default _ hv' _ _ => rw [hv] at hv'; cases hv'
    | noElements _ hv' _ _ => rw [hv] at hv'; cases hv'
    | nothing _ hv' _ _ => rw [hv] at hv'; cases hv'
  case rows =>
    intros
    rename_i hn hv hr hm f' o' hg
    cases hg with
    | argument ha _ => rw [hn] at ha; cases ha
    | request _ hv' _ _ hp => rw [hv] at hv'; cases hv'; cases hp
    | measures _ _ _ hm' _ _ => rw [hm] at hm'; cases hm'
    | noMeasures _ _ _ hm' _ => rw [hm] at hm'; cases hm'
    | rows _ hv' hr' _ =>
      rw [hv] at hv'; cases hv'; rw [hr] at hr'; cases hr'
      exact ⟨rfl, rfl⟩
    | invalid _ hv' => rw [hv] at hv'; cases hv'
    | default _ hv' _ _ => rw [hv] at hv'; cases hv'
    | noElements _ hv' _ _ => rw [hv] at hv'; cases hv'
    | nothing _ hv' _ _ => rw [hv] at hv'; cases hv'
  case invalid =>
    intros
    rename_i hn hv f' o' hg
    cases hg with
    | argument ha _ => rw [hn] at ha; cases ha
    | request _ hv' _ _ hp => rw [hv] at hv'; cases hv'; cases hp
    | measures _ hv' hi _ _ _ => rw [hv] at hv'; cases hv'; exact absurd hi id
    | noMeasures _ hv' hi _ _ => rw [hv] at hv'; cases hv'; exact absurd hi id
    | rows _ hv' _ _ => rw [hv] at hv'; cases hv'
    | invalid _ _ => exact ⟨rfl, rfl⟩
    | default _ hv' _ _ => rw [hv] at hv'; cases hv'
    | noElements _ hv' _ _ => rw [hv] at hv'; cases hv'
    | nothing _ hv' _ _ => rw [hv] at hv'; cases hv'
  case default =>
    intros
    rename_i hn hv hd _ ih f' o' hg
    cases hg with
    | argument ha _ => rw [hn] at ha; cases ha
    | request _ hv' _ _ _ => rw [hv] at hv'; cases hv'
    | measures _ hv' _ _ _ _ => rw [hv] at hv'; cases hv'
    | noMeasures _ hv' _ _ _ => rw [hv] at hv'; cases hv'
    | rows _ hv' _ _ => rw [hv] at hv'; cases hv'
    | invalid _ hv' => rw [hv] at hv'; cases hv'
    | default _ _ hd' he => rw [hd] at hd'; cases hd'; exact ⟨rfl, ih he⟩
    | noElements _ _ hd' _ => rw [hd] at hd'; cases hd'
    | nothing _ _ hd' _ => rw [hd] at hd'; cases hd'
  case noElements =>
    intros
    rename_i hn hv hd hl f' o' hg
    cases hg with
    | argument ha _ => rw [hn] at ha; cases ha
    | request _ hv' _ _ _ => rw [hv] at hv'; cases hv'
    | measures _ hv' _ _ _ _ => rw [hv] at hv'; cases hv'
    | noMeasures _ hv' _ _ _ => rw [hv] at hv'; cases hv'
    | rows _ hv' _ _ => rw [hv] at hv'; cases hv'
    | invalid _ hv' => rw [hv] at hv'; cases hv'
    | default _ _ hd' _ => rw [hd] at hd'; cases hd'
    | noElements _ _ _ _ => exact ⟨rfl, rfl⟩
    | nothing _ _ _ hl' => rw [hl] at hl'; cases hl'
  case nothing =>
    intros
    rename_i hn hv hd hl f' o' hg
    cases hg with
    | argument ha _ => rw [hn] at ha; cases ha
    | request _ hv' _ _ _ => rw [hv] at hv'; cases hv'
    | measures _ hv' _ _ _ _ => rw [hv] at hv'; cases hv'
    | noMeasures _ hv' _ _ _ => rw [hv] at hv'; cases hv'
    | rows _ hv' _ _ => rw [hv] at hv'; cases hv'
    | invalid _ hv' => rw [hv] at hv'; cases hv'
    | default _ _ hd' _ => rw [hd] at hd'; cases hd'
    | noElements _ _ _ hl' => rw [hl] at hl'; cases hl'
    | nothing _ _ _ _ => exact ⟨rfl, rfl⟩
  case without =>
    intros
    rename_i hn o2 hr
    cases hr with
    | without _ => rfl
    | value _ _ => exact absurd rfl (hn _)
  case value =>
    intros
    rename_i _ hs ih o2 hr
    cases hr with
    | without hn => exact absurd rfl (hn _)
    | value hc hs' => rw [ih _ hc] at hs; exact hs.unique hs'
  case all =>
    intros
    rename_i os' hw
    cases hw; rfl
  case fails =>
    intros
    rename_i _ hk ih os' hw
    cases hw with
    | fails he hk' => cases ih he; rw [hk] at hk'; cases hk'; rfl
    | holds he hk' _ => cases ih he; rw [hk] at hk'; cases hk'
    | waits he hk' _ => cases ih he; rw [hk] at hk'; cases hk'
  case holds =>
    intros
    rename_i _ hk _ ih1 ih2 os' hw
    cases hw with
    | fails he hk' => cases ih1 he; rw [hk] at hk'; cases hk'
    | holds he hk' hw => cases ih1 he; rw [hk] at hk'; cases hk'; rw [ih2 _ hw]
    | waits he hk' _ => cases ih1 he; rw [hk] at hk'; cases hk'
  case waits =>
    intros
    rename_i _ hk _ ih1 ih2 os' hw
    cases hw with
    | fails he hk' => cases ih1 he; rw [hk] at hk'; cases hk'
    | holds he hk' _ => cases ih1 he; rw [hk] at hk'; cases hk'
    | waits he hk' hw => cases ih1 he; rw [hk] at hk'; cases hk'; rw [ih2 _ hw]
  case done =>
    intros
    rename_i os' hw
    cases hw; rfl
  case goes =>
    intros
    rename_i _ _ ih1 ih2 os' hw
    cases hw with
    | stops he => cases ih1 he
    | goes he hw => cases ih1 he; rw [ih2 _ hw]
    | waits he _ => cases ih1 he
  case ended =>
    intros
    rename_i os' hw
    cases hw; rfl
  case absorbs =>
    intros
    rename_i _ ih os' hw
    cases hw with
    | absorbs _ => rfl
    | passes he _ => have := ih he; simp at this
    | without he hn _ => cases ih he; exact absurd rfl (hn _)
  case passes =>
    intros
    rename_i _ _ ih1 ih2 os' hw
    cases hw with
    | absorbs he => have := ih1 he; simp at this
    | passes _ hw => rw [ih2 _ hw]
    | without he hn _ => cases ih1 he; exact absurd rfl (hn _)
  case otherwise =>
    intros
    rename_i _ ih o' hc
    cases hc with | otherwise he => exact ih he
  case yes =>
    intros
    rename_i _ _ ih1 ih2 o' hc
    cases hc with
    | yes _ hb => exact ih2 hb
    | no hc _ => have := ih1 hc; simp at this
    | stops hc hn => cases ih1 hc; exact absurd rfl (hn _)
  case no =>
    intros
    rename_i _ _ ih1 ih2 o' hc
    cases hc with
    | yes hc _ => have := ih1 hc; simp at this
    | no _ hr => exact ih2 _ hr
    | stops hc hn => cases ih1 hc; exact absurd rfl (hn _)
  case stops =>
    intros
    rename_i ih os' hw
    cases hw with
    | stops he => cases ih he; rfl
    | goes he _ => cases ih he
    | waits he _ => cases ih he
  case waits =>
    intros
    rename_i ih1 ih2 os' hw
    cases hw with
    | stops he => cases ih1 he
    | goes he _ => cases ih1 he
    | waits he hw => cases ih1 he; rw [ih2 _ hw]
  case without =>
    intros
    rename_i hn _ ih1 ih2 os' hw
    cases hw with
    | absorbs he => cases ih1 he; exact absurd rfl (hn _)
    | passes he _ => cases ih1 he; exact absurd rfl (hn _)
    | without he _ hw => cases ih1 he; rw [ih2 _ hw]
  case stops =>
    intros
    rename_i hn ih o' hc
    cases hc with
    | yes hc _ => cases ih hc; exact absurd rfl (hn _)
    | no hc _ => cases ih hc; exact absurd rfl (hn _)
    | stops hc _ => cases ih hc; rfl

/-! ## Sorting -/

theorem insert_perm (descending : Bool) (x : Value × Thunk) : ∀ ys : List (Value × Thunk),
    (insert descending x ys).Perm (x :: ys)
  | [] => .refl _
  | y :: ys => by
    unfold insert
    by_cases h : order x.1 y.1 = some (if descending then .gt else .lt)
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      exact ((insert_perm descending x ys).cons y).trans (.swap x y ys)

theorem fold_perm (descending : Bool) : ∀ xs s : List (Value × Thunk),
    (xs.foldl (fun s x => insert descending x s) s).Perm (xs ++ s)
  | [], s => .refl _
  | x :: xs, s => by
    rw [List.foldl_cons, List.cons_append]
    exact (fold_perm descending xs _).trans
      (((insert_perm descending x s).append_left xs).trans List.perm_middle)

/-- The first number does not come after the second. -/
def Before (descending : Bool) (a b : ℚ) : Prop := if descending then b ≤ a else a ≤ b

theorem Before.trans {descending : Bool} {a b c : ℚ} (h : Before descending a b)
    (h' : Before descending b c) : Before descending a c := by
  cases descending
  · exact le_trans (show a ≤ b from h) h'
  · exact le_trans (show c ≤ b from h') h

/-- What a sort key is ordered by: its kind, and its number. The kind of a time has its offset. -/
def rank : Value → Option ((Nat × Int) × ℚ)
  | .number q => some ((0, 0), q)
  | .ratio q => some ((1, 0), q)
  | .measure q _ _ => some ((2, 0), q)
  | .date d => some ((3, 0), d.point)
  | .time t => some ((4, t.offset), t.micros)
  | _ => none

/-- A key of a pair is of the kind. -/
def Keyed (kind : Nat × Int) (x : Value × Thunk) : Prop := ∃ q, rank x.1 = some (kind, q)

/-- The first of two pairs does not come after the second. -/
def Ordered (kind : Nat × Int) (descending : Bool) (x y : Value × Thunk) : Prop :=
  ∀ a b, rank x.1 = some (kind, a) → rank y.1 = some (kind, b) → Before descending a b

theorem compare_cast (a b : Int) : compare a b = compare (a : ℚ) (b : ℚ) := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [compare_lt_iff_lt.mpr h, compare_lt_iff_lt.mpr (Int.cast_lt.mpr h)]
  · rw [compare_eq_iff_eq.mpr rfl, compare_eq_iff_eq.mpr rfl]
  · rw [compare_gt_iff_gt.mpr h, compare_gt_iff_gt.mpr (Int.cast_lt.mpr h)]

theorem order_rank {kind : Nat × Int} {x y : Value} {a b : ℚ} (hx : rank x = some (kind, a))
    (hy : rank y = some (kind, b)) : order x y = some (compare a b) := by
  cases x with
  | number q =>
    cases hx
    cases y <;> cases hy
    rfl
  | ratio q =>
    cases hx
    cases y <;> cases hy
    rfl
  | measure q _ _ =>
    cases hx
    cases y <;> cases hy
    rfl
  | date d =>
    cases hx
    cases y <;> cases hy
    exact congrArg some (compare_cast _ _)
  | time t =>
    cases y with
    | time t' =>
      simp only [rank, Option.some.injEq, Prod.mk.injEq] at hx hy
      obtain ⟨rfl, rfl⟩ := hx
      obtain ⟨ho, rfl⟩ := hy
      exact (ite_eq_left (Prod.mk.inj ho).2.symm).trans (congrArg some (compare_cast _ _))
    | _ => cases hx; cases hy
  | _ => cases hx

theorem rank_same {x : Value} {kind : Nat × Int} {a b : ℚ} (h : rank x = some (kind, a))
    (h' : rank x = some (kind, b)) : a = b := by
  rw [h] at h'
  simpa using h'

theorem order_before {descending : Bool} {a b : ℚ} :
    (compare a b = (if descending then .gt else .lt) → Before descending a b) ∧
    (compare a b ≠ (if descending then .gt else .lt) → Before descending b a) := by
  cases descending
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · have : a < b := compare_lt_iff_lt.mp (by simpa using h)
      exact le_of_lt this
    · have : ¬ a < b := fun hl => h (by simpa using compare_lt_iff_lt.mpr hl)
      exact not_lt.mp this
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · have : b < a := compare_gt_iff_gt.mp (by simpa using h)
      exact le_of_lt this
    · have : ¬ b < a := fun hl => h (by simpa using compare_gt_iff_gt.mpr hl)
      exact not_lt.mp this

theorem insert_ordered {kind : Nat × Int} {descending : Bool} {x : Value × Thunk}
    (hx : Keyed kind x) : ∀ {ys : List (Value × Thunk)}, (∀ y ∈ ys, Keyed kind y) →
    ys.Pairwise (Ordered kind descending) →
    (insert descending x ys).Pairwise (Ordered kind descending)
  | [], _, _ => by simp [insert]
  | y :: ys, hn, hs => by
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hn y (by simp)
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hs
    unfold insert
    rw [order_rank ha hb]
    by_cases h : compare a b = (if descending then .gt else .lt)
    · rw [ite_eq_left (by rw [h])]
      refine List.pairwise_cons.mpr ⟨fun z hz a' c ha' hc => ?_, hs⟩
      obtain rfl := rank_same ha ha'
      rcases List.mem_cons.mp hz with rfl | hz
      · obtain rfl := rank_same hb hc
        exact order_before.1 h
      · exact (order_before.1 h).trans (h1 z hz b c hb hc)
    · rw [ite_eq_right fun h' => h (Option.some.inj h')]
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_,
        insert_ordered ⟨a, ha⟩ (fun z hz => hn z (by simp [hz])) h2⟩
      rcases List.mem_cons.mp ((insert_perm descending x ys).mem_iff.mp hz) with rfl | hz
      · intro b' a' hb' ha'
        obtain rfl := rank_same hb hb'
        obtain rfl := rank_same ha ha'
        exact order_before.2 h
      · exact h1 z hz

/-- Values of which every two have an order are of one kind. -/
theorem one_kind : ∀ {keys : List Value}, (¬ ∃ a ∈ keys, ∃ b ∈ keys, order a b = none) →
    ∃ kind, ∀ k ∈ keys, ∃ q, rank k = some (kind, q)
  | [], _ => ⟨(0, 0), by simp⟩
  | k :: keys, h => by
    have hall : ∀ a ∈ k :: keys, order k a ≠ none :=
      fun a ha hn => h ⟨k, by simp, a, ha, hn⟩
    have hself := hall k (by simp)
    cases k with
    | number q =>
      refine ⟨(0, 0), fun a ha => ?_⟩
      have := hall a ha
      cases a with
      | number q' => exact ⟨q', rfl⟩
      | _ => exact absurd rfl this
    | ratio q =>
      refine ⟨(1, 0), fun a ha => ?_⟩
      have := hall a ha
      cases a with
      | ratio q' => exact ⟨q', rfl⟩
      | _ => exact absurd rfl this
    | measure q _ _ =>
      refine ⟨(2, 0), fun a ha => ?_⟩
      have := hall a ha
      cases a with
      | measure q' _ _ => exact ⟨q', rfl⟩
      | _ => exact absurd rfl this
    | date d =>
      refine ⟨(3, 0), fun a ha => ?_⟩
      have := hall a ha
      cases a with
      | date d' => exact ⟨d'.point, rfl⟩
      | _ => exact absurd rfl this
    | time t =>
      refine ⟨(4, t.offset), fun a ha => ?_⟩
      have := hall a ha
      cases a with
      | time t' =>
        by_cases ho : t.offset = t'.offset
        · exact ⟨t'.micros, by rw [ho]; rfl⟩
        · exact absurd (ite_eq_right ho) this
      | _ => exact absurd rfl this
    | _ => exact absurd rfl hself

/-- A sort has the same elements, in the order of their keys. -/
theorem sorted_spec {descending : Bool} {ls ls' : List Thunk} {keys : List Value}
    (hl : keys.length = ls.length)
    (h : sorted descending ls keys = .value (.list ls')) : ls'.Perm ls ∧
      ∃ (kind : Nat × Int) (xs : List (Value × Thunk)), xs.Perm (keys.zip ls) ∧ xs.map (·.2) = ls' ∧
        (∀ x ∈ xs, Keyed kind x) ∧ xs.Pairwise (Ordered kind descending) := by
  unfold sorted at h
  split_ifs at h with hn
  simp only [Outcome.value.injEq, Value.list.injEq] at h
  have hp := fold_perm descending (keys.zip ls) []
  rw [List.append_nil] at hp
  obtain ⟨kind, hkind⟩ := one_kind hn
  have hnum : ∀ x ∈ keys.zip ls, Keyed kind x := fun x hx =>
    hkind x.1 (List.of_mem_zip (a := x.1) (b := x.2) hx).1
  refine ⟨?_, kind, _, hp, h, fun x hx => hnum x (hp.mem_iff.mp hx), ?_⟩
  · rw [← h]
    have := hp.map (·.2)
    rwa [List.map_snd_zip (by omega)] at this
  · have hgen : ∀ (xs s : List (Value × Thunk)), (∀ x ∈ xs, Keyed kind x) →
        (∀ x ∈ s, Keyed kind x) → s.Pairwise (Ordered kind descending) →
        (xs.foldl (fun s x => insert descending x s) s).Pairwise (Ordered kind descending) := by
      intro xs
      induction xs with
      | nil => exact fun s _ _ hs => hs
      | cons x xs ih =>
        intro s hx hs ho
        rw [List.foldl_cons]
        refine ih _ (fun y hy => hx y (by simp [hy])) (fun y hy => ?_)
          (insert_ordered (hx x (by simp)) hs ho)
        rcases List.mem_cons.mp ((insert_perm descending x s).mem_iff.mp hy) with rfl | hy
        · exact hx _ (by simp)
        · exact hs y hy
    exact hgen _ [] hnum (by simp) .nil

/-! ## Ranges are in order -/

/-- The lower end of a range does not come after its upper end. -/
def InOrder : Value → Prop
  | .range a b => ∃ o, order a b = some o ∧ o ≠ .gt
  | _ => True

theorem compare_swapped {α : Type} [LinearOrder α] (a b : α) : compare b a = (compare a b).swap := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [compare_lt_iff_lt.mpr h, compare_gt_iff_gt.mpr h]; rfl
  · rw [compare_eq_iff_eq.mpr rfl]; rfl
  · rw [compare_lt_iff_lt.mpr h, compare_gt_iff_gt.mpr h]; rfl

theorem order_swap {a b : Value} {o : Ordering} (h : order a b = some o) :
    order b a = some o.swap := by
  cases a <;> cases b <;> simp only [order, reduceCtorEq, Option.some.injEq] at h ⊢
  case time.time s t =>
    by_cases he : s.offset = t.offset
    · rw [ite_eq_left he] at h
      rw [ite_eq_left he.symm, ← Option.some.inj h, compare_swapped]
    · rw [ite_eq_right he] at h
      cases h
  all_goals rw [← h, compare_swapped]

/-- The range of two ends is in order. -/
theorem ranged_inOrder {a b v : Value} (h : ranged a b = .value v) : InOrder v := by
  unfold ranged at h
  split at h
  · cases h
  · rename_i ho
    cases h
    exact ⟨.lt, order_swap ho, by simp⟩
  · rename_i o hn ho
    cases h
    exact ⟨o, ho, fun hg => hn (hg ▸ rfl)⟩

/-- What has an order is no range. -/
theorem InOrder.of_order {a b : Value} {o : Ordering} (h : order a b = some o) :
    InOrder a ∧ InOrder b := by
  cases a <;> cases b <;> first | exact ⟨trivial, trivial⟩ | cases h

theorem datedRange_inOrder {a b : Date} {v : Value} (hp : a.point ≤ b.point)
    (h : datedRange a b = .value v) : InOrder v := by
  unfold datedRange at h
  split at h
  · cases h
    exact ⟨_, rfl, fun hg => absurd (compare_gt_iff_gt.mp hg) (not_lt.mpr hp)⟩
  · cases h

theorem date_point_le {c c' : Civil} {o : Int} (h : c.number ≤ c'.number) :
    (c.date o).point ≤ (c'.date o).point := by
  have : (c.number : Int) ≤ c'.number := by exact_mod_cast h
  simp only [Civil.date, Date.point, Date.wall, Date.offset, dayMicros]
  omega

theorem yearNumber_le {y m : Nat} (hy : 1 ≤ y) (hm : m ≤ 12) :
    Civil.number ⟨y, m, 1⟩ ≤ Civil.number ⟨y + 1, 1, 1⟩ := by
  have hmonths : ∑ i ∈ Finset.Ico 1 m, monthLength y i ≤ yearLength y := by
    refine (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hm)).trans ?_
    by_cases hl : IsLeap y <;> simp [Finset.sum_Ico_succ_top, monthLength, yearLength, hl]
  simp only [Civil.number, Finset.Ico_self, Finset.sum_empty, Nat.sub_self, Nat.add_zero]
  rw [Finset.sum_Ico_succ_top hy]
  omega

/-- The civil day of a date is a day of the calendar. -/
theorem civil_valid (d : Date) : d.civil.Valid := by
  unfold Date.civil
  split
  · rename_i h
    exact h.choose_spec.1
  · refine ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, by simp, ?_⟩
    simp [monthLength]

theorem calendarYear_inOrder {d : Date} {v : Value} (h : calendarYear d = .value v) : InOrder v :=
  datedRange_inOrder (date_point_le (yearNumber_le (civil_valid d).1.1 (by omega))) h

theorem calendarMonth_inOrder {d : Date} {v : Value} (h : calendarMonth d = .value v) :
    InOrder v := by
  refine datedRange_inOrder (date_point_le ?_) h
  obtain ⟨⟨hy, -⟩, ⟨hm, hm'⟩, -⟩ := civil_valid d
  generalize d.civil.year = y at hy ⊢
  generalize d.civil.month = m at hm hm' ⊢
  rcases Nat.lt_or_ge m 12 with hl | hl
  · have h1 : ((12 * ((y : Int) - 1) + ((m : Int) - 1) + 1) / 12 + 1).toNat = y := by omega
    have h2 : ((12 * ((y : Int) - 1) + ((m : Int) - 1) + 1) % 12 + 1).toNat = m + 1 := by omega
    simp only [Civil.plusMonths, h1, h2, Civil.number, Finset.sum_Ico_succ_top hm]
    omega
  · obtain rfl : m = 12 := by omega
    have h1 : ((12 * ((y : Int) - 1) + (((12 : Nat) : Int) - 1) + 1) / 12 + 1).toNat = y + 1 := by
      omega
    have h2 : ((12 * ((y : Int) - 1) + (((12 : Nat) : Int) - 1) + 1) % 12 + 1).toNat = 1 := by
      omega
    have h3 : min 1 (monthLength (y + 1) 1) = 1 := rfl
    simp only [Civil.plusMonths, h1, h2, h3]
    exact yearNumber_le hy (by omega)

theorem calendarWeek_inOrder {d : Date} {v : Value} (h : calendarWeek d = .value v) :
    InOrder v := by
  refine datedRange_inOrder ?_ h
  simp only [Date.point, Date.wall, Date.offset, dayMicros]
  omega

/-- What an outcome of numbers, booleans, dates and the like has is no range. -/
theorem exact_inOrder {k : Amount} {q : ℚ} {v : Value} (h : exact k q = .value v) : InOrder v := by
  unfold exact at h
  split at h
  · cases h
    cases k <;> trivial
  · cases h

theorem divided_inOrder {k : Amount} {q d : ℚ} {v : Value} (h : divided k q d = .value v) :
    InOrder v := by
  unfold divided at h
  split at h
  · cases h
  · exact exact_inOrder h

theorem stepped_inOrder {k : Amount} {f : ℚ → Int} {q s : ℚ} {v : Value}
    (h : stepped k f q s = .value v) : InOrder v := by
  unfold stepped at h
  split at h
  · exact exact_inOrder h
  · cases h

theorem holds_inOrder {b : Prop} [Decidable b] {v : Value} (h : holds b = .value v) :
    InOrder v := by
  cases h
  trivial

theorem ordered_inOrder {op : Operator} {o : Option Ordering} {v : Value}
    (h : ordered op o = some (.value v)) : InOrder v := by
  unfold ordered at h
  split at h <;> first | exact holds_inOrder (Option.some.inj h) | cases h

theorem arithmetic_inOrder {k : Amount} {op : Operator} {a b : ℚ} {v : Value}
    (h : arithmetic k op a b = some (.value v)) : InOrder v := by
  unfold arithmetic at h
  split at h <;> first
    | exact exact_inOrder (Option.some.inj h)
    | exact divided_inOrder (Option.some.inj h)
    | exact stepped_inOrder (Option.some.inj h)
    | exact holds_inOrder (Option.some.inj h)
    | cases h

theorem single_inOrder {k : Amount} {op : Operator} {a : ℚ} {v : Value}
    (h : single k op a = some (.value v)) : InOrder v := by
  unfold single at h
  split at h
  · cases h
    cases k <;> trivial
  all_goals first | exact stepped_inOrder (Option.some.inj h) | cases h

theorem dated_inOrder {d : Date} {v : Value} (h : dated d = .value v) : InOrder v := by
  unfold dated at h
  split at h <;> cases h
  trivial

theorem applyDates_inOrder {op : Operator} {vs : List Value} {v : Value}
    (hvs : ∀ u ∈ vs, InOrder u) (h : applyDates op vs = some (.value v)) : InOrder v := by
  unfold applyDates at h
  split at h
  case h_1 => cases h; trivial
  case h_2 => exact holds_inOrder (Option.some.inj h)
  case h_3 => cases h; trivial
  case h_4 => exact calendarYear_inOrder (Option.some.inj h)
  case h_5 => exact calendarMonth_inOrder (Option.some.inj h)
  case h_6 => exact calendarWeek_inOrder (Option.some.inj h)
  case h_7 =>
    have h := Option.some.inj h
    unfold shiftDuration at h
    split at h
    · exact dated_inOrder h
    · cases h
  case h_8 =>
    have h := Option.some.inj h
    unfold shiftCalendar at h
    split at h
    · split at h <;> cases h
      trivial
    · cases h
  case h_9 => cases h; trivial
  case h_10 =>
    obtain ⟨q, -, hq⟩ := Option.map_eq_some_iff.mp h
    cases hq
    trivial
  case h_11 =>
    cases h
    obtain ⟨o, ho, -⟩ := hvs _ (List.mem_singleton.mpr rfl)
    exact (InOrder.of_order ho).1
  case h_12 =>
    cases h
    obtain ⟨o, ho, -⟩ := hvs _ (List.mem_singleton.mpr rfl)
    exact (InOrder.of_order ho).2
  case h_13 => exact holds_inOrder (Option.some.inj h)
  case h_14 => exact ranged_inOrder (Option.some.inj h)
  case h_15 =>
    have h := Option.some.inj h
    split at h
    · exact holds_inOrder h
    · cases h
  case h_16 => exact ordered_inOrder h
  case h_17 => exact ordered_inOrder h
  case h_18 => cases h

theorem first_inOrder {ls : List Thunk} {q : ℚ} {v : Value} (h : first ls q = .value v) :
    InOrder v := by
  unfold first at h
  split at h <;> cases h
  trivial

theorem applyPlain_inOrder {op : Operator} {vs : List Value} {v : Value}
    (h : applyPlain op vs = some (.value v)) : InOrder v := by
  unfold applyPlain at h
  split at h <;> first
    | exact exact_inOrder (Option.some.inj h)
    | exact divided_inOrder (Option.some.inj h)
    | exact holds_inOrder (Option.some.inj h)
    | exact arithmetic_inOrder h
    | exact single_inOrder h
    | (cases h; trivial)
    | exact first_inOrder (Option.some.inj h)
    | cases h

theorem applyIndex_inOrder {op : Operator} {vs : List Value} {v : Value}
    (h : applyIndex op vs = some (.value v)) : InOrder v := by
  unfold applyIndex at h
  split at h
  · obtain ⟨key, -, hk⟩ := Option.map_eq_some_iff.mp h
    unfold entryOut at hk
    split at hk <;> cases hk
    trivial
  · obtain ⟨key, -, hk⟩ := Option.map_eq_some_iff.mp h
    unfold lookupOut at hk
    split at hk
    · split at hk <;> cases hk
      trivial
    · cases hk
  · cases h

theorem approximate_inOrder {δ : Precision} {k : Amount} {op : Operator} {x y : ℚ} {v : Value}
    (h : approximate δ k op x y = .value v) : InOrder v := by
  unfold approximate at h
  split_ifs at h <;> exact exact_inOrder h

/-- Range order (12): a range that a primitive gives is in order, when those it is applied to are. -/
theorem apply_inOrder {δ : Precision} {op : Operator} {vs : List Value} {v : Value}
    (hvs : ∀ u ∈ vs, InOrder u) (h : apply δ op vs = some (.value v)) : InOrder v := by
  unfold apply at h
  rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
  · rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
    · unfold applyApproximate at h
      split at h <;> first | exact approximate_inOrder (Option.some.inj h) | cases h
    · rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
      · exact applyDates_inOrder hvs h
      · exact applyPlain_inOrder h
  · exact applyIndex_inOrder h

/-! ## List keys (12, guarantee 11) -/

/-- The lower end of a range of two scalars does not come after its upper end. -/
def Part.InOrder : Part → Prop
  | .range a b => ∃ o, a.order b = some o ∧ o ≠ .gt
  | .one _ => True

theorem scalar_order {a b : Value} {x y : Scalar} {o : Ordering} (ha : scalar a = some x)
    (hb : scalar b = some y) (h : order a b = some o) : x.order y = some o := by
  cases a <;> cases b <;> first | (cases ha; cases hb; exact h) | cases h

/-- A part that is made of a value whose ranges are in order is in order. -/
theorem part_inOrder {v : Value} {p : Part} (hv : InOrder v) (h : part v = some p) : p.InOrder := by
  unfold part at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    obtain ⟨o, ho, hg⟩ := hv
    exact ⟨o, scalar_order hx hy ho, hg⟩
  · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp h
    trivial

theorem Scalar.equal_self (a : Scalar) : a.Equal a := by
  cases a <;> rfl

theorem Scalar.order_lt {a b : Scalar} (h : a.order b = some .lt) :
    a.order a = some .eq ∧ b.order a = some .gt := by
  cases a <;> cases b <;> simp only [Scalar.order, reduceCtorEq, Option.some.injEq] at h ⊢
  case time.time s t =>
    by_cases he : s.offset = t.offset
    · rw [ite_eq_left he] at h
      rw [ite_eq_left trivial, ite_eq_left he.symm, compare_swapped s.micros t.micros,
        Option.some.inj h]
      exact ⟨congrArg some (compare_eq_iff_eq.mpr rfl), rfl⟩
    · rw [ite_eq_right he] at h
      cases h
  all_goals exact ⟨compare_eq_iff_eq.mpr rfl, by rw [compare_swapped, h]; rfl⟩

/-- A part in order that is not empty matches a scalar. -/
theorem Part.InOrder.matched {p : Part} (h : p.InOrder) (he : ¬ p.Empty) : ∃ v, p.Matches v := by
  cases p with
  | one a => exact ⟨a, a.equal_self⟩
  | range a b =>
    obtain ⟨o, ho, hg⟩ := h
    cases o with
    | lt =>
      obtain ⟨h1, h2⟩ := Scalar.order_lt ho
      exact ⟨a, .eq, h1, by simp, h2⟩
    | eq => exact absurd ho he
    | gt => exact absurd rfl hg

theorem key_matched : ∀ {key : List Part}, (∀ p ∈ key, p.InOrder) → (¬ ∃ p ∈ key, p.Empty) →
    ∃ vs, Matches key vs
  | [], _, _ => ⟨[], .nil⟩
  | p :: key, h, he => by
    obtain ⟨v, hv⟩ := (h p (by simp)).matched fun hp => he ⟨p, by simp, hp⟩
    obtain ⟨vs, hvs⟩ := key_matched (key := key) (fun q hq => h q (by simp [hq]))
      fun ⟨q, hq, hq'⟩ => he ⟨q, by simp [hq], hq'⟩
    exact ⟨v :: vs, .cons hv hvs⟩

theorem parts_inOrder : ∀ {vs : List Value} {key : List Part}, (∀ v ∈ vs, InOrder v) →
    vs.mapM part = some key → ∀ p ∈ key, p.InOrder
  | [], key, _, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    simp [← h]
  | v :: vs, key, hv, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨p, hp, ps, hps, rfl⟩ := h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact part_inOrder (hv v (by simp)) hp
    · exact parts_inOrder (fun u hu => hv u (by simp [hu])) hps q hq

/-- A well-made index: every key matches some values, and no values match the keys of two entries. -/
inductive WellMade : Value → Prop
  | index {es : List (Instance × List Part)} : (∀ e ∈ es, ∃ vs, Matches e.2 vs) → Distinct es →
      WellMade (.index es)

/-- `entry`, of a key of parts in order, gives a well-made index of its one entry, or the veto that the
key contains no value. -/
theorem entryOut_wellMade {i : Instance} {key : List Part} (hk : ∀ p ∈ key, p.InOrder) :
    (entryOut i key = .value (.index [(i, key)]) ∧ WellMade (.index [(i, key)])) ∨
      entryOut i key = .veto .emptyKey := by
  unfold entryOut
  split
  · exact .inr rfl
  · rename_i he
    refine .inl ⟨rfl, .index (fun e h => ?_) (List.pairwise_singleton _ _)⟩
    rw [List.mem_singleton.mp h]
    exact key_matched hk he

theorem apply_entry (δ : Precision) (i : Instance) (vs : List Value) :
    apply δ .entry (.instance i :: vs) = (vs.mapM part).map (entryOut i) := by
  have : applyApproximate δ .entry (.instance i :: vs) = none := rfl
  have : applyDates .entry (.instance i :: vs) = none := rfl
  have : applyPlain .entry (.instance i :: vs) = none := rfl
  simp only [apply, *, Option.none_or]
  rfl

theorem apply_lookup (δ : Precision) (es : List (Instance × List Part)) (vs : List Value) :
    apply δ .lookup (.index es :: vs) = (vs.mapM part).map (lookupOut es) := by
  have : applyApproximate δ .lookup (.index es :: vs) = none := rfl
  have : applyDates .lookup (.index es :: vs) = none := rfl
  have : applyPlain .lookup (.index es :: vs) = none := rfl
  simp only [apply, *, Option.none_or]
  rfl

/-- `entry`, of values whose ranges are in order, gives a well-made index or a veto. -/
theorem apply_entry_wellMade {δ : Precision} {i : Instance} {vs : List Value} {v : Value}
    (hvs : ∀ u ∈ vs, InOrder u) (h : apply δ .entry (.instance i :: vs) = some (.value v)) :
    WellMade v := by
  rw [apply_entry] at h
  obtain ⟨key, hk, ho⟩ := Option.map_eq_some_iff.mp h
  rcases entryOut_wellMade (i := i) (parts_inOrder hvs hk) with ⟨he, hw⟩ | he
  · rw [he] at ho
    cases ho
    exact hw
  · rw [he] at ho
    cases ho

/-- `index`, of well-made indices, gives a well-made index of all their entries, in order, or a veto. -/
theorem indexOut_wellMade {vs : List Value} (hvs : ∀ v ∈ vs, WellMade v) :
    (indexOut vs = .value (.index (vs.flatMap entries)) ∧ WellMade (.index (vs.flatMap entries))) ∨
      indexOut vs = .veto .duplicateKey ∨
      indexOut vs = .veto .noOrdering := by
  unfold indexOut
  split
  · split
    · rename_i hd
      refine .inl ⟨rfl, .index (fun e he => ?_) hd⟩
      obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp he
      cases hvs v hv with
      | index hm _ => exact hm e he
    · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem Conflict.symm {a b : List Part} (h : Conflict a b) : Conflict b a := by
  obtain ⟨vs, ha, hb⟩ := h
  exact ⟨vs, hb, ha⟩

open Classical in
/-- A `lookup` in a well-made index that gives a value gives the instance of the only entry whose key
matches the values. -/
theorem lookupOut_value {es : List (Instance × List Part)} {key : List Part} {v : Value}
    (hes : WellMade (.index es)) (h : lookupOut es key = .value v) :
    ∃ before i k after vs, es = before ++ (i, k) :: after ∧ v = .instance i ∧
      key = vs.map .one ∧ Matches k vs ∧ ∀ e ∈ before ++ after, ¬ Matches e.2 vs := by
  unfold lookupOut at h
  split at h
  · split at h
    · rename_i e hf
      cases h
      obtain ⟨hp, before, after, rfl, -⟩ := List.find?_eq_some_iff_append.mp hf
      rw [decide_eq_true_iff] at hp
      obtain ⟨vs, hk, hm⟩ := hp
      cases hes with
      | index _ hd =>
        obtain ⟨-, h1, h2⟩ := List.pairwise_append.mp hd
        refine ⟨before, e.1, e.2, after, vs, rfl, rfl, hk, hm, fun e' he' hm' => ?_⟩
        rcases List.mem_append.mp he' with he' | he'
        · exact h2 e' he' e (by simp) ⟨vs, hm', hm⟩
        · exact (List.pairwise_cons.mp h1).1 e' he' ⟨vs, hm, hm'⟩
    · cases h
  · cases h

open Classical in
/-- A `lookup` by values that the key of an entry of a well-made index matches gives the instance of
that entry, when the values have an ordering with the keys. -/
theorem lookupOut_matched {es : List (Instance × List Part)} {e : Instance × List Part}
    {vs : List Scalar} (hes : WellMade (.index es))
    (hc : ∀ e ∈ es, Comparable e.2 (vs.map .one)) (he : e ∈ es) (hm : Matches e.2 vs) :
    lookupOut es (vs.map .one) = .value (.instance e.1) := by
  have hone : Function.Injective Part.one := fun a b h => Part.one.inj h
  generalize ho : lookupOut es (vs.map .one) = o
  have ho' := ho
  unfold lookupOut at ho
  rw [ite_eq_left hc] at ho
  split at ho
  · subst ho
    obtain ⟨before, i, k, after, ws, rfl, hv, hk, -, hn⟩ := lookupOut_value hes ho'
    obtain rfl := hone.list_map hk
    rw [hv]
    rcases List.mem_append.mp he with h | h
    · exact absurd hm (hn e (by simp [h]))
    · rcases List.mem_cons.mp h with rfl | h
      · rfl
      · exact absurd hm (hn e (by simp [h]))
  · rename_i hf
    exact absurd (by rw [decide_eq_true_iff]; exact ⟨vs, rfl, hm⟩) (List.find?_eq_none.mp hf e he)

open Classical in
/-- A `lookup` that gives no value has no key that matches, or a key without an ordering with the
values. -/
theorem lookupOut_veto {es : List (Instance × List Part)} {key : List Part} {m : Cause}
    (h : lookupOut es key = .veto m) :
    (m = .noMatch ∧ ∀ e ∈ es, ∀ vs, key = vs.map .one → ¬ Matches e.2 vs) ∨
      (m = .noOrdering ∧ ∃ e ∈ es, ¬ Comparable e.2 key) := by
  unfold lookupOut at h
  split at h
  · split at h
    · cases h
    · rename_i hf
      cases h
      exact .inl ⟨rfl, fun e he vs hk hm =>
        absurd (by rw [decide_eq_true_iff]; exact ⟨vs, hk, hm⟩) (List.find?_eq_none.mp hf e he)⟩
  · rename_i hc
    cases h
    exact .inr ⟨rfl, by simpa using hc⟩

/-! ## Precision (12, guarantee 9) -/

/-- An amount that fits is exact, and any other is a veto. -/
theorem exact_value {k : Amount} {q : ℚ} {v : Value} :
    exact k q = .value v ↔ Fits q ∧ v = amount k q := by
  unfold exact
  split
  · rename_i h
    simp only [Outcome.value.injEq, h, true_and]
    exact eq_comm
  · rename_i h
    simp [h]

theorem exact_veto {k : Amount} {q : ℚ} {m : Cause} :
    exact k q = .veto m ↔ ¬ Fits q ∧ m = .beyondExact := by
  unfold exact
  split
  · rename_i h
    simp [h]
  · rename_i h
    simp only [Outcome.veto.injEq, h, not_false_eq_true, true_and]
    exact eq_comm

theorem divided_value {k : Amount} {q d : ℚ} {v : Value} :
    divided k q d = .value v ↔ d ≠ 0 ∧ Fits q ∧ v = amount k q := by
  unfold divided
  split
  · rename_i h
    simp [h]
  · rename_i h
    simp only [exact_value, ne_eq, h, not_false_eq_true, true_and]

/-- A sum is exact. -/
theorem add_exact {δ : Precision} {k : Amount} {a b : ℚ} {v : Value} :
    apply δ .add [amount k a, amount k b] = some (.value v) ↔
      Fits (a + b) ∧ v = amount k (a + b) := by
  rw [← exact_value]
  cases k <;> exact ⟨Option.some.inj, congrArg some⟩

/-- A difference is exact. -/
theorem subtract_exact {δ : Precision} {k : Amount} {a b : ℚ} {v : Value} :
    apply δ .subtract [amount k a, amount k b] = some (.value v) ↔
      Fits (a - b) ∧ v = amount k (a - b) := by
  rw [← exact_value]
  cases k <;> exact ⟨Option.some.inj, congrArg some⟩

/-- The kind of a product: that of the factor that is not a ratio. -/
def productKind : Amount → Amount → Amount
  | .ratio, .ratio => .ratio
  | _, _ => .number

/-- A product is exact. -/
theorem multiply_exact {δ : Precision} {k l : Amount} {a b : ℚ} {v : Value} :
    apply δ .multiply [amount k a, amount l b] = some (.value v) ↔
      Fits (a * b) ∧ v = amount (productKind k l) (a * b) := by
  rw [← exact_value]
  cases k <;> cases l <;> exact ⟨Option.some.inj, congrArg some⟩

/-- A quotient is exact. -/
theorem divide_exact {δ : Precision} {k l : Amount} {a b : ℚ} {v : Value} :
    apply δ .divide [amount k a, amount l b] = some (.value v) ↔
      b ≠ 0 ∧ Fits (a / b) ∧ v = amount k (a / b) := by
  rw [← divided_value]
  cases k <;> cases l <;> exact ⟨Option.some.inj, congrArg some⟩

/-- The number of 8.3: the real value where it is rational, and otherwise, where the precision decides,
the multiple of `10^-28` nearest to it. -/
def IsResult (δ : Precision) (op : Operator) (x y q : ℚ) : Prop :=
  (q : ℝ) = realOf op x y ∨ Irrational (realOf op x y) ∧ δ op x y ∧ q = rounded (realOf op x y)

theorem IsResult.unique {δ : Precision} {op : Operator} {x y q q' : ℚ} (h : IsResult δ op x y q)
    (h' : IsResult δ op x y q') : q = q' := by
  rcases h with h | ⟨hi, -, h⟩ <;> rcases h' with h' | ⟨hi', -, h'⟩
  · exact_mod_cast h.trans h'.symm
  · exact absurd ⟨q, h⟩ hi'
  · exact absurd ⟨q', h'⟩ hi
  · rw [h, h']

/-- In its domain, an approximate function gives the number of 8.3, or the veto beyond the limit; or it
is not decided. -/
theorem approximate_inDomain {δ : Precision} {k : Amount} {op : Operator} {x y : ℚ}
    (hz : ¬ (op = .power ∧ x = 0 ∧ y < 0)) (hd : InDomain op x y) :
    (∃ q, IsResult δ op x y q ∧ approximate δ k op x y = exact k q) ∨
      (Irrational (realOf op x y) ∧ ¬ δ op x y ∧
        approximate δ k op x y = .veto .notDecided) := by
  unfold approximate
  rw [ite_eq_right hz, ite_eq_left hd]
  split
  · rename_i h
    exact .inl ⟨_, .inl h.choose_spec, rfl⟩
  · rename_i h
    split
    · rename_i hδ
      exact .inl ⟨_, .inr ⟨h, hδ, rfl⟩, rfl⟩
    · rename_i hδ
      exact .inr ⟨h, hδ, rfl⟩

theorem approximate_zero {δ : Precision} {k : Amount} {op : Operator} {x y : ℚ}
    (hz : op = .power ∧ x = 0 ∧ y < 0) :
    approximate δ k op x y = .veto .divisionByZero := by
  unfold approximate
  rw [ite_eq_left hz]

theorem approximate_outside {δ : Precision} {k : Amount} {op : Operator} {x y : ℚ}
    (hz : ¬ (op = .power ∧ x = 0 ∧ y < 0)) (hd : ¬ InDomain op x y) :
    approximate δ k op x y = .veto .outsideDomain := by
  unfold approximate
  rw [ite_eq_right hz, ite_eq_right hd]

/-- The outcome of an approximate function is one of these five, each exactly in its case of 8.3. -/
inductive Approximates (δ : Precision) (k : Amount) (op : Operator) (x y : ℚ) : Outcome → Prop
  | value {q} : ¬ (op = .power ∧ x = 0 ∧ y < 0) → InDomain op x y → IsResult δ op x y q → Fits q →
      Approximates δ k op x y (.value (amount k q))
  | beyondExact {q} : ¬ (op = .power ∧ x = 0 ∧ y < 0) → InDomain op x y → IsResult δ op x y q →
      ¬ Fits q → Approximates δ k op x y (.veto .beyondExact)
  | divisionByZero : op = .power ∧ x = 0 ∧ y < 0 →
      Approximates δ k op x y (.veto .divisionByZero)
  | outsideDomain : ¬ (op = .power ∧ x = 0 ∧ y < 0) → ¬ InDomain op x y →
      Approximates δ k op x y (.veto .outsideDomain)
  | notDecided : ¬ (op = .power ∧ x = 0 ∧ y < 0) → InDomain op x y → Irrational (realOf op x y) →
      ¬ δ op x y → Approximates δ k op x y (.veto .notDecided)

theorem IsResult.decided {δ : Precision} {op : Operator} {x y q : ℚ} (h : IsResult δ op x y q) :
    ¬ (Irrational (realOf op x y) ∧ ¬ δ op x y) := by
  rintro ⟨hi, hn⟩
  rcases h with hq | ⟨-, hδ, -⟩
  · exact hi ⟨q, hq⟩
  · exact hn hδ

theorem Approximates.outcome {δ : Precision} {k : Amount} {op : Operator} {x y : ℚ} {o : Outcome}
    (h : Approximates δ k op x y o) : approximate δ k op x y = o := by
  cases h with
  | value hz hd hq hf =>
    rcases approximate_inDomain (k := k) (δ := δ) hz hd with ⟨q', hq', he⟩ | ⟨hi, hδ, -⟩
    · rw [he, hq'.unique hq, exact_value.mpr ⟨hf, rfl⟩]
    · exact absurd ⟨hi, hδ⟩ hq.decided
  | beyondExact hz hd hq hf =>
    rcases approximate_inDomain (k := k) (δ := δ) hz hd with ⟨q', hq', he⟩ | ⟨hi, hδ, -⟩
    · rw [he, hq'.unique hq, exact_veto.mpr ⟨hf, rfl⟩]
    · exact absurd ⟨hi, hδ⟩ hq.decided
  | divisionByZero hz => exact approximate_zero hz
  | outsideDomain hz hd => exact approximate_outside hz hd
  | notDecided hz hd hi hδ =>
    rcases approximate_inDomain (k := k) (δ := δ) hz hd with ⟨q, hq, -⟩ | ⟨-, -, he⟩
    · exact absurd ⟨hi, hδ⟩ hq.decided
    · exact he

/-- Precision (12, guarantee 9): an approximate function gives exactly the outcome of 8.3. -/
theorem approximate_spec {δ : Precision} {k : Amount} {op : Operator} {x y : ℚ} {o : Outcome} :
    approximate δ k op x y = o ↔ Approximates δ k op x y o := by
  have hall : Approximates δ k op x y (approximate δ k op x y) := by
    by_cases hz : op = .power ∧ x = 0 ∧ y < 0
    · rw [approximate_zero hz]
      exact .divisionByZero hz
    by_cases hd : InDomain op x y
    · rcases approximate_inDomain (k := k) (δ := δ) hz hd with ⟨q, hq, he⟩ | ⟨hi, hδ, he⟩
      · rw [he]
        by_cases hf : Fits q
        · rw [exact_value.mpr ⟨hf, rfl⟩]
          exact .value hz hd hq hf
        · rw [exact_veto.mpr ⟨hf, rfl⟩]
          exact .beyondExact hz hd hq hf
      · rw [he]
        exact .notDecided hz hd hi hδ
    · rw [approximate_outside hz hd]
      exact .outsideDomain hz hd
  exact ⟨fun h => h ▸ hall, Approximates.outcome⟩

/-- The value of an approximate function is the real value where that is rational. -/
theorem approximate_rational {δ : Precision} {k : Amount} {op : Operator} {x y f : ℚ} {v : Value}
    (h : approximate δ k op x y = .value v) (hf : realOf op x y = f) : v = amount k f := by
  cases approximate_spec.mp h with
  | value _ _ hq _ => rw [hq.unique (.inl hf.symm)]

/-- The value of an approximate function is the rounded real value where that is not rational. -/
theorem approximate_irrational {δ : Precision} {k : Amount} {op : Operator} {x y : ℚ} {v : Value}
    (h : approximate δ k op x y = .value v) (hf : Irrational (realOf op x y)) :
    v = amount k (rounded (realOf op x y)) := by
  cases approximate_spec.mp h with
  | value _ _ hq _ =>
    rcases hq with hq | ⟨-, -, hq⟩
    · exact absurd ⟨_, hq⟩ hf
    · rw [hq]

theorem round_nearest {g : ℝ} (hg : Irrational g) {n : ℤ} (hn : n ≠ round g) :
    |g - round g| < |g - n| := by
  have hhalf : |g - round g| < 1 / 2 := by
    refine lt_of_le_of_ne (abs_sub_round _) fun he => ?_
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp he with h | h
    · exact hg ⟨round g + 1 / 2, by push_cast; linarith⟩
    · exact hg ⟨round g - 1 / 2, by push_cast; linarith⟩
  have hfar : (1 : ℝ) ≤ |(round g : ℝ) - n| := by
    have := Int.one_le_abs (sub_ne_zero.mpr hn.symm)
    exact_mod_cast this
  have htri := abs_sub_le (round g : ℝ) g n
  have hswap := abs_sub_comm (round g : ℝ) g
  linarith

/-- A rounded real number that is not rational is nearer to it than every other multiple of `10^-28`. -/
theorem rounded_nearest {f : ℝ} (hf : Irrational f) (n : ℤ)
    (hn : (n : ℚ) / 10 ^ 28 ≠ rounded f) :
    |f - (rounded f : ℚ)| < |f - ((n : ℚ) / 10 ^ 28 : ℚ)| := by
  have hi : Irrational (f * 10 ^ 28) := by
    have := hf.mul_natCast (m := 10 ^ 28) (by norm_num)
    rwa [Nat.cast_pow, Nat.cast_ofNat] at this
  have hpos : (0 : ℝ) < 10 ^ 28 := by positivity
  have hscale : ∀ m : ℤ, |f - ((m : ℚ) / 10 ^ 28 : ℚ)| = |f * 10 ^ 28 - m| / 10 ^ 28 := by
    intro m
    rw [← abs_of_pos hpos, ← abs_div, abs_of_pos hpos]
    push_cast
    congr 1
    field_simp
  have hr : rounded f = ((round (f * 10 ^ 28) : ℤ) : ℚ) / 10 ^ 28 := rfl
  rw [hr, hscale, hscale]
  refine div_lt_div_of_pos_right (round_nearest hi ?_) hpos
  rintro rfl
  exact hn rfl

/-- With a faithful precision, only a real value near the middle of two multiples of `10^-28`, or a
tangent near a pole, is not decided. -/
theorem approximate_decided {δ : Precision} {k : Amount} {op : Operator} {x y : ℚ}
    (hδ : Faithful δ) (h : approximate δ k op x y = .veto .notDecided) :
    (∃ m : ℤ, |realOf op x y * 10 ^ 28 - (m + 1 / 2)| < 1 / 10 ^ 100) ∨
      op = .tan ∧ |Real.cos x| < 1 / 10 ^ 76 := by
  have hd : InDomain op x y ∧ ¬ δ op x y := by
    cases approximate_spec.mp h with
    | notDecided _ hd _ hu => exact ⟨hd, hu⟩
  refine or_iff_not_imp_left.mpr fun h1 => ?_
  by_cases ht : op = .tan
  · refine ⟨ht, ?_⟩
    by_contra hl
    exact hd.2 (hδ op x y hd.1 h1 fun _ => not_lt.mp hl)
  · exact absurd (hδ op x y hd.1 h1 fun h => absurd h ht) hd.2

/-- A power with a whole exponent is exact. -/
theorem power_whole {δ : Precision} {k : Amount} {x : ℚ} {n : ℤ} (hz : ¬ (x = 0 ∧ n < 0)) :
    approximate δ k .power x n = exact k (x ^ n) := by
  have hz' : ¬ (Operator.power = .power ∧ x = 0 ∧ (n : ℚ) < 0) := fun h =>
    hz ⟨h.2.1, by exact_mod_cast h.2.2⟩
  have hd : InDomain .power x n := by simp [InDomain]
  have hreal : ((x ^ n : ℚ) : ℝ) = realOf .power x n := by
    simp only [realOf, realPower, Rat.num_intCast, Rat.cast_intCast, Real.rpow_intCast]
    split
    · rename_i hx
      have hx' : (x : ℝ) < 0 := by exact_mod_cast hx
      rw [← mul_zpow, abs_of_neg hx', Rat.cast_zpow]
      congr 1
      ring
    · rw [Rat.cast_zpow]
  rcases approximate_inDomain (k := k) (δ := δ) hz' hd with ⟨q, hq, he⟩ | ⟨hi, -, -⟩
  · rw [he, hq.unique (.inl hreal)]
  · exact absurd ⟨_, hreal⟩ hi

end Lemma.Meaning
