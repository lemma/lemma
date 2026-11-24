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
    (motive_2 := fun ℓ o _ => ∀ o', Forces P σ ℓ o' → o = o')
    (motive_3 := fun es o _ => ∀ o', Finds P σ es o' → o = o')
    (motive_4 := fun i x p f o _ => ∀ f' o', Gives P σ i x p f' o' → f = f' ∧ o = o')
    (motive_5 := fun i f cs o o1 _ => ∀ o2, Refines P σ i f cs o o2 → o1 = o2)
    (motive_6 := fun i f v cs os _ => ∀ os', Checks P σ i f v cs os' → os = os')
    (motive_7 := fun es os _ => ∀ os', Walks P σ es os' → os = os')
    (motive_8 := fun β es os _ => ∀ os', Joins P σ β es os' → os = os')
    (motive_9 := fun Φ bs d o _ => ∀ o', Chooses P σ Φ bs d o' → o = o')
    generalizing o' with
  | boolean => cases h'; rfl
  | number => cases h'; rfl
  | ratio => cases h'; rfl
  | binder hv _ ih =>
    cases h' with | binder hv' hf => rw [hv] at hv'; cases hv'; exact ih _ hf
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
  | list => cases h'; rfl
  | noList _ ih =>
    cases h' with
    | noList he => exact ih he
    | map he => cases ih he
    | collect _ he _ _ => cases ih he
    | find he _ => cases ih he
    | quantifier he _ _ => cases ih he
  | map _ ih =>
    cases h' with
    | noList he => cases ih he
    | map he => cases ih he; rfl
    | collect hop _ _ _ => rcases hop with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | collect hop _ _ hs ih1 ih2 =>
    cases h' with
    | noList he => cases ih1 he
    | map _ => rcases hop with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    | collect _ he hw hs' =>
      cases ih1 he
      rw [ih2 _ hw] at hs
      exact hs.unique hs'
    | find _ _ => rcases hop with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    | quantifier _ _ _ => rcases hop with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | find _ _ ih1 ih2 =>
    cases h' with
    | noList he => cases ih1 he
    | collect hop _ _ _ => rcases hop with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    | find he hf => cases ih1 he; exact ih2 _ hf
  | quantifier _ _ hs ih1 ih2 =>
    cases h' with
    | noList he => cases ih1 he
    | collect hop _ _ _ => rcases hop with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    | quantifier he hj hs' =>
      cases ih1 he
      rw [ih2 _ hj] at hs
      exact hs.unique hs'
  | noEnd _ ih =>
    cases h' with
    | noEnd he => exact ih he
    | «end» he _ _ => cases ih he
    | empty he => cases ih he
  | «end» _ hℓ _ ih1 ih2 =>
    cases h' with
    | noEnd he => cases ih1 he
    | «end» he hℓ' hf => cases ih1 he; rw [hℓ] at hℓ'; cases hℓ'; exact ih2 _ hf
    | empty he => cases ih1 he; simp at hℓ
  | empty _ ih =>
    cases h' with
    | noEnd he => cases ih he
    | «end» he hℓ _ => cases ih he; simp at hℓ
    | empty _ => rfl
  | ready => rename_i o' hf; cases hf; rfl
  | term _ ih => rename_i o' hf; cases hf with | term he => exact ih he
  | nowhere => rename_i o' hf; cases hf; rfl
  | here _ _ ih1 ih2 =>
    rename_i o' hf
    cases hf with
    | here _ hℓ => exact ih2 _ hℓ
    | later he _ => have := ih1 he; simp at this
    | stops he => cases ih1 he
  | later _ _ ih1 ih2 =>
    rename_i o' hf
    cases hf with
    | here he _ => have := ih1 he; simp at this
    | later _ hr => exact ih2 _ hr
    | stops he => cases ih1 he
  | stops _ ih =>
    rename_i o' hf
    cases hf with
    | here he _ => cases ih he
    | later he _ => cases ih he
    | stops he => cases ih he; rfl
  | argument ha _ ih =>
    rename_i f' o' hg
    cases hg with
    | argument ha' he => rw [ha] at ha'; cases ha'; exact ⟨rfl, ih he⟩
    | request hn _ => rw [ha] at hn; cases hn
    | rows hn _ _ => rw [ha] at hn; cases hn
    | default hn _ _ _ => rw [ha] at hn; cases hn
    | noElements hn _ _ _ => rw [ha] at hn; cases hn
    | nothing hn _ _ _ => rw [ha] at hn; cases hn
  | request hn hv =>
    rename_i f' o' hg
    cases hg with
    | argument ha _ => rw [hn] at ha; cases ha
    | request _ hv' => rw [hv] at hv'; cases hv'; exact ⟨rfl, rfl⟩
    | rows _ hv' _ => rw [hv] at hv'; cases hv'
    | default _ hv' _ _ => rw [hv] at hv'; cases hv'
    | noElements _ hv' _ _ => rw [hv] at hv'; cases hv'
    | nothing _ hv' _ _ => rw [hv] at hv'; cases hv'
  | rows hn hv hr =>
    rename_i f' o' hg
    cases hg with
    | argument ha _ => rw [hn] at ha; cases ha
    | request _ hv' => rw [hv] at hv'; cases hv'
    | rows _ hv' hr' =>
      rw [hv] at hv'; cases hv'; rw [hr] at hr'; cases hr'
      exact ⟨rfl, rfl⟩
    | default _ hv' _ _ => rw [hv] at hv'; cases hv'
    | noElements _ hv' _ _ => rw [hv] at hv'; cases hv'
    | nothing _ hv' _ _ => rw [hv] at hv'; cases hv'
  | default hn hv hd _ ih =>
    rename_i f' o' hg
    cases hg with
    | argument ha _ => rw [hn] at ha; cases ha
    | request _ hv' => rw [hv] at hv'; cases hv'
    | rows _ hv' _ => rw [hv] at hv'; cases hv'
    | default _ _ hd' he => rw [hd] at hd'; cases hd'; exact ⟨rfl, ih he⟩
    | noElements _ _ hd' _ => rw [hd] at hd'; cases hd'
    | nothing _ _ hd' _ => rw [hd] at hd'; cases hd'
  | noElements hn hv hd hl =>
    rename_i f' o' hg
    cases hg with
    | argument ha _ => rw [hn] at ha; cases ha
    | request _ hv' => rw [hv] at hv'; cases hv'
    | rows _ hv' _ => rw [hv] at hv'; cases hv'
    | default _ _ hd' _ => rw [hd] at hd'; cases hd'
    | noElements _ _ _ _ => exact ⟨rfl, rfl⟩
    | nothing _ _ _ hl' => rw [hl] at hl'; cases hl'
  | nothing hn hv hd hl =>
    rename_i f' o' hg
    cases hg with
    | argument ha _ => rw [hn] at ha; cases ha
    | request _ hv' => rw [hv] at hv'; cases hv'
    | rows _ hv' _ => rw [hv] at hv'; cases hv'
    | default _ _ hd' _ => rw [hd] at hd'; cases hd'
    | noElements _ _ _ hl' => rw [hl] at hl'; cases hl'
    | nothing _ _ _ _ => exact ⟨rfl, rfl⟩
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
  | ended => rename_i os' hw; cases hw; rfl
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

/-- A key of a pair is an amount of the kind. -/
def Keyed (kind : Amount) (x : Value × Thunk) : Prop := ∃ q, x.1 = amount kind q

/-- The first of two pairs does not come after the second. -/
def Ordered (kind : Amount) (descending : Bool) (x y : Value × Thunk) : Prop :=
  ∀ a b, x.1 = amount kind a → y.1 = amount kind b → Before descending a b

theorem amount_injective {kind : Amount} {a b : ℚ} (h : amount kind a = amount kind b) :
    a = b := by
  cases kind <;> simpa [amount] using h

theorem order_amount {kind : Amount} {a b : ℚ} :
    order (amount kind a) (amount kind b) = some (compare a b) := by
  cases kind <;> rfl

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

theorem insert_ordered {kind : Amount} {descending : Bool} {x : Value × Thunk}
    (hx : Keyed kind x) : ∀ {ys : List (Value × Thunk)}, (∀ y ∈ ys, Keyed kind y) →
    ys.Pairwise (Ordered kind descending) →
    (insert descending x ys).Pairwise (Ordered kind descending)
  | [], _, _ => by simp [insert]
  | y :: ys, hn, hs => by
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hn y (by simp)
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hs
    unfold insert
    rw [ha, hb, order_amount]
    by_cases h : compare a b = (if descending then .gt else .lt)
    · rw [ite_eq_left (by rw [h])]
      refine List.pairwise_cons.mpr ⟨fun z hz a' c ha' hc => ?_, hs⟩
      rw [ha] at ha'
      obtain rfl := amount_injective ha'
      rcases List.mem_cons.mp hz with rfl | hz
      · rw [hb] at hc
        obtain rfl := amount_injective hc
        exact order_before.1 h
      · exact (order_before.1 h).trans (h1 z hz b c hb hc)
    · rw [ite_eq_right fun h' => h (Option.some.inj h')]
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_,
        insert_ordered ⟨a, ha⟩ (fun z hz => hn z (by simp [hz])) h2⟩
      rcases List.mem_cons.mp ((insert_perm descending x ys).mem_iff.mp hz) with rfl | hz
      · intro b' a' hb' ha'
        rw [hb] at hb'
        rw [ha] at ha'
        obtain rfl := amount_injective hb'
        obtain rfl := amount_injective ha'
        exact order_before.2 h
      · exact h1 z hz

/-- Values of which every two have an order are amounts of one kind. -/
theorem one_kind : ∀ {keys : List Value}, (¬ ∃ a ∈ keys, ∃ b ∈ keys, order a b = none) →
    ∃ kind, ∀ k ∈ keys, ∃ q, k = amount kind q
  | [], _ => ⟨.number, by simp⟩
  | k :: keys, h => by
    have hall : ∀ a ∈ k :: keys, order k a ≠ none :=
      fun a ha hn => h ⟨k, by simp, a, ha, hn⟩
    have hself := hall k (by simp)
    cases k with
    | number q =>
      refine ⟨.number, fun a ha => ?_⟩
      have := hall a ha
      cases a with
      | number q' => exact ⟨q', rfl⟩
      | _ => exact absurd rfl this
    | ratio q =>
      refine ⟨.ratio, fun a ha => ?_⟩
      have := hall a ha
      cases a with
      | ratio q' => exact ⟨q', rfl⟩
      | _ => exact absurd rfl this
    | _ => exact absurd rfl hself

/-- A sort has the same elements, in the order of their keys. -/
theorem sorted_spec {descending : Bool} {ls ls' : List Thunk} {keys : List Value}
    (hl : keys.length = ls.length)
    (h : sorted descending ls keys = .value (.list ls')) : ls'.Perm ls ∧
      ∃ (kind : Amount) (xs : List (Value × Thunk)), xs.Perm (keys.zip ls) ∧ xs.map (·.2) = ls' ∧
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

end Lemma.Meaning
