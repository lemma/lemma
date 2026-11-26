import Proofs.MeaningSources

/-! Stability (`CORE.md` 12, 6): more data never changes what is determined.

The proof is by induction on the derivation under the smaller request. Under the larger one a site has
the same rule, and what both read is in order. -/

namespace Lemma.Meaning

namespace MeaningStability

/-! ## The order of outcomes -/

/-- An outcome with more data: a value is the same, and a veto is one. -/
def Le (o o' : Outcome) : Prop := (∀ v, o = .value v → o' = .value v) ∧ (o.IsVeto → o'.IsVeto)

theorem Le.refl (o : Outcome) : Le o o := ⟨fun _ h => h, fun h => h⟩

theorem Le.waits {N : Waits} {o' : Outcome} : Le (.waits N) o' :=
  ⟨fun _ h => (by cases h), fun ⟨_, h⟩ => (by cases h)⟩

theorem Le.value {v : Value} {o' : Outcome} (h : Le (.value v) o') : o' = .value v := h.1 _ rfl

theorem Le.veto {m : Cause} {o' : Outcome} (h : Le (.veto m) o') : ∃ m', o' = .veto m' :=
  h.2 ⟨_, rfl⟩

/-- Below a value, there is a value or a wait. -/
theorem le_noValue {o o' : Outcome} {v : Value} (hn : o.NoValue) (h : Le o (.value v)) : Le o o' := by
  cases o with
  | value w => exact absurd rfl (hn w)
  | veto m =>
    obtain ⟨_, h⟩ := h.veto
    cases h
  | waits N => exact Le.waits

theorem value_notVeto {v : Value} : ¬ (Outcome.value v).IsVeto := by
  rintro ⟨_, h⟩
  cases h

theorem value_absurd {v : Value} (h : (Outcome.value v).NoValue) : False := h v rfl

/-! ## Reads in order -/

/-- The outcomes of walks up to the first veto, under two requests: where the larger one stops, the
other may go on. -/
inductive Runs : List Outcome → List Outcome → Prop
  | nil : Runs [] []
  | veto {o o' os os'} : o'.IsVeto → Le o o' → Runs (o :: os) (o' :: os')
  | cons {o o' os os'} : Le o o' → Runs os os' → Runs (o :: os) (o' :: os')

theorem Runs.hasVeto {os os' : List Outcome} (h : Runs os os') {m : Cause}
    (hm : Outcome.veto m ∈ os) : ∃ m', Outcome.veto m' ∈ os' := by
  induction h with
  | nil => simp at hm
  | veto hv _ => obtain ⟨m', rfl⟩ := hv; exact ⟨m', by simp⟩
  | cons hl _ ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · obtain ⟨m', rfl⟩ := hl.veto; exact ⟨m', by simp⟩
    · obtain ⟨m', h⟩ := ih hm; exact ⟨m', List.mem_cons_of_mem _ h⟩

theorem Runs.values {os os' : List Outcome} (h : Runs os os') (hv : ∀ o ∈ os, ∃ v, o = .value v) :
    os' = os := by
  induction h with
  | nil => rfl
  | veto hm hl =>
    obtain ⟨v, rfl⟩ := hv _ List.mem_cons_self
    rw [hl.value] at hm; exact absurd hm value_notVeto
  | cons hl _ ih =>
    obtain ⟨v, rfl⟩ := hv _ List.mem_cons_self
    rw [hl.value, ih fun o ho => hv o (List.mem_cons_of_mem _ ho)]

theorem values_inj {vs vs' : List Value} (h : vs.map Outcome.value = vs'.map Outcome.value) :
    vs = vs' :=
  (List.map_inj_right fun _ _ e => Outcome.value.inj e).mp h

theorem strict_mono {f : List Value → Option Outcome} {os os' : List Outcome} {o o' : Outcome}
    (hl : Runs os os') (h : Strict f os o) (h' : Strict f os' o') : Le o o' := by
  cases h with
  | waits _ _ => exact Le.waits
  | stop hm =>
    obtain ⟨m', hm'⟩ := hl.hasVeto (List.mem_of_getLast? hm)
    refine ⟨fun _ h => (by cases h), fun _ => ?_⟩
    cases h' with
    | stop _ => exact ⟨_, rfl⟩
    | waits hn _ => exact absurd hm' (hn _)
    | value _ =>
      obtain ⟨_, _, h⟩ := List.mem_map.mp hm'
      cases h
  | @value vs _ hf =>
    have hv : ∀ o ∈ vs.map Outcome.value, ∃ v, o = .value v := by
      intro o ho
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp ho
      exact ⟨w, rfl⟩
    obtain rfl := hl.values hv
    generalize hos : vs.map Outcome.value = os at h' hv
    cases h' with
    | stop hm =>
      obtain ⟨_, h⟩ := hv _ (List.mem_of_getLast? hm)
      cases h
    | waits _ he =>
      obtain ⟨N, hN⟩ := he
      obtain ⟨_, h⟩ := hv _ hN
      cases h
    | value hf' =>
      obtain rfl := values_inj hos
      rw [hf] at hf'
      cases hf'
      exact Le.refl _

/-- Where two lists of reads have the same site, their outcomes are in order. -/
def Rel (rs rs' : List Read) : Prop := ∀ r ∈ rs, ∀ r' ∈ rs', r.site = r'.site →
  Le r.outcome r'.outcome

theorem Rel.head {s : Site} {o o' : Outcome} {rs rs' : List Read}
    (h : Rel (⟨s, o⟩ :: rs) (⟨s, o'⟩ :: rs')) : Le o o' :=
  h _ List.mem_cons_self _ List.mem_cons_self rfl

theorem Rel.tail {r r' : Read} {rs rs' : List Read} (h : Rel (r :: rs) (r' :: rs')) : Rel rs rs' :=
  fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)

theorem Rel.parts {l₁ l₂ l₁' l₂' : List Read} (h : Rel (l₁ ++ l₂) (l₁' ++ l₂')) :
    Rel l₁ l₁' ∧ Rel l₂ l₂' :=
  ⟨fun x hx y hy => h x (List.mem_append_left _ hx) y (List.mem_append_left _ hy),
    fun x hx y hy => h x (List.mem_append_right _ hx) y (List.mem_append_right _ hy)⟩

theorem walk_runs {ss : List Site} {rs : List Read} (h : Walk Outcome.IsVeto ss rs) :
    ∀ {rs'}, Walk Outcome.IsVeto ss rs' → Rel rs rs' → Runs (outcomes rs) (outcomes rs') := by
  induction h with
  | done => intro rs' h' _; cases h'; exact .nil
  | stop hs =>
    intro rs' h' hr
    cases h' with
    | stop hs' => exact .veto hs' hr.head
    | go hs' _ => exact absurd (hr.head.2 hs) hs'
  | go hs _ ih =>
    intro rs' h' hr
    cases h' with
    | stop hs' => exact .veto hs' hr.head
    | go hs' hw => exact .cons hr.head (ih hw hr.tail)

theorem strictly_mono {ss : List Site} {f : List Value → Option Outcome} {o o' : Outcome}
    {rs rs' : List Read} (h : Strictly ss f o rs) (h' : Strictly ss f o' rs') (hr : Rel rs rs') :
    Le o o' := by
  cases h with
  | mk hw hs =>
    cases h' with
    | mk hw' hs' => exact strict_mono (walk_runs hw hw' hr) hs hs'

/-- The outcomes of walks up to the first value that absorbs, under two requests. -/
inductive Joining (β : Bool) : List Outcome → List Outcome → Prop
  | nil : Joining β [] []
  | absorb {o os os'} : Le o (.value (.boolean β)) → Joining β (o :: os) (.value (.boolean β) :: os')
  | cons {o o' os os'} : Le o o' → Joining β os os' → Joining β (o :: os) (o' :: os')

theorem walk_joining {β : Bool} {ss : List Site} {rs : List Read}
    (h : Walk (· = .value (.boolean β)) ss rs) :
    ∀ {rs'}, Walk (· = .value (.boolean β)) ss rs' → Rel rs rs' →
      Joining β (outcomes rs) (outcomes rs') := by
  induction h with
  | done => intro rs' h' _; cases h'; exact .nil
  | stop hs =>
    intro rs' h' hr
    cases h' with
    | stop hs' => subst hs'; exact .absorb hr.head
    | go hs' _ => subst hs; exact absurd hr.head.value hs'
  | go hs _ ih =>
    intro rs' h' hr
    cases h' with
    | stop hs' => subst hs'; exact .absorb hr.head
    | go hs' hw => exact .cons hr.head (ih hw hr.tail)

theorem Joining.absorbs {β : Bool} {os os' : List Outcome} (h : Joining β os os')
    (hm : Outcome.value (.boolean β) ∈ os) : Outcome.value (.boolean β) ∈ os' := by
  induction h with
  | nil => simp at hm
  | absorb _ => simp
  | cons hl _ ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [hl.value]
      simp
    · exact List.mem_cons_of_mem _ (ih hm)

/-- Where nothing absorbs or waits, nothing does with more data, and a veto stays one. -/
theorem Joining.determined {β : Bool} {os os' : List Outcome} (h : Joining β os os')
    (hb : .value (.boolean β) ∉ os) (hn : ∀ N, .waits N ∉ os) :
    (∀ m, Outcome.veto m ∈ os → ∃ m', Outcome.veto m' ∈ os') ∧ .value (.boolean β) ∉ os' ∧
      ∀ N, .waits N ∉ os' := by
  induction h with
  | nil => simp
  | @absorb o os os' hl =>
    cases o with
    | value v =>
      cases hl.value
      exact absurd List.mem_cons_self hb
    | veto m =>
      obtain ⟨_, h⟩ := hl.veto
      cases h
    | waits N => exact absurd List.mem_cons_self (hn N)
  | @cons o o' os os' hl _ ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih (fun h => hb (List.mem_cons_of_mem _ h))
      fun N h => hn N (List.mem_cons_of_mem _ h)
    cases o with
    | value v =>
      obtain rfl := hl.value
      refine ⟨fun m hm => ?_, fun h => ?_, fun N h => ?_⟩
      · rcases List.mem_cons.mp hm with h | hm
        · cases h
        · obtain ⟨m', h⟩ := h₁ m hm
          exact ⟨m', List.mem_cons_of_mem _ h⟩
      · rcases List.mem_cons.mp h with h | h
        · exact hb (h ▸ List.mem_cons_self)
        · exact h₂ h
      · rcases List.mem_cons.mp h with h | h
        · cases h
        · exact h₃ N h
    | veto m =>
      obtain ⟨m', rfl⟩ := hl.veto
      refine ⟨fun _ _ => ⟨m', List.mem_cons_self⟩, fun h => ?_, fun N h => ?_⟩
      · rcases List.mem_cons.mp h with h | h
        · cases h
        · exact h₂ h
      · rcases List.mem_cons.mp h with h | h
        · cases h
        · exact h₃ N h
    | waits N => exact absurd List.mem_cons_self (hn N)

theorem Joining.values {β : Bool} {os os' : List Outcome} (h : Joining β os os')
    (hv : ∀ o ∈ os, o = .value (.boolean !β)) : os' = os := by
  induction h with
  | nil => rfl
  | absorb hl =>
    obtain rfl := hv _ List.mem_cons_self
    have e := hl.value
    simp at e
  | cons hl _ ih =>
    obtain rfl := hv _ List.mem_cons_self
    rw [hl.value, ih fun o ho => hv o (List.mem_cons_of_mem _ ho)]

theorem junction_mono {β : Bool} {os os' : List Outcome} {o o' : Outcome} (hl : Joining β os os')
    (h : Junction β os o) (h' : Junction β os' o') : Le o o' := by
  have ne : Outcome.value (.boolean !β) ≠ .value (.boolean β) := by simp
  cases h with
  | absorbed ha =>
    have m := hl.absorbs ha
    cases h' with
    | absorbed _ => exact Le.refl _
    | waits hn _ => exact absurd m hn
    | veto hn _ _ _ => exact absurd m hn
    | all hall => exact absurd (hall _ m).symm ne
  | waits _ _ => exact Le.waits
  | veto hn hw e _ =>
    obtain ⟨h₁, h₂, h₃⟩ := hl.determined hn hw
    obtain ⟨m', hm'⟩ := h₁ _ (by rw [e]; exact List.mem_append_right _ List.mem_cons_self)
    refine ⟨fun _ h => (by cases h), fun _ => ?_⟩
    cases h' with
    | absorbed ha => exact absurd ha h₂
    | waits _ he =>
      obtain ⟨N, hN⟩ := he
      exact absurd hN (h₃ N)
    | veto _ _ _ _ => exact ⟨_, rfl⟩
    | all hall => cases hall _ hm'
  | all hall =>
    obtain rfl := hl.values hall
    cases h' with
    | absorbed ha => exact absurd (hall _ ha).symm ne
    | waits _ he =>
      obtain ⟨N, hN⟩ := he
      cases hall _ hN
    | veto _ _ e _ => cases hall _ (by rw [e]; exact List.mem_append_right _ List.mem_cons_self)
    | all _ => exact Le.refl _

theorem joined_mono {β : Bool} {ss : List Site} {o o' : Outcome} {rs rs' : List Read}
    (h : Joined β ss o rs) (h' : Joined β ss o' rs') (hr : Rel rs rs') : Le o o' := by
  cases h with
  | mk hw _ hs =>
    cases h' with
    | mk hw' _ hs' => exact junction_mono (walk_joining hw hw' hr) hs hs'

theorem headed_mono {s : Site} {rest rest' : Value → Outcome → List Read → Prop} {o o' : Outcome}
    {rs rs' : List Read} (h : Headed s rest o rs) (h' : Headed s rest' o' rs') (hr : Rel rs rs')
    (hm : ∀ v o o' rs rs', rest v o rs → rest' v o' rs' → Rel rs rs' → Le o o') : Le o o' := by
  cases h with
  | value ho =>
    cases h' with
    | value ho' => have := hr.head.value; cases this; exact hm _ _ _ _ _ ho ho' hr.tail
    | without hn => have := hr.head.value; subst this; exact (value_absurd hn).elim
  | without hn =>
    cases h' with
    | value ho' => exact le_noValue (o' := o') hn hr.head
    | without _ => exact hr.head

variable {P : Program} {σ σ' : Request}

theorem chosen_mono {last : Outcome → List Read → Prop} {cs : List (Site × Site)}
    (hm : ∀ o o' rs rs', last o rs → last o' rs' → Rel rs rs' → Le o o') {o : Outcome}
    {rs : List Read} (h : Chosen last cs o rs) :
    ∀ {o' rs'}, Chosen last cs o' rs' → Rel rs rs' → Le o o' := by
  induction h with
  | last hl => intro o' rs' h' hr; cases h' with | last hl' => exact hm _ _ _ _ hl hl' hr
  | yes =>
    intro o' rs' h' hr
    cases h' with
    | yes => exact hr.tail.head
    | no _ => have := hr.head.value; cases this
    | stops hn => have := hr.head.value; subst this; exact (value_absurd hn).elim
  | no _ ih =>
    intro o' rs' h' hr
    cases h' with
    | yes => have := hr.head.value; cases this
    | no hc => exact ih hc hr.tail
    | stops hn => have := hr.head.value; subst this; exact (value_absurd hn).elim
  | stops hn =>
    intro o' rs' h' hr
    cases h' with
    | yes => exact le_noValue (o' := o') hn hr.head
    | no _ => exact le_noValue (o' := o') hn hr.head
    | stops _ => exact hr.head

theorem forced_mono {ℓ : Thunk} {o o' : Outcome} {rs rs' : List Read} (h : Forced ℓ o rs)
    (h' : Forced ℓ o' rs') (hr : Rel rs rs') : Le o o' := by
  cases h with
  | ready => cases h'; exact Le.refl _
  | term => cases h'; exact hr.head

theorem forced_all_runs {ℓs : List Thunk} {os : List Outcome} {rs : List Read}
    (h : ForcedAll ℓs os rs) :
    ∀ {os' rs'}, ForcedAll ℓs os' rs' → Rel rs rs' → Runs os os' := by
  induction h with
  | done => intro os' rs' h' _; cases h'; exact .nil
  | stop hf =>
    intro os' rs' h' hr
    cases h' with
    | stop hf' => exact .veto ⟨_, rfl⟩ (forced_mono hf hf' hr)
    | go hn hf' _ =>
      have hl := forced_mono hf hf' fun x hx y hy => hr x hx y (List.mem_append_left _ hy)
      exact absurd (hl.2 ⟨_, rfl⟩) hn
  | go _ hf _ ih =>
    intro os' rs' h' hr
    cases h' with
    | stop hf' =>
      exact .veto ⟨_, rfl⟩
        (forced_mono hf hf' fun x hx y hy => hr x (List.mem_append_left _ hx) y hy)
    | go _ hf' ha => exact .cons (forced_mono hf hf' hr.parts.1) (ih ha hr.parts.2)

/-- A strict operator that gives nothing of values reads an outcome without a value. -/
theorem unread_noValue {os : List Outcome} {o : Outcome} (h : Strict (fun _ => none) os o) :
    ∃ a ∈ os, a.NoValue := by
  cases h with
  | stop hm => exact ⟨_, List.mem_of_getLast? hm, fun v e => by cases e⟩
  | waits _ hw =>
    obtain ⟨N, m⟩ := hw
    exact ⟨_, m, fun v e => by cases e⟩
  | value e => cases e

theorem sized_mono {F : Nat} {W : List (Nat × Thunk)} {us : List Nat}
    {f : (Nat → Except Cause ℚ) → Option Outcome} {o o' : Outcome} {rs rs' : List Read}
    (h : Sized P F W us f o rs) (h' : Sized P F W us f o' rs') (hr : Rel rs rs') : Le o o' := by
  have values : ∀ ws : List Instance,
      ∀ a ∈ ws.map fun w => Outcome.value (.instance w), ∃ v, a = .value v := by
    intro ws a m
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp m
    exact ⟨_, rfl⟩
  cases h with
  | unowned hℓ hf hs =>
    cases h' with
    | unowned hℓ' hf' hs' =>
      cases hℓ.symm.trans hℓ'
      exact strict_mono (forced_all_runs hf hf' hr) hs hs'
    | scales hℓ' hf' _ _ =>
      cases hℓ.symm.trans hℓ'
      have hl := forced_all_runs hf hf' fun x hx y hy => hr x hx y (List.mem_append_left _ hy)
      cases hs with
      | waits _ _ => exact Le.waits
      | stop hm =>
        obtain ⟨_, hm'⟩ := hl.hasVeto (List.mem_of_getLast? hm)
        obtain ⟨_, e⟩ := values _ _ hm'
        cases e
      | value e => cases e
  | scales hℓ hf ht hs =>
    cases h' with
    | unowned hℓ' hf' hs' =>
      cases hℓ.symm.trans hℓ'
      have hl := forced_all_runs hf hf' fun x hx y hy => hr x (List.mem_append_left _ hx) y hy
      rw [hl.values (values _)] at hs'
      obtain ⟨a, m, hn⟩ := unread_noValue hs'
      obtain ⟨v, rfl⟩ := values _ a m
      exact (value_absurd hn).elim
    | scales hℓ' hf' ht' hs' =>
      cases hℓ.symm.trans hℓ'
      have hl := forced_all_runs hf hf' hr.parts.1
      obtain rfl := (List.map_inj_right fun a b hab =>
        Value.instance.inj (Outcome.value.inj hab)).mp (hl.values (values _))
      cases ht.symm.trans ht'
      exact strictly_mono hs hs' hr.parts.2

theorem check_mono {f : Nat → Outcome} {m : Nat} {o o' : Outcome} (h : Le o o') :
    Le (check f m o) (check f m o') := by
  cases o with
  | value v => rw [h.value]; exact Le.refl _
  | veto c => obtain ⟨c', rfl⟩ := h.veto; exact h
  | waits N => exact Le.waits

theorem checked_runs {i : Instance} {f : Nat → Outcome} {v : Value} {cs : List Predicate}
    {os : List Outcome} {rs : List Read} (h : Checked i f v cs os rs) :
    ∀ {os' rs'}, Checked i f v cs os' rs' → Rel rs rs' → Runs os os' := by
  induction h with
  | done => intro os' rs' h' _; cases h'; exact .nil
  | stop hs =>
    intro os' rs' h' hr
    cases h' with
    | stop hs' => exact .veto hs' (check_mono hr.head)
    | go hs' _ => exact absurd ((check_mono hr.head).2 hs) hs'
  | go hs _ ih =>
    intro os' rs' h' hr
    cases h' with
    | stop hs' => exact .veto hs' (check_mono hr.head)
    | go _ hc => exact .cons (check_mono hr.head) (ih hc hr.tail)

theorem refined_mono {i : Instance} {f : Nat → Outcome} {cs : List Predicate} {v : Value}
    {o o' : Outcome} {rs rs' : List Read} (h : Refined i f cs v o rs)
    (h' : Refined i f cs v o' rs') (hr : Rel rs rs') : Le o o' := by
  cases h with
  | mk hc hs =>
    cases h' with
    | mk hc' hs' => exact strict_mono (checked_runs hc hc' hr) hs hs'

theorem probe_mono {o o' : Outcome} (h : Le o o') : Le (probe o) (probe o') := by
  cases o with
  | value v => rw [h.value]; exact Le.refl _
  | veto c => obtain ⟨c', rfl⟩ := h.veto; exact Le.refl _
  | waits N => exact Le.waits

theorem each_mono {Φ : Frame} {b : Term} {ls : List Thunk} {op : ListOperator} {o o' : Outcome}
    {rs rs' : List Read} (h : Each' P Φ b ls op o rs) (h' : Each' P Φ b ls op o' rs')
    (hr : Rel rs rs') : Le o o' := by
  cases h with
  | map =>
    cases h' with
    | map => exact Le.refl _
    | collect hop _ => rcases hop with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | h <;> cases h
  | collect hop hs =>
    cases h' with
    | collect _ hs' => exact strictly_mono hs hs' hr
    | _ => rcases hop with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | h <;> cases h
  | find hc =>
    cases h' with
    | find hc' =>
      refine chosen_mono ?_ hc hc' hr
      rintro _ _ _ _ ⟨rfl, _⟩ ⟨rfl, _⟩ _; exact Le.refl _
    | collect hop _ => rcases hop with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | h <;> cases h
  | quantifier hj =>
    cases h' with
    | quantifier hj' => exact joined_mono hj hj' hr
    | collect hop _ => rcases hop with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | h <;> cases h

theorem provides_mono (hi : σ'.instant = σ.instant) {i : Instance} {p : Parameter} {o o' : Outcome}
    {rs rs' : List Read} (hk : σ' (keyOf i p) = σ (keyOf i p)) (h : Provides P σ i p o rs)
    (h' : Provides P σ' i p o' rs') (hr : Rel rs rs') : Le o o' := by
  unfold keyOf at hk
  cases h with
  | plain hg hm hu ho =>
    cases h' with
    | plain hg' _ _ ho' =>
      rw [hk, hg] at hg'; cases hg'
      rw [hi, ho] at ho'; cases ho'
      exact Le.refl _
    | measures _ _ hm' _ => rw [hm] at hm'; cases hm'
    | rows hg' _ _ => rw [hk, hg] at hg'; cases hg'; simp [givenOut] at ho
    | invalid hg' => rw [hk, hg] at hg'; cases hg'; simp [givenOut] at ho
    | noElements hg' _ => rw [hk, hg] at hg'; cases hg'
    | nothing hg' _ => rw [hk, hg] at hg'; cases hg'
  | measures hg ht hm ho =>
    cases h' with
    | plain _ hm' _ _ => rw [hm] at hm'; cases hm'
    | measures hg' _ hm' ho' =>
      rw [hk, hg] at hg'; cases hg'; rw [hm] at hm'; cases hm'
      rw [hi] at ho'
      exact sized_mono ho ho' hr
    | rows _ _ hm' => rw [hm] at hm'; cases hm'
    | invalid hg' => rw [hk, hg] at hg'; cases hg'; exact ht.elim
    | noElements hg' _ => rw [hk, hg] at hg'; cases hg'
    | nothing hg' _ => rw [hk, hg] at hg'; cases hg'
  | rows hg hd hm =>
    cases h' with
    | plain hg' _ _ ho' => rw [hk, hg] at hg'; cases hg'; simp [givenOut] at ho'
    | measures _ _ hm' _ => rw [hm] at hm'; cases hm'
    | rows hg' hd' _ => rw [hk, hg] at hg'; cases hg'; rw [hd] at hd'; cases hd'; exact Le.refl _
    | invalid hg' => rw [hk, hg] at hg'; cases hg'
    | noElements hg' _ => rw [hk, hg] at hg'; cases hg'
    | nothing hg' _ => rw [hk, hg] at hg'; cases hg'
  | invalid _ => exact Le.waits
  | noElements hg hl =>
    cases h' with
    | noElements _ _ => exact Le.refl _
    | nothing _ hl' => rw [hl] at hl'; cases hl'
    | plain hg' => rw [hk, hg] at hg'; cases hg'
    | measures hg' => rw [hk, hg] at hg'; cases hg'
    | rows hg' => rw [hk, hg] at hg'; cases hg'
    | invalid hg' => rw [hk, hg] at hg'; cases hg'
  | nothing _ _ => exact Le.waits

theorem gives_mono {i : Instance} {x : Nat} {p : Parameter} {f f' : Nat → Outcome} {o o' : Outcome}
    {rs rs' : List Read} (hk : i.argument x = none → σ' (keyOf i p) = σ (keyOf i p))
    (h : Gives' σ i x p f o rs) (h' : Gives' σ' i x p f' o' rs') :
    f' = f ∧ (Rel rs rs' → Le o o') := by
  unfold keyOf at hk
  cases h with
  | argument ha =>
    cases h' with
    | argument ha' => rw [ha] at ha'; cases ha'; exact ⟨rfl, fun hr => hr.head⟩
    | request ha' => rw [ha] at ha'; cases ha'
    | default ha' => rw [ha] at ha'; cases ha'
    | nothing ha' => rw [ha] at ha'; cases ha'
  | request ha hg =>
    cases h' with
    | argument ha' => rw [ha] at ha'; cases ha'
    | request _ _ => exact ⟨rfl, fun hr => hr.head⟩
    | default _ hg' => rw [hk ha, hg] at hg'; cases hg'
    | nothing _ hg' => rw [hk ha, hg] at hg'; cases hg'
  | default ha hg hd =>
    cases h' with
    | argument ha' => rw [ha] at ha'; cases ha'
    | request _ hg' => rw [hk ha, hg] at hg'; cases hg'
    | default _ _ hd' => rw [hd] at hd'; cases hd'; exact ⟨rfl, fun hr => hr.head⟩
    | nothing _ _ hd' => rw [hd] at hd'; cases hd'
  | nothing ha hg hd =>
    cases h' with
    | argument ha' => rw [ha] at ha'; cases ha'
    | request _ hg' => rw [hk ha, hg] at hg'; cases hg'
    | default _ _ hd' => rw [hd] at hd'; cases hd'
    | nothing _ _ _ => exact ⟨rfl, fun hr => hr.head⟩

/-- If the site is a parameter that nothing binds, both requests give the same at its key. -/
def SameRead (P : Program) (σ σ' : Request) (s : Site) : Prop := ∀ i x D p, s = .parameter i x →
  P.definitionOf i = some D → D.parameters[x]? = some p → i.argument x = none →
  σ' (keyOf i p) = σ (keyOf i p)

/-- Where the requests give the same, the rules of a site are in order when what they read is. -/
theorem rule_mono (hi : σ'.instant = σ.instant) {s : Site} {o o' : Outcome} {rs rs' : List Read}
    (hg : SameGiven P σ σ' s) (hf : SameRead P σ σ' s) (h : Rule P σ s o rs) (h' : Rule P σ' s o' rs')
    (hr : Rel rs rs') : Le o o' := by
  cases h with
  | boolean => cases h'; exact Le.refl _
  | number => cases h'; exact Le.refl _
  | ratio => cases h'; exact Le.refl _
  | text => cases h'; exact Le.refl _
  | date => cases h'; rw [hi]; exact Le.refl _
  | time => cases h'; rw [hi]; exact Le.refl _
  | instant => cases h'; rw [hi]; exact Le.refl _
  | self e => cases h' with | self e' => rw [e] at e'; cases e'; exact Le.refl _
  | apply => cases h'; exact Le.refl _
  | list => cases h'; exact Le.refl _
  | veto => cases h'; exact Le.refl _
  | binder e hc =>
    cases h' with
    | binder e' hc' =>
      rw [e] at e'; cases e'
      exact forced_mono hc hc' hr
  | read e => cases h' with | read e' => rw [e] at e'; cases e'; exact hr.head
  | result e hD hq =>
    cases h' with
    | result e' hD' hq' =>
      rw [e] at e'; cases e'
      rw [hD] at hD'; cases hD'
      rw [hq] at hq'; cases hq'
      exact hr.head
  | implicit e =>
    cases h' with
    | implicit e' => rw [e] at e'; cases e'; exact hr.head
    | rootBinding e' _ => rw [e] at e'; cases e'
  | rootBinding e ht =>
    cases h' with
    | implicit e' => rw [e] at e'; cases e'
    | rootBinding _ ht' => rw [ht] at ht'; cases ht'; exact hr.head
  | parameter hD hp hv hn =>
    cases h' with
    | parameter hD' hp' hv' _ =>
      rw [hD] at hD'; cases hD'; rw [hp] at hp'; cases hp'
      exact (gives_mono (hf _ _ _ _ rfl hD hp) hv hv').2 hr
    | refined hD' hp' hv' hne hrf =>
      rw [hD] at hD'; cases hD'; rw [hp] at hp'; cases hp'
      have hl := (gives_mono (hf _ _ _ _ rfl hD hp) hv hv').2
        (fun a ha b hb => hr a ha b (List.mem_append_left _ hb))
      rcases hn with hn | hn
      · exact le_noValue (o' := o') hn hl
      · exact absurd hn hne
  | refined hD hp hv hne hrf =>
    cases h' with
    | parameter hD' hp' hv' hn' =>
      rw [hD] at hD'; cases hD'; rw [hp] at hp'; cases hp'
      have hl := (gives_mono (hf _ _ _ _ rfl hD hp) hv hv').2
        (fun a ha b hb => hr a (List.mem_append_left _ ha) b hb)
      rcases hn' with hn | hn
      · have := hl.value; subst this; exact (value_absurd hn).elim
      · exact absurd hn hne
    | refined hD' hp' hv' _ hrf' =>
      rw [hD] at hD'; cases hD'; rw [hp] at hp'; cases hp'
      obtain ⟨e, hl⟩ := gives_mono (hf _ _ _ _ rfl hD hp) hv hv'
      have := (hl hr.parts.1).value; cases this; subst e
      exact refined_mono hrf hrf' hr.parts.2
  | given hD hp hv =>
    cases h' with
    | given hD' hp' hv' =>
      rw [hD] at hD'; cases hD'; rw [hp] at hp'; cases hp'
      exact provides_mono hi (hg _ _ _ _ rfl hD hp) hv hv' hr
  | project hh =>
    cases h' with
    | project hh' =>
      refine headed_mono hh hh' hr ?_
      rintro _ _ _ _ _ ⟨i, s, rfl, hs, rfl⟩ ⟨i', s', e, hs', rfl⟩ hr
      cases e; rw [hs] at hs'; cases hs'; exact hr.head
  | primitive hs => cases h' with | primitive hs' => exact strictly_mono hs hs' hr
  | junction hj => cases h' with | junction hj' => exact joined_mono hj hj' hr
  | choose hc =>
    cases h' with
    | choose hc' =>
      refine chosen_mono ?_ hc hc' hr
      rintro _ _ _ _ ⟨⟩ ⟨⟩ hr; exact hr.head
  | probe => cases h' with | probe => exact probe_mono hr.head
  | each hh =>
    cases h' with
    | each hh' =>
      refine headed_mono hh hh' hr ?_
      rintro _ _ _ _ _ ⟨ls, rfl, he⟩ ⟨ls', e, he'⟩ hr
      cases e; exact each_mono he he' hr
  | «end» hh =>
    cases h' with
    | «end» hh' =>
      refine headed_mono hh hh' hr ?_
      rintro _ _ _ _ _ ⟨ls, rfl, he⟩ ⟨ls', e, he'⟩ hr
      cases e
      split at he
      · rename_i ℓ hl; rw [hl] at he'; exact forced_mono he he' hr
      · rename_i hl; rw [hl] at he'; rw [he.1, he'.1]; exact Le.refl _
  | quantity hs => cases h' with | quantity hs' => exact sized_mono hs hs' hr
  | magnitude hh =>
    cases h' with
    | magnitude hh' =>
      refine headed_mono hh hh' hr ?_
      rintro _ _ _ _ _ ⟨q, X, W, rfl, he⟩ ⟨_, _, _, e, he'⟩ hr
      cases e; exact sized_mono he he' hr
  | measured hs => cases h' with | measured hs' => exact strictly_mono hs hs' hr
  | total hh =>
    cases h' with
    | total hh' =>
      refine headed_mono hh hh' hr ?_
      rintro _ _ _ _ _ ⟨ls, rfl, he⟩ ⟨_, e, he'⟩ hr
      cases e
      exact strictly_mono he he' hr

theorem demanded_trans {s t u : Site} (h : Demanded P σ s t) (h' : Demanded P σ t u) :
    Demanded P σ s u := by
  induction h with
  | self => exact h'
  | read hr hm _ ih => exact .read hr hm (ih h')

theorem reached_read {s : Site} {o : Outcome} {rs : List Read} (h : Reached P σ s)
    (hr : Reads P σ s o rs) {r : Read} (m : r ∈ rs) : Reached P σ r.site := by
  obtain ⟨t, ht, hs⟩ := h
  exact ⟨t, ht, demanded_trans hs (.read hr m .self)⟩

theorem derives_mono (hm : More P σ σ') {s : Site} {o : Outcome} (h : Derives P σ s o) :
    Reached P σ s → SameGiven P σ σ' s → ∀ o', Derives P σ' s o' → Le o o' := by
  induction h with
  | @mk s o rs hr hd ih =>
    intro hs hg o' h'
    by_cases hf : SameRead P σ σ' s
    · cases h' with
      | @mk _ _ rs' hr' hd' =>
        refine rule_mono hm.instant hg hf hr hr' fun r m r' m' e => ?_
        refine ih r m (reached_read hs ⟨hr, hd⟩ m) ?_ _ (e ▸ hd' r' m')
        intro i x D p hx hD hp
        obtain ⟨ho, hs⟩ := Sources.opens hr m
        exact hf i x D p (hs i x hx) hD hp (ho i x hx).1
    · simp only [SameRead, not_forall] at hf
      obtain ⟨i, x, D, p, rfl, hD, hp, ha, hne⟩ := hf
      obtain ⟨N, l, rfl, _⟩ := hm.awaited i x D p hs hD hp ha hne o (.mk hr hd)
      exact Le.waits

end MeaningStability

/-- More data never changes what is determined. -/
theorem stability (P : Program) (σ : Request) : Stability P σ :=
  fun _ hm _ _ o' hs hg h h' => MeaningStability.derives_mono hm h hs hg o' h'

end Lemma.Meaning
