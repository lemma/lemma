module
public import Proofs.QuerySimAccepting

/-! Unavoidable: a request of the program that leaves a `must` key of a place
unsupplied gives the place no value.

The proof follows the answer: the rule of an entry reads only places with earlier entries, so a
`must` key that the request leaves unsupplied, of a place of the requests a plan accepts that the
entry relates to, is one of a place the rule reads, related to a place that must have it and without
a value, or the rule raises a violation itself. The answer is followed in the requests that a plan
accepts (`sim_mayOut`): an instance that the operand of a projection is in the answer relates to one
it may be there (`Ctx.MayInst`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## Outcomes without a value -/

theorem raise_noValue (c : Ctx) (Φ : Frame) (r : Requirement) : (c.raise Φ r).NoValue := by
  intro v h
  cases h

theorem violationOf_noValue {S : List Source} {o : Outcome} (h : violationOf S = some o) :
    o.NoValue := by
  unfold violationOf at h
  split at h
  · cases h
  · cases h
    intro v hv
    cases hv

theorem combined_noValue {os : List Outcome} {o : Outcome} (h : Outcome.combined os = some o) :
    o.NoValue :=
  violationOf_noValue h

theorem not_isVal_of_noValue {o : Outcome} (hn : o.NoValue) : o.IsVal = false := by
  cases o with
  | val v => exact absurd rfl (hn v)
  | violation => rfl

theorem not_isBool_of_noValue {o : Outcome} (hn : o.NoValue) (b : Bool) : o.IsBool b = false := by
  cases o with
  | val v => exact absurd rfl (hn v)
  | violation => rfl

/-- A strict operator with an operand that has no value has no value. -/
theorem strict_noValue {os : List Outcome} {f : List Value → Option Outcome} {o o' : Outcome}
    (h : strict os f = some o) (hm : o' ∈ os) (hn : o'.NoValue) : o.NoValue := by
  unfold strict at h
  have hall : os.all Outcome.IsVal = false := by
    rw [List.all_eq_false]
    exact ⟨o', hm, by rw [not_isVal_of_noValue hn]; simp⟩
  rw [hall] at h
  exact combined_noValue h

/-- A strict operator whose operation raises a violation has no value. -/
theorem strict_raise_noValue {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (hf : ∀ vs o', f vs = some o' → o'.NoValue) (h : strict os f = some o) : o.NoValue := by
  unfold strict at h
  split at h
  · obtain ⟨vs, _, hv⟩ := Option.bind_eq_some_iff.mp h
    exact hf vs o hv
  · exact combined_noValue h

/-- `and` and `or` of operands none of which has a value have no value. -/
theorem junction_noValue {b : Bool} {os : List Outcome} {o : Outcome} (hne : os ≠ [])
    (hn : ∀ o' ∈ os, o'.NoValue) (h : junction b os = some o) : o.NoValue := by
  unfold junction at h
  have hany : os.any (Outcome.IsBool b) = false := by
    rw [List.any_eq_false]
    intro o' ho'
    rw [not_isBool_of_noValue (hn o' ho')]
    simp
  obtain ⟨o', ho'⟩ := List.exists_mem_of_ne_nil os hne
  have hall : os.all Outcome.IsVal = false := by
    rw [List.all_eq_false]
    exact ⟨o', ho', by rw [not_isVal_of_noValue (hn o' ho')]; simp⟩
  rw [hany, hall] at h
  exact combined_noValue h

/-! ## Reading places -/

theorem Gets.mem_some {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os)
    {ρ : Place} (hρ : ρ ∈ ps) : ∃ o ∈ os, M ρ = some o := by
  induction h with
  | nil => cases hρ
  | cons hπ _ ih =>
    rcases List.mem_cons.mp hρ with rfl | hρ'
    · exact ⟨_, List.mem_cons_self, hπ⟩
    · obtain ⟨o, ho, hM⟩ := ih hρ'
      exact ⟨o, List.mem_cons_of_mem _ ho, hM⟩

/-- A strict rule that reads a place without a value has no value. -/
theorem strict_of_gets {M : Memo} {ps : List Place} {os : List Outcome} {ρ : Place}
    {f : List Value → Option Outcome} {o : Outcome} (h : Gets M ps os) (hρ : ρ ∈ ps)
    (hn : ∀ o', M ρ = some o' → o'.NoValue) (ho : strict os f = some o) : o.NoValue := by
  obtain ⟨o', hm, hM⟩ := h.mem_some hρ
  exact strict_noValue ho hm (hn o' hM)

theorem GetJunction.noValue {M : Memo} {b : Bool} {ps rs : List Place} {os : List Outcome}
    (h : GetJunction M b ps rs os) (hn : ∀ ρ ∈ ps, ∀ o, M ρ = some o → o.NoValue) :
    ∀ o ∈ os, o.NoValue := by
  induction h with
  | nil => intro o ho; cases ho
  | hit hπ hd =>
    rw [not_isBool_of_noValue (hn _ List.mem_cons_self _ hπ)] at hd
    cases hd
  | next hπ _ _ ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho'
    · exact hn _ List.mem_cons_self _ hπ
    · exact ih (fun ρ hρ => hn ρ (List.mem_cons_of_mem _ hρ)) o ho'

theorem GetJunction.ne_nil {M : Memo} {b : Bool} {ps rs : List Place} {os : List Outcome}
    (h : GetJunction M b ps rs os) (hne : ps ≠ []) : os ≠ [] := by
  cases h with
  | nil => exact absurd rfl hne
  | hit => simp
  | next => simp

/-! ## The rule of a place without a value -/

section

variable {c c' : Ctx} {A : Annotations} {M : Memo} {k : Key}

/-- A strict part of an expression without a value gives the expression no value. -/
theorem Step.strictPart {Φ : Frame} {e p : Expr} {rs : List Place} {o : Outcome}
    (hs : Step c' M ⟨Φ, e⟩ rs o) (hp : p ∈ e.strictParts)
    (hn : ∀ o', M ⟨Φ, p⟩ = some o' → o'.NoValue) : o.NoValue := by
  cases hs with
  | prim h ho =>
    simp only [Expr.strictParts] at hp
    exact strict_of_gets h (List.mem_map.2 ⟨p, hp, rfl⟩) hn ho
  | range h ho =>
    simp only [Expr.strictParts] at hp
    exact strict_of_gets h (by rcases List.mem_pair.mp hp with rfl | rfl <;> simp) hn ho
  | lower h ho =>
    simp only [Expr.strictParts, List.mem_singleton] at hp
    subst hp
    exact strict_of_gets h (by simp) hn ho
  | upper h ho =>
    simp only [Expr.strictParts, List.mem_singleton] at hp
    subst hp
    exact strict_of_gets h (by simp) hn ho
  | member h ho =>
    simp only [Expr.strictParts] at hp
    exact strict_of_gets h (by rcases List.mem_pair.mp hp with rfl | rfl <;> simp) hn ho
  | append h ho =>
    simp only [Expr.strictParts] at hp
    exact strict_of_gets h (by rcases List.mem_pair.mp hp with rfl | rfl <;> simp) hn ho
  | top h ho =>
    simp only [Expr.strictParts] at hp
    exact strict_of_gets h (by rcases List.mem_pair.mp hp with rfl | rfl <;> simp) hn ho
  | lookup h ho =>
    simp only [Expr.strictParts] at hp
    refine strict_of_gets h ?_ hn ho
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hp', rfl⟩)
  | unit h hs ho =>
    simp only [Expr.strictParts, List.mem_map] at hp
    obtain ⟨f, hf, rfl⟩ := hp
    obtain ⟨o', hm, hM⟩ := h.mem_some (List.mem_map.2 ⟨f, hf, rfl⟩)
    exact strict_noValue ho (List.mem_append_left _ hm) (hn o' hM)
  | map hl =>
    simp only [Expr.strictParts, Expr.bodyOp?, List.mem_singleton] at hp
    subst hp
    exact absurd rfl (hn _ hl _)
  | mapNone _ hn' => exact hn'
  | filter hl =>
    simp only [Expr.strictParts, Expr.bodyOp?, List.mem_singleton] at hp
    subst hp
    exact absurd rfl (hn _ hl _)
  | filterNone _ hn' => exact hn'
  | sort hl =>
    simp only [Expr.strictParts, Expr.bodyOp?, List.mem_singleton] at hp
    subst hp
    exact absurd rfl (hn _ hl _)
  | sortNone _ hn' => exact hn'
  | find hl =>
    simp only [Expr.strictParts, Expr.bodyOp?, List.mem_singleton] at hp
    subst hp
    exact absurd rfl (hn _ hl _)
  | findNone _ hn' => exact hn'
  | any hl =>
    simp only [Expr.strictParts, Expr.bodyOp?, List.mem_singleton] at hp
    subst hp
    exact absurd rfl (hn _ hl _)
  | anyNone _ hn' => exact hn'
  | all hl =>
    simp only [Expr.strictParts, Expr.bodyOp?, List.mem_singleton] at hp
    subst hp
    exact absurd rfl (hn _ hl _)
  | allNone _ hn' => exact hn'
  | sum hl =>
    simp only [Expr.strictParts, Expr.bodyOp?, List.mem_singleton] at hp
    subst hp
    exact absurd rfl (hn _ hl _)
  | sumNone _ hn' => exact hn'
  | product hl =>
    simp only [Expr.strictParts, Expr.bodyOp?, List.mem_singleton] at hp
    subst hp
    exact absurd rfl (hn _ hl _)
  | productNone _ hn' => exact hn'
  | first hl =>
    simp only [Expr.strictParts, List.mem_singleton] at hp
    subst hp
    exact absurd rfl (hn _ hl _)
  | firstEmpty hl =>
    simp only [Expr.strictParts, List.mem_singleton] at hp
    subst hp
    exact absurd rfl (hn _ hl _)
  | firstNone _ hn' => exact hn'
  | last hl =>
    simp only [Expr.strictParts, List.mem_singleton] at hp
    subst hp
    exact absurd rfl (hn _ hl _)
  | lastEmpty hl =>
    simp only [Expr.strictParts, List.mem_singleton] at hp
    subst hp
    exact absurd rfl (hn _ hl _)
  | lastNone _ hn' => exact hn'
  | unique hl =>
    simp only [Expr.strictParts, List.mem_singleton] at hp
    subst hp
    exact absurd rfl (hn _ hl _)
  | uniqueNone _ hn' => exact hn'
  | index hl =>
    simp only [Expr.strictParts, List.mem_singleton] at hp
    subst hp
    exact absurd rfl (hn _ hl _)
  | indexNone _ hn' => exact hn'
  | _ => simp [Expr.strictParts, Expr.bodyOp?] at hp

/-- A `choose` whose way read must have the key, at a related frame, has no value when the key has
none. -/
theorem Chooses.mustNoValue {R : Place → Instance → Prop} {Φ Ψ : Frame} {bs : List (Expr × Expr)} {d : Expr} {rs : List Place}
    {o : Outcome} (h : Chooses M Φ bs d rs o) (hm : MustChooseFor c R Ψ bs d k)
    (hgood : ∀ p o, M ⟨Φ, p⟩ = some o → MustFor c R ⟨Ψ, p⟩ k → o.NoValue) : o.NoValue := by
  induction h with
  | default hd =>
    cases hm with
    | default h' => exact hgood _ _ hd h'
  | isTrue hc hb =>
    cases hm with
    | cond h' => exact absurd rfl (hgood _ _ hc h' _)
    | ways hb' _ => exact hgood _ _ hb hb'
  | isFalse hc _ ih =>
    cases hm with
    | cond h' => exact absurd rfl (hgood _ _ hc h' _)
    | ways _ hr => exact ih hr
  | other _ hn => exact hn

/-- A `choose` that has a value may have one at a related frame (`CanChooseFor`), when every place it
reads that has a value may have one at the related place. -/
theorem Chooses.canValue {R : Place → Instance → Prop} {Φ Ψ : Frame} {bs : List (Expr × Expr)}
    {d : Expr} {rs : List Place} {o : Outcome} (h : Chooses M Φ bs d rs o) (hv : ¬ o.NoValue)
    (hgood : ∀ p o, M ⟨Φ, p⟩ = some o → ¬ o.NoValue → CanValueFor c R ⟨Ψ, p⟩) :
    CanChooseFor c R Ψ bs d := by
  induction h with
  | default hd => exact .default (hgood _ _ hd hv)
  | isTrue hc hb => exact .body (hgood _ _ hc fun h => h _ rfl) (hgood _ _ hb hv)
  | isFalse hc _ ih => exact .rest (hgood _ _ hc fun h => h _ rfl) (ih hv)
  | other _ hn => exact absurd hn hv

/-- A related frame with no position `0` has the path of its source frame. -/
theorem FRel.path_eq {w : World} {Φ Ψ : Frame} (hΦ : FRel w Φ Ψ)
    (h' : Segment.position 0 ∉ Ψ.instance.path) :
    Φ.instance.path = Ψ.instance.path := by
  rcases QuerySimGiven.gen_eq_or_zero (IRel.path (FRel.instance hΦ)) with he | h0
  · exact he.symm
  · exact absurd h0 h'

/-- The same expression in related frames is related. -/
theorem PRel.ofFrame {w : World} {Φ Ψ : Frame} (h : FRel w Φ Ψ) {e : Expr} :
    PRel w ⟨Φ, e⟩ ⟨Ψ, e⟩ :=
  ⟨rfl, h⟩

/-- The receiving instance of a projection is represented at the same
operand in every related frame. No other outcome requires a witness. -/
def ProjectionCoverage (w : World) (R : Place → Instance → Prop) (M : Memo) (π : Place) : Prop :=
  ∀ Φ x l ds ty, π = ⟨Φ, .project x l ds ty⟩ → ∀ j, M ⟨Φ,x⟩ = some (.val (.inst j)) →
    ∀ Ψ, FRel w Φ Ψ →
      ∃ j', R ⟨Ψ,x⟩ j' ∧ IRel w j j'

/-- The rule of a place that gives a value may give one at every related place, by its form
(`CanValueFor`), when every place it reads that has a value may have one at every related place, and
the instance that a projection reads is a receiver of the related operand. -/
theorem Step.canValue {w : World} {R : Place → Instance → Prop} {π π' : Place} {rs : List Place}
    {o : Outcome} (hp : c'.prog = c.prog)
    (hcan : ∀ ρ o, M ρ = some o → ¬ o.NoValue → ∀ ρ', PRel w ρ ρ' → CanValueFor c R ρ')
    (hcov : ProjectionCoverage w R M π)
    (hs : Step c' M π rs o) (hπ : PRel w π π') (hv : ¬ o.NoValue) : CanValueFor c R π' := by
  obtain ⟨Φ, e⟩ := π
  obtain ⟨Ψ, e'⟩ := π'
  obtain ⟨he, hΦ⟩ := hπ
  simp only at he hΦ
  subst he
  have hI := FRel.instance hΦ
  have strictCase : e.IsStrictForm → CanValueFor c R ⟨Ψ, e⟩ := fun hf =>
    .strict hf fun p hp' => by
      by_contra hc
      apply hv
      refine hs.strictPart hp' fun o' hM => ?_
      by_contra hn
      exact hc (hcan _ _ hM hn _ (PRel.ofFrame hΦ))
  cases e with
  | given l fb =>
    refine .given fun e₂ Φ₂ harg => ?_
    cases hs with
    | givenBound hb' hf =>
      obtain ⟨t', ht', htr⟩ := IRel.argument_some hI hb'
      rw [harg] at ht'
      cases ht'
      cases htr with
      | same =>
        cases hf with
        | pending hM => exact hcan _ _ hM hv _ (PRel.refl _ _)
      | pending hF =>
        cases hf with
        | pending hM => exact hcan _ _ hM hv _ (PRel.ofFrame hF)
    | givenSupplied hb' =>
      rw [(IRel.argument_none hI _).mp hb'] at harg
      cases harg
    | givenFallback hb' =>
      rw [(IRel.argument_none hI _).mp hb'] at harg
      cases harg
    | givenPresent hb' =>
      rw [(IRel.argument_none hI _).mp hb'] at harg
      cases harg
  | «name» l =>
    refine .name fun D m hD hm => ?_
    cases hs with
    | «name» hD' hm' hM =>
      rw [hp, ← IRel.definition hI, hD] at hD'
      cases hD'
      rw [hm] at hm'
      cases hm'
      exact hcan _ _ hM hv _ (PRel.ofFrame (FRel.ofInstance hI (some _)))
  | binder i =>
    refine .binder fun e₂ Φ₂ ht hj => ?_
    cases hs with
    | binder ht' hf =>
      simp only [Frame.binders, List.getElem?_map, Option.map_eq_some_iff] at ht'
      obtain ⟨⟨⟨t₀, j₀⟩, op⟩, hb₀, rfl⟩ := ht'
      obtain ⟨t', j', hb', hrel⟩ := FRel.bound hΦ _ hb₀
      simp only [Frame.binders, Frame.positions, List.getElem?_map, hb', Option.map_some,
        Option.some.injEq] at ht hj
      subst ht
      rcases hrel with ⟨-, htr⟩ | ⟨-, hj0, -⟩
      · cases htr with
        | same =>
          cases hf with
          | pending hM => exact hcan _ _ hM hv _ (PRel.refl _ _)
        | pending hF =>
          cases hf with
          | pending hM => exact hcan _ _ hM hv _ (PRel.ofFrame hF)
      · exact absurd (by rw [hj0]) hj
  | and es =>
    cases hs with
    | and hj ho =>
      by_cases hne : es = []
      · subst hne
        exact .andNone
      · by_contra hc
        apply hv
        refine junction_noValue (hj.ne_nil (by simpa using hne)) (hj.noValue ?_) ho
        intro ρ hρ o' hM
        obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hρ
        by_contra hn
        exact hc (.and hp' (hcan _ _ hM hn _ (PRel.ofFrame hΦ)))
  | or es =>
    cases hs with
    | or hj ho =>
      by_cases hne : es = []
      · subst hne
        exact .orNone
      · by_contra hc
        apply hv
        refine junction_noValue (hj.ne_nil (by simpa using hne)) (hj.noValue ?_) ho
        intro ρ hρ o' hM
        obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hρ
        by_contra hn
        exact hc (.or hp' (hcan _ _ hM hn _ (PRel.ofFrame hΦ)))
  | choose d bs ty =>
    cases hs with
    | choose hc =>
      exact .choose (hc.canValue hv fun p o hM hn => hcan _ _ hM hn _ (PRel.ofFrame hΦ))
  | project x l ds ty =>
    cases hs with
    | project he hD hm' hM =>
      obtain ⟨j', hj', hrel⟩ := hcov _ _ _ _ _ rfl _ he _ hΦ
      rw [hp, ← IRel.definition hrel] at hD
      exact .project (hcan _ _ he (fun h => h _ rfl) _ (PRel.ofFrame hΦ)) hj' hD hm'
        (hcan _ _ hM hv _ (PRel.ofFrame (FRel.ofInstance hrel (some _))))
    | projectNone _ hn => exact absurd hn hv
  | violate g es ty =>
    exfalso
    apply hv
    cases hs with
    | violate _ ho =>
      refine strict_raise_noValue ?_ ho
      intro vs o' hf
      cases hf
      exact raise_noValue _ _ _
  | _ => exact strictCase trivial

/-- The rule of a place that relates to a place that must have a key that the request does not
supply gives no value, when no place it reads that relates to a place that must have the key has a
value. Only a projection that actually reads a receiver needs an instance
in the accepting world. -/
theorem Step.mustNoValue {w : World} {R : Place → Instance → Prop} {π π' : Place} {rs : List Place} {o : Outcome}
    (hp : c'.prog = c.prog) (hk : c'.req k = none)
    (hgood : ∀ ρ o, M ρ = some o → ∀ ρ', PRel w ρ ρ' → MustFor c R ρ' k →
      o.NoValue)
    (hcan : ∀ ρ o, M ρ = some o → ¬ o.NoValue → ∀ ρ', PRel w ρ ρ' → CanValueFor c R ρ')
    (hcov : ProjectionCoverage w R M π)
    (hs : Step c' M π rs o) (hπ : PRel w π π') (hm : MustFor c R π' k) :
    o.NoValue := by
  obtain ⟨Φ, e⟩ := π
  obtain ⟨Ψ, e'⟩ := π'
  obtain ⟨he, hΦ⟩ := hπ
  simp only at he hΦ
  subst he
  have hI := FRel.instance hΦ
  cases hm with
  | never h =>
    by_contra hn
    exact h (Step.canValue hp hcan hcov hs (PRel.ofFrame hΦ) hn)
  | given hb hp0 =>
    cases hs with
    | givenBound hb' =>
      rw [(IRel.argument_none hI _).mpr hb] at hb'
      cases hb'
    | givenSupplied _ _ _ hr =>
      unfold Frame.keyOf at hk
      rw [FRel.path_eq hΦ hp0, hk] at hr
      cases hr
    | givenPresent => exact raise_noValue _ _ _
  | bound hb h =>
    cases hs with
    | givenBound hb' hf =>
      obtain ⟨t', ht', htr⟩ := IRel.argument_some hI hb'
      rw [hb] at ht'
      cases ht'
      cases htr with
      | same =>
        cases hf with
        | pending hM => exact hgood _ _ hM _ (PRel.refl _ _) h
      | pending hF =>
        cases hf with
        | pending hM => exact hgood _ _ hM _ (PRel.ofFrame hF) h
    | givenSupplied hb' =>
      rw [(IRel.argument_none hI _).mp hb'] at hb
      cases hb
    | givenFallback hb' =>
      rw [(IRel.argument_none hI _).mp hb'] at hb
      cases hb
    | givenPresent hb' =>
      rw [(IRel.argument_none hI _).mp hb'] at hb
      cases hb
  | «name» hD hm h =>
    cases hs with
    | «name» hD' hm' hM =>
      rw [hp, ← IRel.definition hI, hD] at hD'
      cases hD'
      rw [hm] at hm'
      cases hm'
      exact hgood _ _ hM _ (PRel.ofFrame (FRel.ofInstance hI (some _))) h
  | binder ht hj h =>
    cases hs with
    | binder ht' hf =>
      simp only [Frame.binders, List.getElem?_map, Option.map_eq_some_iff] at ht'
      obtain ⟨⟨⟨t₀, j₀⟩, op⟩, hb₀, rfl⟩ := ht'
      obtain ⟨t', j', hb', hrel⟩ := FRel.bound hΦ _ hb₀
      simp only [Frame.binders, Frame.positions, List.getElem?_map, hb', Option.map_some,
        Option.some.injEq] at ht hj
      subst ht
      rcases hrel with ⟨-, htr⟩ | ⟨-, hj0, -⟩
      · cases htr with
        | same =>
          cases hf with
          | pending hM => exact hgood _ _ hM _ (PRel.refl _ _) h
        | pending hF =>
          cases hf with
          | pending hM => exact hgood _ _ hM _ (PRel.ofFrame hF) h
      · exact absurd (by rw [hj0]) hj
  | strict hpart h => exact hs.strictPart hpart (fun o' hM => hgood _ _ hM _ (PRel.ofFrame hΦ) h)
  | and hne h =>
    cases hs with
    | and hj ho =>
      refine junction_noValue (hj.ne_nil (by simpa using hne)) (hj.noValue ?_) ho
      intro ρ hρ o' hM
      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hρ
      exact hgood _ _ hM _ (PRel.ofFrame hΦ) (h p hp')
  | or hne h =>
    cases hs with
    | or hj ho =>
      refine junction_noValue (hj.ne_nil (by simpa using hne)) (hj.noValue ?_) ho
      intro ρ hρ o' hM
      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hρ
      exact hgood _ _ hM _ (PRel.ofFrame hΦ) (h p hp')
  | choose h =>
    cases hs with
    | choose hc => exact hc.mustNoValue h (fun p o hM hm => hgood _ _ hM _ (PRel.ofFrame hΦ) hm)
  | operand h =>
    cases hs with
    | project he => exact absurd rfl (hgood _ _ he _ (PRel.ofFrame hΦ) h _)
    | projectNone _ hn => exact hn
  | member h =>
    cases hs with
    | project he hD hm' hM =>
      obtain ⟨j', hj', hrel⟩ := hcov _ _ _ _ _ rfl _ he _ hΦ
      rw [hp, ← IRel.definition hrel] at hD
      exact hgood _ _ hM _ (PRel.ofFrame (FRel.ofInstance hrel (some _))) (h j' hj' _ _ hD hm')
    | projectNone _ hn => exact hn
  | violate =>
    cases hs with
    | violate _ ho =>
      refine strict_raise_noValue ?_ ho
      intro vs o' hf
      cases hf
      exact raise_noValue _ _ _

end

/-! ## The requests a plan accepts -/

/-- The requests that a plan of a program may accept, with the places `Ch` whose lists may change,
depend on its program, precision and annotations only. -/
theorem Ctx.acceptingCh_congr {c c' : Ctx} (hp : c'.prog = c.prog)
    (hδ : c'.δ = c.δ) (ha : c'.ann = c.ann) (Ch : Place → Prop) :
    c'.acceptingCh Ch = c.acceptingCh Ch := by
  obtain ⟨P, R, δ, N⟩ := c
  obtain ⟨P', R', δ', N'⟩ := c'
  simp only at hp hδ ha
  subst hp hδ ha
  unfold Ctx.acceptingCh
  simp only

/-- The requests that a plan of a program may accept depend on its program, precision and
annotations only. -/
theorem Ctx.accepting_congr {c c' : Ctx} {A : Annotations} (hp : c'.prog = c.prog)
    (hδ : c'.δ = c.δ) (ha : c'.ann = c.ann) : c'.accepting A = c.accepting A := by
  unfold Ctx.accepting chOfA
  rw [Ctx.acceptingCh_congr hp hδ ha, Ctx.acceptingCh_congr hp hδ ha]

/-! ## The theorem -/

/-- Unavoidability for a concrete answer without a size or depth estimate.
Only receivers actually read by the steps need to be covered. -/
theorem unavoidable_of_receivers {c c' : Ctx} {w : World} {R : Place → Instance → Prop}
    {es' : List Entry} {e' : Entry} {k : Key}
    (hp : c'.prog = c.prog) (hans : IsAnswer c' es')
    (receivers : ∀ i e, es'[i]? = some e →
      ProjectionCoverage w R (Memo.ofEntries (es'.take i)) e.place)
    (he' : e' ∈ es') (hm : MustFor c R e'.place k) (hk : c'.req k = none) :
    e'.outcome.NoValue := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he'
  have can : ∀ (i : Nat) (e : Entry), es'[i]? = some e → ¬ e.outcome.NoValue →
      ∀ π', PRel w e.place π' → CanValueFor c R π' := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro e he hv π' hπ
      refine Step.canValue hp ?_ (receivers i e he) (hans.2 i e he) hπ hv
      intro ρ o hM hn ρ' hρ
      obtain ⟨j, a, hj, ha', rfl, rfl⟩ := Memo.ofEntries_take hM
      exact ih j hj a ha' hn ρ' hρ
  suffices key : ∀ (i : Nat) (e : Entry), es'[i]? = some e →
      ∀ π', PRel w e.place π' → MustFor c R π' k → e.outcome.NoValue from
    key i e' hi _ (PRel.refl _ _) hm
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro e he π' hπ hme
    refine Step.mustNoValue hp hk ?_ ?_ (receivers i e he) (hans.2 i e he) hπ hme
    · intro ρ o hM ρ' hρ hρm
      obtain ⟨j, a, hj, ha', rfl, rfl⟩ := Memo.ofEntries_take hM
      exact ih j hj a ha' ρ' hρ hρm
    · intro ρ o hM hn ρ' hρ
      obtain ⟨j, a, -, ha', rfl, rfl⟩ := Memo.ofEntries_take hM
      exact can j a ha' hn ρ' hρ

/-- A new successful request that omits an established mandatory key
must have evaluated a projection whose actual receiver was not represented.
This locates the operand and its instance in the answer prefix. -/
theorem omitted_requires_projection {c w : Ctx} {A : Annotations}
    {es : List Entry} {e : Entry} {v : Value} {k : Key}
    (hp : w.prog = c.prog) (hans : IsAnswer w es)
    (he : e ∈ es) (hv : e.outcome = .val v) (hm : Must c A e.place k)
    (hk : w.req k = none) :
    ∃ i a, es[i]? = some a ∧ ∃ Φ x l ds ty, a.place = ⟨Φ, .project x l ds ty⟩ ∧
      ∃ j, Memo.ofEntries (es.take i) ⟨Φ,x⟩ = some (.val (.inst j)) ∧
        ∃ Ψ, FRel (c.accepting A) Φ Ψ ∧
          ∀ j', c.MayInst A ⟨Ψ,x⟩ j' → ¬ IRel (c.accepting A) j j' := by
  by_contra absent
  apply unavoidable_of_receivers (w := c.accepting A) hp hans _ he hm hk v hv
  intro i a ha Φ x l ds ty proj j found Ψ rel
  by_contra noReceiver
  exact absent ⟨i,a,ha,Φ,x,l,ds,ty,proj,j,found,Ψ,rel,
    fun j' hj' link => noReceiver ⟨j',hj',link⟩⟩

/-- The accepting analysis covers each projection at its actual read. -/
theorem accepting_projection_coverage {c c' : Ctx} {A : Annotations}
    {es' : List Entry} (hS' : Setup c' A) (hT : TotalLaw c' es')
    (hp : c'.prog = c.prog) (hδ : c'.δ = c.δ) (ha : c'.ann = c.ann) :
    ∀ i e, es'[i]? = some e →
      ProjectionCoverage (c.accepting A) (c.MayInst A) (Memo.ofEntries (es'.take i)) e.place := by
  have hacc : c'.Accepts c' := ⟨rfl, rfl, rfl, hS'.intake.1⟩
  have hans := hT.1
  have hel : ∀ e ∈ es', ¬ e.place.IsElement :=
    fun e he => entry_not_element hS' hans hT.placedIn he
  have hmay := answer_mayOut (w := p8e_src c') hans rfl (fun _ h => h) hel
  have hcov : ∀ (j : Nat) (a : Entry), es'[j]? = some a →
      ∀ ρ', PRel (c.accepting A) a.place ρ' → Covered (c.accepting A) ρ' a.outcome := by
    intro j a ha' ρ' hρ
    rw [← Ctx.accepting_congr hp hδ ha] at hρ ⊢
    obtain ⟨hg, hF⟩ := AccSited.answer_sited hS' hT j a ha'
    exact sim_mayOut_accepting hS' hS' hacc (hmay j a ha').1 hg hF hρ
  intro i e he Φ x l ds ty proj j hM Ψ hΦ
  obtain ⟨idx,a,_,ha',hp',ho⟩ := Memo.ofEntries_take hM
  have cov := hcov idx a ha' ⟨Ψ,x⟩ (by rw [hp']; exact PRel.ofFrame hΦ)
  rw [ho] at cov
  exact Covered.inst cov

/-- Unavoidable: no accepted request of the program that leaves a `must` key of a place unsupplied
gives the place a value. The answer of the request is followed in the requests that a plan of the
program accepts (`sim_mayOut_accepting`), where `must` is stated: by induction along the answer, an
entry related to a place that must have the key has no value. -/
theorem unavoidable (c c' : Ctx) (A : Annotations) (es' : List Entry) :
    Unavoidable c c' A es' := by
  intro hS' hT hp hδ ha e' he' k hm hk
  exact unavoidable_of_receivers hp hT.1
    (accepting_projection_coverage hS' hT hp hδ ha) he' hm hk

end Lemma.Ir
