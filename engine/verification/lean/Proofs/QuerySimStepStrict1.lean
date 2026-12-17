module
public import Proofs.QuerySimStepBasic

/-! The strict rules of a place, followed from a source world into a target world: what a strict operator gives from related operands, and the
operator functions under related values.

- A strict operator of related operands gives a related outcome: the operands are values exactly
  when theirs are, the operation is equivariant under `VRel`, and a violation keeps a `present`
  source (`strict_exact`, `strict_viol`).
- An operand that is a list covered only through a `present` source is read in the target as a
  `present` violation, so the target outcome has a `present` source (`strict_present`).
- The operator functions read operand values through `view` (`primOut`, `rangeOut`, `endOut`,
  `memberOut`), take their lists element by element (`appendOut`, `topOut`), and match keys part
  by part (`lookupOut`), so they are equivariant under `VRel`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QuerySimStepStrict

open QuerySimStepBasic

/-! ## Lists of related things -/

theorem forall₂_or {α β : Type} {P Q : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ (fun a b => P a b ∨ Q a b) l l' →
      List.Forall₂ P l l' ∨ ∃ a ∈ l, ∃ b ∈ l', Q a b
  | [], [], .nil => Or.inl .nil
  | _ :: _, _ :: _, .cons h hr => by
    rcases forall₂_or hr with hr' | ⟨a, ha, b, hb, hq⟩
    · rcases h with h | h
      · exact Or.inl (.cons h hr')
      · exact Or.inr ⟨_, List.mem_cons_self, _, List.mem_cons_self, h⟩
    · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hq⟩

theorem forall₂_of_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, l.length = l'.length →
      (∀ (k : Nat) a b, l[k]? = some a → l'[k]? = some b → R a b) → List.Forall₂ R l l'
  | [], [], _, _ => .nil
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: l, b :: l', hl, h =>
    .cons (h 0 a b rfl rfl)
      (forall₂_of_getElem? (by simpa using hl) (fun k x y hx hy => h (k + 1) x y hx hy))

theorem gets_out {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os) {p : Place}
    {o : Outcome} (hp : p ∈ ps) (hM : M p = some o) : o ∈ os := by
  induction h with
  | nil => simp at hp
  | cons hπ _ ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [hπ] at hM
      cases hM
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hp)

theorem gets_total (g : Place → Outcome) :
    ∀ ps : List Place, Gets (fun r => some (g r)) ps (ps.map g)
  | [] => .nil
  | _ :: ps => .cons rfl (gets_total g ps)

theorem mapM_value {os : List Outcome} :
    ∀ {vs : List Value}, os.mapM Outcome.value? = some vs → os = vs.map Outcome.val := by
  induction os with
  | nil => intro vs h; simp at h; subst h; rfl
  | cons x os ih =>
    intro vs h
    cases x with
    | val v =>
      cases hm : os.mapM Outcome.value? with
      | none => simp [List.mapM_cons, Outcome.value?, hm] at h
      | some ws =>
        simp [List.mapM_cons, Outcome.value?, hm] at h
        subst h
        rw [ih hm]
        rfl
    | violation S hS => simp [List.mapM_cons, Outcome.value?] at h

theorem all_val_mapM {os : List Outcome} (h : os.all Outcome.IsVal = true) :
    ∃ vs, os.mapM Outcome.value? = some vs := by
  induction os with
  | nil => exact ⟨[], rfl⟩
  | cons x os ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨vs, hvs⟩ := ih h.2
    cases x with
    | val v => exact ⟨v :: vs, by simp [List.mapM_cons, Outcome.value?, hvs]⟩
    | violation _ _ => simp [Outcome.IsVal] at h

/-! ## Strict operators -/

theorem isVal_of_orel {w : World} {o o' : Outcome} (h : ORel w o o') : o'.IsVal = o.IsVal := by
  cases h <;> rfl

theorem hasPresent_isVal {o : Outcome} (h : o.HasPresent) : o.IsVal = false := by
  cases o with
  | val v => obtain ⟨s, hs, -⟩ := h; simp [Outcome.sources] at hs
  | violation _ _ => rfl

/-- A strict operator with an operand that is no value gives the violation of its operands, and so
does the target, keeping a `present` source. -/
theorem strict_viol {w : World} {os os' : List Outcome} {f f' : List Value → Option Outcome}
    {o : Outcome} (hr : List.Forall₂ (fun x x' => x.IsVal = false → ORel w x x') os os')
    (hn : ¬ os.all Outcome.IsVal = true) (ho : strict os f = some o) :
    ∃ o', strict os' f' = some o' ∧ ORel w o o' := by
  unfold strict at ho ⊢
  simp only [hn, ↓reduceIte, Bool.false_eq_true] at ho
  have hn' : ¬ os'.all Outcome.IsVal = true := by
    intro hall
    simp only [List.all_eq_true, not_forall] at hn
    obtain ⟨x, hx, hxv⟩ := hn
    obtain ⟨x', hx', hj⟩ := forall₂_mem_left hr hx
    have hxf : x.IsVal = false := by simpa using hxv
    have := isVal_of_orel (hj hxf)
    rw [List.all_eq_true.mp hall x' hx', hxf] at this
    cases this
  simp only [hn', ↓reduceIte, Bool.false_eq_true]
  obtain ⟨o', ho'⟩ := combined_isSome' hn'
  refine ⟨o', ho', ?_⟩
  obtain ⟨S, hS, rfl⟩ := combined_violation ho
  obtain ⟨S', hS', rfl⟩ := combined_violation ho'
  refine .violation fun hp => ?_
  obtain ⟨x, hx, hxp⟩ := (combined_hasPresent ho).mp hp
  obtain ⟨x', hx', hj⟩ := forall₂_mem_left hr hx
  exact (combined_hasPresent ho').mpr ⟨x', hx', (hj (hasPresent_isVal hxp)).hasPresent hxp⟩

theorem forall₂_vals {w : World} :
    ∀ {os os' : List Outcome}, List.Forall₂ (ORel w) os os' → os.all Outcome.IsVal = true →
      ∃ vs vs', os.mapM Outcome.value? = some vs ∧ os'.mapM Outcome.value? = some vs' ∧
        os'.all Outcome.IsVal = true ∧ List.Forall₂ (VRel w) vs vs'
  | [], [], .nil, _ => ⟨[], [], rfl, rfl, rfl, .nil⟩
  | _ :: _, _ :: _, .cons hab hr, hv => by
    simp only [List.all_cons, Bool.and_eq_true] at hv
    obtain ⟨vs, vs', h1, h2, h3, h4⟩ := forall₂_vals hr hv.2
    cases hab with
    | val hvv =>
      exact ⟨_ :: vs, _ :: vs', by simp [List.mapM_cons, Outcome.value?, h1],
        by simp [List.mapM_cons, Outcome.value?, h2], by simp [Outcome.IsVal, h3], .cons hvv h4⟩
    | violation _ => simp [Outcome.IsVal] at hv

/-- A strict operator of related operands gives a related outcome, when the operation is
equivariant. -/
theorem strict_exact {w : World} {os os' : List Outcome} {f f' : List Value → Option Outcome}
    {o : Outcome} (hr : List.Forall₂ (ORel w) os os') (ho : strict os f = some o)
    (hf : ∀ vs vs', List.Forall₂ (VRel w) vs vs' → f vs = some o →
      ∃ o', f' vs' = some o' ∧ ORel w o o') :
    ∃ o', strict os' f' = some o' ∧ ORel w o o' := by
  by_cases hv : os.all Outcome.IsVal = true
  · obtain ⟨vs, vs', h1, h2, h3, h4⟩ := forall₂_vals hr hv
    unfold strict at ho ⊢
    simp only [hv, h3, ↓reduceIte, h1, h2, Option.bind_some] at ho ⊢
    exact hf vs vs' h4 ho
  · exact strict_viol (List.Forall₂.imp (fun a b h (_ : a.IsVal = false) => h) hr) hv ho

/-- A strict operator with an operand that has a `present` source gives an outcome with one. -/
theorem strict_present {os' : List Outcome} {f' : List Value → Option Outcome} {x' : Outcome}
    (hx : x' ∈ os') (hp : x'.HasPresent) : ∃ o', strict os' f' = some o' ∧ o'.HasPresent := by
  have hn : ¬ os'.all Outcome.IsVal = true := by
    intro hall
    have := List.all_eq_true.mp hall x' hx
    rw [hasPresent_isVal hp] at this
    cases this
  unfold strict
  simp only [hn, ↓reduceIte, Bool.false_eq_true]
  obtain ⟨o', ho'⟩ := combined_isSome' hn
  exact ⟨o', ho', (combined_hasPresent ho').mpr ⟨x', hx, hp⟩⟩

/-- A strict operator that gives a value read values only. -/
theorem strict_val {os : List Outcome} {f : List Value → Option Outcome} {v : Value}
    (h : strict os f = some (.val v)) :
    ∃ vs, os = vs.map Outcome.val ∧ f vs = some (.val v) := by
  unfold strict at h
  by_cases hv : os.all Outcome.IsVal = true
  · obtain ⟨vs, hvs⟩ := all_val_mapM hv
    simp only [hv, ↓reduceIte, hvs, Option.bind_some] at h
    exact ⟨vs, mapM_value hvs, h⟩
  · simp only [hv, ↓reduceIte, Bool.false_eq_true] at h
    obtain ⟨S, hS, he⟩ := combined_violation h
    cases he

/-! ## Values that primitives read -/

theorem forall₂_eq_of_view {w : World} :
    ∀ {vs vs' : List Value}, List.Forall₂ (VRel w) vs vs' → (∀ v ∈ vs, view v ≠ none) → vs' = vs
  | [], [], .nil, _ => rfl
  | _ :: _, _ :: _, .cons h hr, hv => by
    rw [VRel.eq_of_view h (hv _ List.mem_cons_self),
      forall₂_eq_of_view hr (fun v hm => hv v (List.mem_cons_of_mem _ hm))]

theorem mapM_isSome {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (l.mapM f).isSome = true → ∀ a ∈ l, (f a).isSome = true
  | [], _ => by simp
  | x :: l, h => by
    intro a ha
    cases hx : f x with
    | none => simp [List.mapM_cons, hx] at h
    | some b =>
      cases hm : l.mapM f with
      | none => simp [List.mapM_cons, hx, hm] at h
      | some c =>
        rcases List.mem_cons.mp ha with rfl | ha
        · rw [hx]; rfl
        · exact mapM_isSome (by rw [hm]; rfl) a ha

theorem mapM_view_some :
    ∀ {vs : List Value}, (vs.mapM view).isSome = true → ∀ v ∈ vs, view v ≠ none
  | [], _ => by simp
  | v :: vs, h => by
    intro x hx
    cases hv : view v with
    | none => simp [List.mapM_cons, hv] at h
    | some a =>
      cases hm : vs.mapM view with
      | none => simp [List.mapM_cons, hv, hm] at h
      | some b =>
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [hv]; simp
        · exact mapM_view_some (by rw [hm]; rfl) x hx

theorem apply_none {δ : Precision} {op : Op} {vs : List Value} (h : vs.mapM view = none) :
    Op.apply δ op vs = none := by
  unfold Op.apply
  rw [h]
  cases op <;> rfl

theorem apply_views {δ : Precision} {op : Op} {vs : List Value} (h : Op.apply δ op vs ≠ none) :
    ∀ v ∈ vs, view v ≠ none := by
  apply mapM_view_some
  cases hm : vs.mapM view with
  | none => exact absurd (apply_none hm) h
  | some _ => rfl

theorem cause_ne_present (op : Op) (vs : List Value) (c : Cause) :
    c.requirement op vs ≠ .present := by
  cases c <;> simp [Cause.requirement]

theorem primOut_sim {w : World} {c c' : Ctx} (hδ : c.δ = c'.δ) {Φ Ψ : Frame} {op : Op}
    {vs vs' : List Value} {o : Outcome} (hr : List.Forall₂ (VRel w) vs vs')
    (h : primOut c Φ op vs = some o) : ∃ o', primOut c' Ψ op vs' = some o' ∧ ORel w o o' := by
  have hne : Op.apply c.δ op vs ≠ none := by
    intro hn; simp [primOut, hn] at h
  rw [forall₂_eq_of_view hr (apply_views hne)]
  unfold primOut at h ⊢
  rw [← hδ]
  cases ha : Op.apply c.δ op vs with
  | none => exact absurd ha hne
  | some r =>
    rw [ha] at h
    cases r with
    | ok v =>
      simp only [Option.map_some, Option.some.injEq] at h ⊢
      subst h
      exact ⟨_, rfl, ORel.refl _ _⟩
    | error cause =>
      simp only [Option.map_some, Option.some.injEq] at h ⊢
      subst h
      exact ⟨_, rfl, .violation fun hp => absurd hp (raise_not_present (cause_ne_present _ _ _))⟩

theorem opCmp_rel {w : World} {a a' b b' : Value} (ha : VRel w a a') (hb : VRel w b b') :
    opCmp a' b' = opCmp a b := by
  simp only [opCmp, scOf, VRel.view ha, VRel.view hb]

theorem orderedRange_rel {w : World} {a a' b b' : Value} (ha : VRel w a a') (hb : VRel w b b') :
    VRel w (orderedRange a b) (orderedRange a' b') := by
  unfold orderedRange
  rw [opCmp_rel ha hb]
  split
  · exact .range hb ha
  · exact .range ha hb

theorem rangeOut_sim {w : World} {vs vs' : List Value} {o : Outcome}
    (hr : List.Forall₂ (VRel w) vs vs') (h : rangeOut vs = some o) :
    ∃ o', rangeOut vs' = some o' ∧ ORel w o o' := by
  rcases hr with _ | ⟨ha, _ | ⟨hb, _ | ⟨_, _⟩⟩⟩
  · simp [rangeOut] at h
  · simp [rangeOut] at h
  · simp only [rangeOut, Option.some.injEq] at h ⊢
    subst h
    exact ⟨_, rfl, .val (orderedRange_rel ha hb)⟩
  · simp [rangeOut] at h

theorem endOut_sim {w : World} {upper : Bool} {vs vs' : List Value} {o : Outcome}
    (hr : List.Forall₂ (VRel w) vs vs') (h : endOut upper vs = some o) :
    ∃ o', endOut upper vs' = some o' ∧ ORel w o o' := by
  rcases hr with _ | ⟨ha, _ | ⟨_, _⟩⟩
  · simp [endOut] at h
  · rename_i a a'
    cases ha with
    | same => exact ⟨o, h, ORel.refl _ _⟩
    | @range lo hi lo' hi' hlo hhi =>
      simp only [endOut, Option.some.injEq] at h ⊢
      subst h
      refine ⟨_, rfl, .val ?_⟩
      cases upper
      · exact hlo
      · exact hhi
    | list _ _ => simp [endOut] at h
    | inst _ => simp [endOut] at h
    | keyed _ _ _ _ _ => simp [endOut] at h
  · simp [endOut] at h

theorem memberOut_sim {w : World} {vs vs' : List Value} {o : Outcome}
    (hr : List.Forall₂ (VRel w) vs vs') (h : memberOut vs = some o) :
    ∃ o', memberOut vs' = some o' ∧ ORel w o o' := by
  rcases hr with _ | ⟨hx, _ | ⟨hr', _ | ⟨_, _⟩⟩⟩
  · simp [memberOut] at h
  · simp [memberOut] at h
  · refine ⟨o, ?_, ORel.refl _ _⟩
    rw [← h]
    rename_i x x' r r'
    cases hr' with
    | same =>
      cases r with
      | range lo hi =>
        simp only [memberOut]
        rw [opCmp_rel .same hx, opCmp_rel hx .same]
      | _ => rfl
    | range hlo hhi =>
      simp only [memberOut]
      rw [opCmp_rel hlo hx, opCmp_rel hx hhi]
    | list _ _ => rfl
    | inst _ => rfl
    | keyed _ _ _ _ _ => rfl
  · simp [memberOut] at h

/-- Related lists of thunks, index by index. -/
def ThunksRel (w : World) (ts ts' : List Thunk) : Prop :=
  ts.length = ts'.length ∧ ∀ (k : Nat) t t', ts[k]? = some t → ts'[k]? = some t' → TRel w t t'

theorem thunksRel_append {w : World} {a a' b b' : List Thunk} (ha : ThunksRel w a a')
    (hb : ThunksRel w b b') : ThunksRel w (a ++ b) (a' ++ b') := by
  refine ⟨by simp [ha.1, hb.1], fun k t t' h1 h2 => ?_⟩
  by_cases hk : k < a.length
  · rw [List.getElem?_append_left hk] at h1
    rw [List.getElem?_append_left (by rw [← ha.1]; exact hk)] at h2
    exact ha.2 k t t' h1 h2
  · rw [List.getElem?_append_right (by omega)] at h1
    rw [List.getElem?_append_right (by rw [← ha.1]; omega), ← ha.1] at h2
    exact hb.2 _ t t' h1 h2

theorem thunksRel_take {w : World} {a a' : List Thunk} (ha : ThunksRel w a a') (n : Nat) :
    ThunksRel w (a.take n) (a'.take n) := by
  refine ⟨by simp [ha.1], fun k t t' h1 h2 => ?_⟩
  rw [List.getElem?_take] at h1 h2
  by_cases hk : k < n
  · simp only [hk, ↓reduceIte] at h1 h2
    exact ha.2 k t t' h1 h2
  · simp [hk] at h1

theorem appendOut_sim {w : World} {vs vs' : List Value} {o : Outcome}
    (hr : List.Forall₂ (VRel w) vs vs') (h : appendOut vs = some o) :
    ∃ o', appendOut vs' = some o' ∧ ORel w o o' := by
  rcases hr with _ | ⟨ha, _ | ⟨hb, _ | ⟨_, _⟩⟩⟩
  · simp [appendOut] at h
  · simp [appendOut] at h
  · rename_i a a' b b'
    simp only [appendOut] at h ⊢
    cases hal : a.asList? with
    | none => rw [hal] at h; simp at h
    | some x =>
      cases hbl : b.asList? with
      | none => rw [hal, hbl] at h; simp at h
      | some y =>
        rw [hal, hbl] at h
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨x', hx', hxl, hxr⟩ := VRel.asList_some ha hal
        obtain ⟨y', hy', hyl, hyr⟩ := VRel.asList_some hb hbl
        rw [hx', hy']
        simp only [Option.bind_some, Option.map_some]
        have hrel := thunksRel_append ⟨hxl, hxr⟩ ⟨hyl, hyr⟩
        exact ⟨_, rfl, .val (.list hrel.1 hrel.2)⟩
  · simp [appendOut] at h

theorem topOut_sim {w : World} {c c' : Ctx} {Φ Ψ : Frame} {vs vs' : List Value} {o : Outcome}
    (hr : List.Forall₂ (VRel w) vs vs') (h : topOut c Φ vs = some o) :
    ∃ o', topOut c' Ψ vs' = some o' ∧ ORel w o o' := by
  rcases hr with _ | ⟨hl, _ | ⟨hn, _ | ⟨_, _⟩⟩⟩
  · simp [topOut] at h
  · simp [topOut] at h
  · rename_i l l' n n'
    cases n with
    | num _ | radical _ _ =>
      rw [VRel.eq_of_view hn (by simp [view])]
      simp only [topOut, Value.countMagnitude, Option.bind_some] at h ⊢
      cases hll : l.asList? with
      | none => rw [hll] at h; simp at h
      | some ts =>
        rw [hll] at h
        obtain ⟨ts', hts', htl, htr⟩ := VRel.asList_some hl hll
        rw [hts']
        simp only [Option.map_some, Option.some.injEq] at h ⊢
        subst h
        refine ⟨_, rfl, ?_⟩
        split
        · rename_i hcount
          have hrel := thunksRel_take (w := w) ⟨htl, htr⟩ hcount.choose
          exact .val (.list hrel.1 hrel.2)
        · exact .violation fun hp => absurd hp (raise_not_present (by simp))
    | _ => simp [topOut, Value.countMagnitude] at h
  · simp [topOut] at h

/-! ## `lookup` -/

theorem partMatches_rel {w : World} {a a' : Value} (h : VRel w a a') (s : Sc) :
    partMatches a s ↔ partMatches a' s := by
  cases h with
  | same => exact Iff.rfl
  | range ha hb => simp only [partMatches, scOf, VRel.view ha, VRel.view hb]
  | list _ _ => simp [partMatches, scOf, view]
  | inst _ => simp [partMatches, scOf, view]
  | keyed _ _ _ _ _ => simp [partMatches, scOf, view]

theorem keyMatches_rel {w : World} :
    ∀ {ks ks' : List Value} {ss : List Sc}, ks.length = ks'.length →
      (∀ (n : Nat) a a', ks[n]? = some a → ks'[n]? = some a' → VRel w a a') →
      (List.Forall₂ partMatches ks ss ↔ List.Forall₂ partMatches ks' ss)
  | [], [], _, _, _ => Iff.rfl
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | a :: ks, a' :: ks', [], _, _ => by simp
  | a :: ks, a' :: ks', s :: ss, hl, hv => by
    simp only [List.forall₂_cons]
    rw [partMatches_rel (hv 0 a a' rfl rfl) s,
      keyMatches_rel (by simpa using hl) (fun n x x' h1 h2 => hv (n + 1) x x' h1 h2)]

theorem lookup_keyed {w : World} {rows rows' : List (Instance × List Value)} {ss : List Sc}
    (hl : rows.length = rows'.length)
    (hi : ∀ (k : Nat) r r', rows[k]? = some r → rows'[k]? = some r' → IRel w r.1 r'.1)
    (hn : ∀ (k : Nat) r r', rows[k]? = some r → rows'[k]? = some r' → r.2.length = r'.2.length)
    (hv : ∀ (k : Nat) r r' (n : Nat) x x', rows[k]? = some r → rows'[k]? = some r' →
      r.2[n]? = some x → r'.2[n]? = some x' → VRel w x x')
    (hd : Distinct rows) :
    ((∃ r key, (r, key) ∈ rows ∧ List.Forall₂ partMatches key ss) ↔
      (∃ r key, (r, key) ∈ rows' ∧ List.Forall₂ partMatches key ss)) ∧
    ∀ r key r' key', (r, key) ∈ rows → List.Forall₂ partMatches key ss → (r', key') ∈ rows' →
      List.Forall₂ partMatches key' ss → IRel w r r' := by
  have hm : ∀ (k : Nat) x x', rows[k]? = some x → rows'[k]? = some x' →
      (List.Forall₂ partMatches x.2 ss ↔ List.Forall₂ partMatches x'.2 ss) :=
    fun k x x' h1 h2 => keyMatches_rel (hn k x x' h1 h2) (fun n a a' h3 h4 => hv k x x' n a a' h1 h2 h3 h4)
  have hsome : ∀ (k : Nat) x, rows[k]? = some x → ∃ x', rows'[k]? = some x' := by
    intro k x h1
    have hk : k < rows'.length := by rw [← hl]; exact (List.getElem?_eq_some_iff.mp h1).1
    exact ⟨_, List.getElem?_eq_getElem hk⟩
  have hsome' : ∀ (k : Nat) x', rows'[k]? = some x' → ∃ x, rows[k]? = some x := by
    intro k x h1
    have hk : k < rows.length := by rw [hl]; exact (List.getElem?_eq_some_iff.mp h1).1
    exact ⟨_, List.getElem?_eq_getElem hk⟩
  refine ⟨⟨fun ⟨r, key, hmem, hmt⟩ => ?_, fun ⟨r', key', hmem, hmt⟩ => ?_⟩, ?_⟩
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
    obtain ⟨x', hx'⟩ := hsome k _ hk
    exact ⟨x'.1, x'.2, List.mem_of_getElem? hx', (hm k _ x' hk hx').mp hmt⟩
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
    obtain ⟨x, hx⟩ := hsome' k _ hk
    exact ⟨x.1, x.2, List.mem_of_getElem? hx, (hm k x _ hx hk).mpr hmt⟩
  · intro r key r' key' hmem hmt hmem' hmt'
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
    obtain ⟨k', hk'⟩ := List.mem_iff_getElem?.mp hmem'
    obtain ⟨y, hy⟩ := hsome' k' _ hk'
    have hmy : List.Forall₂ partMatches y.2 ss := (hm k' y _ hy hk').mpr hmt'
    have hkk : k = k' := by
      by_contra hne
      have hp := List.pairwise_iff_getElem.mp hd
      have hkl : k < rows.length := (List.getElem?_eq_some_iff.mp hk).1
      have hkl' : k' < rows.length := (List.getElem?_eq_some_iff.mp hy).1
      have e1 : rows[k] = (r, key) := (List.getElem?_eq_some_iff.mp hk).2
      have e2 : rows[k'] = y := (List.getElem?_eq_some_iff.mp hy).2
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := hp k k' hkl hkl' hlt
        rw [e1, e2] at this
        exact this ⟨ss, hmt, hmy⟩
      · have := hp k' k hkl' hkl hlt
        rw [e1, e2] at this
        exact this ⟨ss, hmy, hmt⟩
    subst hkk
    exact hi k (r, key) (r', key') hk hk'

theorem lookupOut_sim {w : World} {c c' : Ctx} {Φ Ψ : Frame} {vs vs' : List Value} {o : Outcome}
    (hr : List.Forall₂ (VRel w) vs vs') (h : lookupOut c Φ vs = some o) :
    ∃ o', lookupOut c' Ψ vs' = some o' ∧ ORel w o o' := by
  rcases hr with _ | ⟨ht, hks⟩
  · simp [lookupOut] at h
  rename_i tb tb' ks ks'
  have hks' : ks' = ks := by
    apply forall₂_eq_of_view hks
    intro v hv
    cases tb with
    | keyed rows =>
      simp only [lookupOut] at h
      cases hm : ks.mapM scOf with
      | none => rw [hm] at h; simp at h
      | some ss =>
        have hs := mapM_isSome (f := scOf) (by rw [hm]; rfl) v hv
        intro hn
        simp [scOf, hn] at hs
    | _ => simp [lookupOut] at h
  subst ks'
  cases tb with
  | keyed rows =>
    simp only [lookupOut] at h
    cases hm : ks.mapM scOf with
    | none => rw [hm] at h; simp at h
    | some ss =>
      rw [hm] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      cases ht with
      | same =>
        simp only [lookupOut, hm, Option.map_some]
        refine ⟨_, rfl, ?_⟩
        split
        · exact ORel.refl _ _
        · exact ORel.violation fun hp => absurd hp (raise_not_present (by simp))
      | @keyed _ rows' hl hi hn hv hd =>
        simp only [lookupOut, hm, Option.map_some]
        obtain ⟨hiff, huniq⟩ := lookup_keyed (ss := ss) hl hi hn hv hd
        refine ⟨_, rfl, ?_⟩
        by_cases hx : ∃ r key, (r, key) ∈ rows ∧ List.Forall₂ partMatches key ss
        · have hx' := hiff.mp hx
          rw [dite_eq_left_of_eq_true (eq_true hx), dite_eq_left_of_eq_true (eq_true hx')]
          obtain ⟨key, hmem, hmt⟩ := hx.choose_spec
          obtain ⟨key', hmem', hmt'⟩ := hx'.choose_spec
          exact .val (.inst (huniq _ _ _ _ hmem hmt hmem' hmt'))
        · have hx' : ¬ ∃ r key, (r, key) ∈ rows' ∧ List.Forall₂ partMatches key ss :=
            fun h' => hx (hiff.mpr h')
          rw [dite_eq_right_of_eq_false (eq_false hx), dite_eq_right_of_eq_false (eq_false hx')]
          exact ORel.violation fun hp => absurd hp (raise_not_present (by simp))
  | _ => simp [lookupOut] at h

end QuerySimStepStrict

end Lemma.Ir
