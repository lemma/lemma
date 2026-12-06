module
public import Proofs.QuerySimStepBasic

/-! Helpers of the list rules of a place, followed from a source world into a target world (P4 of
the simulation, RFC-violations §7): lists related element by element, the places of the elements
of a list, the target memo of those places, strict operators under related operands, and the
operator functions `keep`, `sortThunks`, `foldOut`, `sumOut` and `productOut` under related
values. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QuerySimStepList

open QuerySimStepBasic

/-! ## Lists related element by element -/

theorem forall₂_idx {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') : ∀ (k : Nat) x y, l[k]? = some x → l'[k]? = some y → R x y := by
  induction h with
  | nil => intro k x y hx; simp at hx
  | cons hab _ ih =>
    intro k x y hx hy
    cases k with
    | zero => simp at hx hy; subst hx; subst hy; exact hab
    | succ k => exact ih k x y (by simpa using hx) (by simpa using hy)

theorem forall₂_of_idx {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, l.length = l'.length →
      (∀ (k : Nat) x y, l[k]? = some x → l'[k]? = some y → R x y) → List.Forall₂ R l l'
  | [], [], _, _ => .nil
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: l, b :: l', hl, h =>
    .cons (h 0 a b rfl rfl)
      (forall₂_of_idx (by simpa using hl) (fun k x y hx hy => h (k + 1) x y hx hy))

theorem forall₂_append {α β : Type} {R : α → β → Prop} {a c : List α} {b d : List β}
    (h₁ : List.Forall₂ R a b) (h₂ : List.Forall₂ R c d) : List.Forall₂ R (a ++ c) (b ++ d) :=
  List.rel_append h₁ h₂

theorem forall₂_get {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {k : Nat} {x : α} (hx : l[k]? = some x) :
    ∃ y, l'[k]? = some y ∧ R x y := by
  have hk : k < l'.length := by
    rw [← h.length_eq]; exact (List.getElem?_eq_some_iff.mp hx).1
  exact ⟨l'[k], List.getElem?_eq_getElem hk, forall₂_idx h k x _ hx (List.getElem?_eq_getElem hk)⟩

theorem forall₂_get' {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {k : Nat} {y : β} (hy : l'[k]? = some y) :
    ∃ x, l[k]? = some x ∧ R x y := by
  have hk : k < l.length := by
    rw [h.length_eq]; exact (List.getElem?_eq_some_iff.mp hy).1
  exact ⟨l[k], List.getElem?_eq_getElem hk, forall₂_idx h k _ y (List.getElem?_eq_getElem hk) hy⟩

/-- A list value of related thunks. -/
theorem vrel_list {w : World} {ts ts' : List Thunk} (h : List.Forall₂ (TRel w) ts ts') :
    VRel w (.list ts) (.list ts') :=
  .list h.length_eq (forall₂_idx h)

/-- The elements of related lists. -/
theorem vrel_asList {w : World} {v v' : Value} {ts : List Thunk} (h : VRel w v v')
    (hv : v.asList? = some ts) :
    ∃ ts', v'.asList? = some ts' ∧ List.Forall₂ (TRel w) ts ts' := by
  obtain ⟨ts', hv', hl, hr⟩ := VRel.asList_some h hv
  exact ⟨ts', hv', forall₂_of_idx hl hr⟩

/-! ## Places of the elements of a list -/

theorem mem_elementPlaces {op e : Expr} {Φ : Frame} {ts : List Thunk} {r : Place}
    (h : r ∈ elementPlaces op Φ ts e) :
    ∃ j t, ts[j]? = some t ∧ r = ⟨Φ.extend op t (j + 1), e⟩ := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
  simp only [elementPlaces, List.getElem?_mapIdx, Option.map_eq_some_iff] at hj
  obtain ⟨t, ht, rfl⟩ := hj
  exact ⟨j, t, ht, rfl⟩

theorem extend_ne (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) : Φ.extend op t j ≠ Φ := by
  intro h
  have := congrArg (fun F : Frame => F.bound.length) h
  simp [Frame.extend, Frame.bound] at this

theorem extend_positions (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) :
    (Φ.extend op t j).positions = j :: Φ.positions := by
  simp [Frame.extend, Frame.positions, Frame.bound]

/-- The places of the elements of related lists, index by index. -/
def EpR (w : World) (op e : Expr) (Φ Ψ : Frame) (ts ts' : List Thunk) (p p' : Place) : Prop :=
  ∃ j t t', ts[j]? = some t ∧ ts'[j]? = some t' ∧ TRel w t t' ∧
    p = ⟨Φ.extend op t (j + 1), e⟩ ∧ p' = ⟨Ψ.extend op t' (j + 1), e⟩

theorem EpR.prel {w : World} {op e : Expr} {Φ Ψ : Frame} {ts ts' : List Thunk} {p p' : Place}
    (hΦ : FRel w Φ Ψ) (h : EpR w op e Φ Ψ ts ts' p p') : PRel w p p' := by
  obtain ⟨j, t, t', -, -, htr, rfl, rfl⟩ := h
  exact ⟨rfl, .keep hΦ htr⟩

theorem ep_forall₂ {w : World} {op e : Expr} {Φ Ψ : Frame} {ts ts' : List Thunk}
    (h : List.Forall₂ (TRel w) ts ts') :
    List.Forall₂ (EpR w op e Φ Ψ ts ts') (elementPlaces op Φ ts e) (elementPlaces op Ψ ts' e) := by
  refine forall₂_of_idx (by simp [elementPlaces, h.length_eq]) ?_
  intro k p p' hp hp'
  simp only [elementPlaces, List.getElem?_mapIdx, Option.map_eq_some_iff] at hp hp'
  obtain ⟨t, ht, rfl⟩ := hp
  obtain ⟨t', ht', rfl⟩ := hp'
  exact ⟨k, t, t', ht, ht', forall₂_idx h k t t' ht ht', rfl, rfl⟩

/-! ## The target memo of a list and the places of its elements -/

/-- The target memo of the list place `L'` (its outcome `oL`) and of the places of the elements of a
related list: each the target outcome (`tgt`) of the outcome of the source place at the same
position, when that source place is read (`src`). -/
noncomputable def emem (w : World) (Φ : Frame) (op : Expr) (ts : List Thunk) (src : List Place)
    (M : Memo) (L' : Place) (oL : Outcome) : Memo := fun r =>
  if r = L' then some oL else
    match r.frame.positions with
    | p :: _ => (ts[p - 1]?).bind fun t =>
        if (⟨Φ.extend op t p, r.expr⟩ : Place) ∈ src then
          (M ⟨Φ.extend op t p, r.expr⟩).map (tgt w r)
        else none
    | [] => none

theorem emem_L (w : World) (Φ : Frame) (op : Expr) (ts : List Thunk) (src : List Place)
    (M : Memo) (L' : Place) (oL : Outcome) : emem w Φ op ts src M L' oL L' = some oL := by
  simp [emem]

theorem emem_at {w : World} {Φ Ψ : Frame} {op e : Expr} {ts : List Thunk} {src : List Place}
    {M : Memo} {l : Expr} {oL : Outcome} {j : Nat} {t t' : Thunk} (ht : ts[j]? = some t)
    (hs : (⟨Φ.extend op t (j + 1), e⟩ : Place) ∈ src) :
    emem w Φ op ts src M ⟨Ψ, l⟩ oL ⟨Ψ.extend op t' (j + 1), e⟩ =
      (M ⟨Φ.extend op t (j + 1), e⟩).map (tgt w ⟨Ψ.extend op t' (j + 1), e⟩) := by
  have hne : (⟨Ψ.extend op t' (j + 1), e⟩ : Place) ≠ ⟨Ψ, l⟩ := by
    intro h
    exact extend_ne Ψ op t' (j + 1) (congrArg Place.frame h)
  simp only [emem, hne, ite_false, extend_positions, Nat.add_sub_cancel, ht, Option.bind_some,
    hs, ite_true]

/-- The target memo gives outcomes that the target places may have. -/
theorem emem_hr {w : World} {Φ Ψ : Frame} {op e : Expr} {ts ts' : List Thunk} {src : List Place}
    {M : Memo} {l : Expr} {oL : Outcome} (hmL : MayOut w ⟨Ψ, l⟩ oL)
    (hl : ts.length = ts'.length)
    (hcov : ∀ j t t', ts[j]? = some t → ts'[j]? = some t' →
      (⟨Φ.extend op t (j + 1), e⟩ : Place) ∈ src → ∀ o,
      M ⟨Φ.extend op t (j + 1), e⟩ = some o → Covered w ⟨Ψ.extend op t' (j + 1), e⟩ o)
    (rs' : List Place) (hrs : ∀ r ∈ rs', r = ⟨Ψ, l⟩ ∨ r ∈ elementPlaces op Ψ ts' e) :
    ∀ r ∈ rs', ∀ x, emem w Φ op ts src M ⟨Ψ, l⟩ oL r = some x → MayOut w r x := by
  intro r hr x hx
  rcases hrs r hr with rfl | hr
  · rw [emem_L] at hx
    cases hx
    exact hmL
  · obtain ⟨j, t', ht', rfl⟩ := mem_elementPlaces hr
    have hj : j < ts.length := by rw [hl]; exact (List.getElem?_eq_some_iff.mp ht').1
    have ht : ts[j]? = some ts[j] := List.getElem?_eq_getElem hj
    by_cases hs : (⟨Φ.extend op ts[j] (j + 1), e⟩ : Place) ∈ src
    · rw [emem_at ht hs, Option.map_eq_some_iff] at hx
      obtain ⟨o, ho, rfl⟩ := hx
      exact (tgt_spec (hcov j _ t' ht ht' hs o ho)).1
    · have hne : (⟨Ψ.extend op t' (j + 1), e⟩ : Place) ≠ ⟨Ψ, l⟩ := by
        intro h
        exact extend_ne Ψ op t' (j + 1) (congrArg Place.frame h)
      simp [emem, hne, extend_positions, ht, hs] at hx

/-! ## Reading related places -/

/-- Places read in the source, related to target places that give the target outcomes of theirs:
the target reads them all, with target outcomes related by `TgtRel`. -/
theorem gets_rel {w : World} {M M' : Memo} {R : Place → Place → Prop} :
    ∀ {ps ps' : List Place} {os : List Outcome}, Gets M ps os → List.Forall₂ R ps ps' →
      (∀ p p' o, R p p' → p ∈ ps → M p = some o → M' p' = some (tgt w p' o) ∧ Covered w p' o) →
      ∃ os', Gets M' ps' os' ∧ List.Forall₂ (fun o o' => ∃ p' ∈ ps', TgtRel w p' o o') os os'
  | _, _, _, .nil, .nil, _ => ⟨[], .nil, .nil⟩
  | _, _, _, .cons hm hg, .cons hR hrest, hM => by
    obtain ⟨hm', hc⟩ := hM _ _ _ hR List.mem_cons_self hm
    obtain ⟨os', hg', hf⟩ := gets_rel hg hrest
      (fun p p' o hR' hp ho => hM p p' o hR' (List.mem_cons_of_mem _ hp) ho)
    refine ⟨_ :: os', .cons hm' hg', .cons ⟨_, List.mem_cons_self, (tgt_spec hc).2⟩ ?_⟩
    exact hf.imp fun a b ⟨p', hp', h⟩ => ⟨p', List.mem_cons_of_mem _ hp', h⟩

/-- A junction over related places: the same reads, related, with outcomes related by `JRel`. -/
theorem gj_rel {w : World} {M M' : Memo} {R : Place → Place → Prop} {b : Bool} :
    ∀ {ps ps' rs : List Place} {os : List Outcome}, GetJunction M b ps rs os →
      List.Forall₂ R ps ps' →
      (∀ p p' o, R p p' → p ∈ rs → M p = some o → M' p' = some (tgt w p' o) ∧ Covered w p' o) →
      ∃ rs' os', GetJunction M' b ps' rs' os' ∧ List.Forall₂ (JRel w) os os' ∧
        List.Forall₂ R rs rs'
  | _, _, _, _, .nil, .nil, _ => ⟨[], [], .nil, .nil, .nil⟩
  | _, _ :: _, _, _, .hit hm hd, .cons hR _, hM => by
    obtain ⟨hm', hc⟩ := hM _ _ _ hR List.mem_cons_self hm
    have hj := JRel.of_tgt (tgt_spec hc).2
    exact ⟨_, _, .hit hm' (by rw [← hj.isBool]; exact hd), .cons hj .nil, .cons hR .nil⟩
  | _, _ :: _, _, _, .next hm hd hg, .cons hR hrest, hM => by
    obtain ⟨hm', hc⟩ := hM _ _ _ hR List.mem_cons_self hm
    have hj := JRel.of_tgt (tgt_spec hc).2
    obtain ⟨rs', os', hg', hf, hfr⟩ := gj_rel hg hrest
      (fun p p' o hR' hp ho => hM p p' o hR' (List.mem_cons_of_mem _ hp) ho)
    exact ⟨_, _, .next hm' (by rw [← hj.isBool]; exact hd) hg', .cons hj hf, .cons hR hfr⟩

/-- The target memo of a list and its elements, for places of related elements read in the source. -/
theorem emem_rel {w : World} {Φ Ψ : Frame} {op e : Expr} {ts ts' : List Thunk} {src : List Place}
    {M : Memo} {l : Expr} {oL : Outcome}
    (hcov : ∀ r ∈ src, ∀ o, M r = some o → ∀ r', PRel w r r' → Covered w r' o)
    (hΦ : FRel w Φ Ψ) :
    ∀ p p' o, EpR w op e Φ Ψ ts ts' p p' → p ∈ src → M p = some o →
      emem w Φ op ts src M ⟨Ψ, l⟩ oL p' = some (tgt w p' o) ∧ Covered w p' o := by
  rintro p p' o ⟨j, t, t', ht, ht', htr, rfl, rfl⟩ hp ho
  refine ⟨by rw [emem_at ht hp, ho]; rfl, hcov _ hp o ho _ ⟨rfl, .keep hΦ htr⟩⟩

/-! ## Strict operators -/

theorem jrel_val {w : World} {v : Value} {o' : Outcome} (h : JRel w (.val v) o')
    (hv : o'.IsVal = true) : ∃ v', o' = .val v' ∧ VRel w v v' := by
  rcases h with h | ⟨hp, -⟩
  · cases h with
    | val h => exact ⟨_, rfl, h⟩
  · obtain ⟨s, hs, -⟩ := hp
    cases o' with
    | val _ => simp [Outcome.sources] at hs
    | violation _ _ => simp [Outcome.IsVal] at hv

theorem mapM_value_exists : ∀ {os : List Outcome}, os.all Outcome.IsVal = true →
    ∃ vs, os.mapM Outcome.value? = some vs
  | [], _ => ⟨[], rfl⟩
  | o :: os, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨vs, hvs⟩ := mapM_value_exists h.2
    cases o with
    | val v => exact ⟨v :: vs, by simp [List.mapM_cons, Outcome.value?, hvs]⟩
    | violation _ _ => simp [Outcome.IsVal] at h

theorem mapM_value_rel {w : World} : ∀ {os os' : List Outcome}, List.Forall₂ (JRel w) os os' →
    ∀ {vs vs'}, os.mapM Outcome.value? = some vs → os'.mapM Outcome.value? = some vs' →
      List.Forall₂ (VRel w) vs vs'
  | [], [], .nil, vs, vs', h, h' => by
    simp at h h'; subst h; subst h'; exact .nil
  | o :: os, o' :: os', .cons hj hr, vs, vs', h, h' => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h h'
    obtain ⟨v, hv, us, hus, rfl⟩ := h
    obtain ⟨v', hv', us', hus', rfl⟩ := h'
    cases o with
    | violation _ _ => simp [Outcome.value?] at hv
    | val x =>
      cases o' with
      | violation _ _ => simp [Outcome.value?] at hv'
      | val x' =>
        simp only [Outcome.value?, Option.some.injEq] at hv hv'
        subst hv; subst hv'
        obtain ⟨y, hy, hxy⟩ := jrel_val hj rfl
        cases hy
        exact .cons hxy (mapM_value_rel hr hus hus')

theorem mapM_value_val : ∀ {os : List Outcome} {vs : List Value},
    os.mapM Outcome.value? = some vs → os = vs.map Outcome.val
  | [], vs, h => by simp at h; subst h; rfl
  | o :: os, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, hv, us, hus, rfl⟩ := h
    cases o with
    | violation _ _ => simp [Outcome.value?] at hv
    | val x =>
      simp only [Outcome.value?, Option.some.injEq] at hv
      subst hv
      rw [mapM_value_val hus]
      rfl

/-- A strict operator under operands related by `JRel`: a related outcome when the operation on
related values gives one; otherwise the target outcome has a `present` source, while every source
operand is a value. -/
theorem strict_sim {w : World} {os os' : List Outcome} (hR : List.Forall₂ (JRel w) os os')
    {f f' : List Value → Option Outcome} {o : Outcome} (ho : strict os f = some o)
    (hf : ∀ vs vs', os.mapM Outcome.value? = some vs → List.Forall₂ (VRel w) vs vs' →
      f vs = some o → ∃ o', f' vs' = some o' ∧ ORel w o o') :
    ∃ o', strict os' f' = some o' ∧
      (ORel w o o' ∨ (o'.HasPresent ∧ ∃ vs, os.mapM Outcome.value? = some vs ∧ f vs = some o)) := by
  unfold strict at ho ⊢
  by_cases hv : os.all Outcome.IsVal = true
  · simp only [hv, ↓reduceIte] at ho
    obtain ⟨vs, hvs⟩ := mapM_value_exists hv
    rw [hvs, Option.bind_some] at ho
    by_cases hv' : os'.all Outcome.IsVal = true
    · simp only [hv', ↓reduceIte]
      obtain ⟨vs', hvs'⟩ := mapM_value_exists hv'
      rw [hvs', Option.bind_some]
      obtain ⟨o', ho', hor⟩ := hf vs vs' hvs (mapM_value_rel hR hvs hvs') ho
      exact ⟨o', ho', Or.inl hor⟩
    · simp only [hv', ↓reduceIte, Bool.false_eq_true]
      obtain ⟨o', ho'⟩ := combined_isSome' hv'
      refine ⟨o', ho', Or.inr ⟨?_, vs, hvs, ho⟩⟩
      simp only [List.all_eq_true, not_forall] at hv'
      obtain ⟨x', hx', hxv⟩ := hv'
      obtain ⟨x, hx, hj⟩ := forall₂_mem_right hR hx'
      rcases hj with hj | ⟨hp, -⟩
      · have hxval : x.IsVal = true := List.all_eq_true.mp hv x hx
        cases hj with
        | val _ => simp [Outcome.IsVal] at hxv
        | violation _ => simp [Outcome.IsVal] at hxval
      · exact (combined_hasPresent ho').mpr ⟨x', hx', hp⟩
  · simp only [hv, ↓reduceIte, Bool.false_eq_true] at ho
    have hv' : ¬ os'.all Outcome.IsVal = true := by
      intro hall
      simp only [List.all_eq_true, not_forall] at hv
      obtain ⟨x, hx, hxv⟩ := hv
      obtain ⟨x', hx', hj⟩ := forall₂_mem_left hR hx
      have := (jrel_isVal hj (by simpa using hxv)).1
      rw [List.all_eq_true.mp hall x' hx'] at this
      cases this
    simp only [hv', ↓reduceIte, Bool.false_eq_true]
    obtain ⟨o', ho'⟩ := combined_isSome' hv'
    refine ⟨o', ho', Or.inl ?_⟩
    obtain ⟨S, hS, rfl⟩ := combined_violation ho
    obtain ⟨S', hS', rfl⟩ := combined_violation ho'
    refine .violation fun hp => ?_
    obtain ⟨x, hx, hxp⟩ := (combined_hasPresent ho).mp hp
    obtain ⟨x', hx', hj⟩ := forall₂_mem_left hR hx
    have hxv : x.IsVal = false := by
      cases x with
      | val v => obtain ⟨s, hs, -⟩ := hxp; simp [Outcome.sources] at hs
      | violation _ _ => rfl
    exact (combined_hasPresent ho').mpr ⟨x', hx', (jrel_isVal hj hxv).2 hxp⟩

/-- `TgtRel` at some place gives `JRel`. -/
theorem jrel_of_ex {w : World} {ps : List Place} {o o' : Outcome}
    (h : ∃ p' ∈ ps, TgtRel w p' o o') : JRel w o o' := by
  obtain ⟨p', -, h⟩ := h
  exact JRel.of_tgt h

/-! ## Values of operators -/

theorem scOf_rel {w : World} {v v' : Value} (h : VRel w v v') : scOf v = scOf v' := by
  simp [scOf, VRel.view h]

theorem isTrue_rel {w : World} {v v' : Value} (h : VRel w v v') : v.IsTrue = v'.IsTrue := by
  cases h <;> rfl

theorem keep_rel {w : World} : ∀ {ts ts' : List Thunk} {vs vs' : List Value},
    List.Forall₂ (TRel w) ts ts' → List.Forall₂ (VRel w) vs vs' →
      List.Forall₂ (TRel w) (keep ts vs) (keep ts' vs')
  | [], [], _, _, .nil, _ => by simp [keep]
  | _ :: _, _ :: _, [], [], .cons _ _, .nil => by simp [keep]
  | t :: ts, t' :: ts', v :: vs, v' :: vs', .cons ht hts, .cons hv hvs => by
    have ih := keep_rel hts hvs
    have he : v.IsTrue = v'.IsTrue := isTrue_rel hv
    have h1 : keep (t :: ts) (v :: vs) =
        (if v.IsTrue then [t] else []) ++ keep ts vs := by
      simp only [keep, List.zip_cons_cons, List.filterMap_cons]
      split <;> simp_all
    have h2 : keep (t' :: ts') (v' :: vs') =
        (if v'.IsTrue then [t'] else []) ++ keep ts' vs' := by
      simp only [keep, List.zip_cons_cons, List.filterMap_cons]
      split <;> simp_all
    rw [h1, h2, ← he]
    split
    · exact .cons ht ih
    · exact ih

theorem opCmp_congr {a b a' b' : Value} (ha : scOf a = scOf a') (hb : scOf b = scOf b') :
    opCmp a b = opCmp a' b' := by
  simp only [opCmp, ha, hb]

/-- Pairs of a key and an element related: the same operand value, related thunks. -/
def KRel (w : World) (p p' : Value × Thunk) : Prop := scOf p.1 = scOf p'.1 ∧ TRel w p.2 p'.2

theorem insertStable_rel {w : World} (d : Bool) {x x' : Value × Thunk} (hx : KRel w x x') :
    ∀ {l l' : List (Value × Thunk)}, List.Forall₂ (KRel w) l l' →
      List.Forall₂ (KRel w) (insertStable d x l) (insertStable d x' l')
  | [], [], .nil => by simp only [insertStable]; exact .cons hx .nil
  | y :: ys, y' :: ys', .cons hy hys => by
    have hc : opCmp y.1 x.1 = opCmp y'.1 x'.1 := opCmp_congr hy.1 hx.1
    simp only [insertStable, hc]
    split_ifs
    all_goals first
      | exact .cons hy (insertStable_rel d hx hys)
      | exact .cons hx (.cons hy hys)

theorem foldl_insert_rel {w : World} (d : Bool) :
    ∀ {xs xs' : List (Value × Thunk)}, List.Forall₂ (KRel w) xs xs' →
      ∀ {acc acc' : List (Value × Thunk)}, List.Forall₂ (KRel w) acc acc' →
        List.Forall₂ (KRel w) (xs.foldl (fun a x => insertStable d x a) acc)
          (xs'.foldl (fun a x => insertStable d x a) acc')
  | [], [], .nil, _, _, h => h
  | _ :: _, _ :: _, .cons hx hxs, _, _, h => by
    simp only [List.foldl_cons]
    exact foldl_insert_rel d hxs (insertStable_rel d hx h)

theorem zip_krel {w : World} : ∀ {vs vs' : List Value} {ts ts' : List Thunk},
    List.Forall₂ (VRel w) vs vs' → List.Forall₂ (TRel w) ts ts' →
      List.Forall₂ (KRel w) (vs.zip ts) (vs'.zip ts')
  | [], [], _, _, .nil, _ => by simp
  | _ :: _, _ :: _, [], [], .cons _ _, .nil => by simp
  | _ :: _, _ :: _, _ :: _, _ :: _, .cons hv hvs, .cons ht hts => by
    simp only [List.zip_cons_cons]
    exact .cons ⟨scOf_rel hv, ht⟩ (zip_krel hvs hts)

theorem sortThunks_rel {w : World} (d : Bool) {ts ts' : List Thunk} {vs vs' : List Value}
    (hts : List.Forall₂ (TRel w) ts ts') (hvs : List.Forall₂ (VRel w) vs vs') :
    List.Forall₂ (TRel w) (sortThunks d ts vs) (sortThunks d ts' vs') := by
  unfold sortThunks
  have h := foldl_insert_rel d (zip_krel hvs hts) (List.Forall₂.nil (R := KRel w))
  generalize ((vs.zip ts).foldl (fun a x => insertStable d x a) []) = A at h
  generalize ((vs'.zip ts').foldl (fun a x => insertStable d x a) []) = A' at h
  induction h with
  | nil => exact .nil
  | cons hk _ ih => exact .cons hk.2 ih

/-! ## Folds -/

theorem apply_congr (δ : Precision) (op : Op) {vs vs' : List Value}
    (h : vs.mapM view = vs'.mapM view) : Op.apply δ op vs = Op.apply δ op vs' := by
  unfold Op.apply
  rw [h]

theorem cause_not_present (op : Op) (vs : List Value) (c : Cause) :
    c.requirement op vs ≠ .present := by
  cases c <;> simp [Cause.requirement]

theorem foldOut_sim {w : World} {c c' : Ctx} (hδ : c.δ = c'.δ) {Φ Ψ : Frame} {op : Op} :
    ∀ {vs vs' : List Value}, List.Forall₂ (VRel w) vs vs' → ∀ {acc acc' : Value},
      VRel w acc acc' → ∀ {o : Outcome}, foldOut c Φ op acc vs = some o →
        ∃ o', foldOut c' Ψ op acc' vs' = some o' ∧ ORel w o o'
  | [], [], .nil, _, _, ha, o, h => by
    simp only [foldOut, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, .val ha⟩
  | x :: xs, x' :: xs', .cons hx hxs, acc, acc', ha, o, h => by
    have heq : Op.apply c.δ op [acc, x] = Op.apply c'.δ op [acc', x'] := by
      rw [hδ]
      exact apply_congr _ _ (by simp [List.mapM_cons, VRel.view ha, VRel.view hx])
    simp only [foldOut] at h ⊢
    rw [← heq]
    split at h
    · rename_i r _
      exact foldOut_sim hδ hxs .same h
    · rename_i cause _
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, .violation fun hp =>
        absurd hp (raise_not_present (cause_not_present _ _ _))⟩
    · cases h

theorem sumOut_sim {w : World} {c c' : Ctx} (hδ : c.δ = c'.δ) {Φ Ψ : Frame} {ty : Elem}
    {vs vs' : List Value} (hvs : List.Forall₂ (VRel w) vs vs') {o : Outcome}
    (h : sumOut c Φ ty vs = some o) : ∃ o', sumOut c' Ψ ty vs' = some o' ∧ ORel w o o' := by
  unfold sumOut at h ⊢
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
  rw [hz, Option.bind_some]
  exact foldOut_sim hδ hvs .same h

theorem productOut_sim {w : World} {c c' : Ctx} (hδ : c.δ = c'.δ) {Φ Ψ : Frame}
    {vs vs' : List Value} (hvs : List.Forall₂ (VRel w) vs vs') {o : Outcome}
    (h : productOut c Φ vs = some o) : ∃ o', productOut c' Ψ vs' = some o' ∧ ORel w o o' := by
  cases hvs with
  | nil =>
    simp only [productOut, Option.some.injEq] at h ⊢
    subst h
    exact ⟨_, rfl, .violation fun hp => absurd hp (raise_not_present (by simp))⟩
  | cons hx hxs => exact foldOut_sim hδ hxs hx h

end QuerySimStepList

end Lemma.Ir
