module
public import Proofs.Veto

public import Proofs.QueryAbsStep
public import Proofs.QueryFix
public import Mathlib.Order.FixedPoints
public import Proofs.CommonRust

/-! The places that may change in a world whose request supplies nothing, as the least fixpoint.

- `step_lose`: the rule of a place over a memo in which some values that are not rigid are replaced
  by outcomes with a `present` source reads some of the same places and gives the same outcome or
  one with a `present` source. A rule either takes such a value as it is, or is strict in it, or
  reads it as a list, an instance or an element, and then has a rule for an outcome with no value.
  A condition is a boolean, which is rigid, so it is kept.
- `mono_mayOut`: in a world whose request supplies nothing, a place that may have an outcome when
  the places `Ch` may change may have it when more places may change, or may have a `present`
  source there. A rule that read a lost value reads a `present` one (`step_lose`); a list operator
  whose list may now change is `changing`; an element is `unknown`.
- `mbp_mono`: so `MayBePresent` is monotone in the places that may change, the operator of
  `World.IsDeepFix` is monotone, and its least fixpoint (Knaster-Tarski) is `chOfA`: `fix_existsA`. -/

@[expose] public section

namespace Lemma.Ir

namespace ChangesMono

open Classical QueryDepthW

/-! ## Memos with lost values -/

/-- `x'` keeps the outcome `x`, or `x` is a value that is not rigid and `x'` has a `present`
source. -/
def LRel (x x' : Outcome) : Prop :=
  x' = x ∨ ((∃ v, x = .val v ∧ ¬ v.Rigid) ∧ x'.HasPresent)

/-- `o'` is `o` or has a `present` source. -/
def Kept (o o' : Outcome) : Prop := o' = o ∨ o'.HasPresent

/-- `M'` relates by `LRel` at every place of `rs` that `M` holds. -/
def LMemo (M M' : Memo) (rs : List Place) : Prop :=
  ∀ ρ ∈ rs, ∀ x, M ρ = some x → ∃ x', M' ρ = some x' ∧ LRel x x'

theorem LRel.kept {x x' : Outcome} (h : LRel x x') : Kept x x' :=
  h.elim Or.inl fun h => Or.inr h.2

theorem LRel.noValue {x x' : Outcome} (h : LRel x x') (hn : x.NoValue) : x' = x := by
  rcases h with h | ⟨⟨v, hv, -⟩, -⟩
  · exact h
  · exact absurd hv (hn v)

theorem LRel.rigid {v : Value} {x' : Outcome} (h : LRel (.val v) x') (hr : v.Rigid) :
    x' = .val v := by
  rcases h with h | ⟨⟨v', hv, hn⟩, -⟩
  · exact h
  · cases hv
    exact absurd hr hn

theorem LRel.bool {b : Bool} {x' : Outcome} (h : LRel (.val (.bool b)) x') :
    x' = .val (.bool b) :=
  h.rigid (Decide.rigid_bool b)

theorem LRel.isBool {x x' : Outcome} (h : LRel x x') (b : Bool) : x.IsBool b = x'.IsBool b := by
  rcases h with rfl | ⟨⟨v, rfl, hn⟩, hp⟩
  · rfl
  · obtain ⟨S, hS, rfl⟩ : ∃ S hS, x' = .violation S hS := by
      cases x' with
      | val v' => exact absurd rfl (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp v')
      | violation S hS => exact ⟨S, hS, rfl⟩
    cases v with
    | bool b' => exact absurd (Decide.rigid_bool b') hn
    | _ => rfl

theorem f2_cases {os os' : List Outcome} (h : List.Forall₂ LRel os os') :
    os' = os ∨ ∃ x' ∈ os', x'.HasPresent := by
  induction h with
  | nil => exact Or.inl rfl
  | @cons x x' xs xs' hx _ ih =>
    rcases hx with rfl | ⟨-, hp⟩
    · rcases ih with rfl | ⟨y, hy, hp⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hp⟩
    · exact Or.inr ⟨x', List.mem_cons_self, hp⟩

theorem f2_any {os os' : List Outcome} (h : List.Forall₂ LRel os os') (b : Bool) :
    os.any (Outcome.IsBool b) = os'.any (Outcome.IsBool b) := by
  induction h with
  | nil => rfl
  | cons hx _ ih => simp only [List.any_cons, hx.isBool b, ih]

/-- A strict operator over related operands. -/
theorem strict_lose {os os' : List Outcome} (h : List.Forall₂ LRel os os')
    {f : List Value → Option Outcome} {o : Outcome} (ho : strict os f = some o) :
    ∃ o', strict os' f = some o' ∧ Kept o o' := by
  rcases f2_cases h with rfl | ⟨x', hx', hp⟩
  · exact ⟨o, ho, Or.inl rfl⟩
  · obtain ⟨o', ho', hp'⟩ := Family.strict_present hx' hp f
    exact ⟨o', ho', Or.inr hp'⟩

/-- `and`, `or` over related operands. -/
theorem junction_lose {os os' : List Outcome} (h : List.Forall₂ LRel os os') {b : Bool}
    {o : Outcome} (ho : junction b os = some o) : ∃ o', junction b os' = some o' ∧ Kept o o' := by
  rcases f2_cases h with rfl | ⟨x', hx', hp⟩
  · exact ⟨o, ho, Or.inl rfl⟩
  · by_cases ha : os'.any (Outcome.IsBool b) = true
    · have ha' : os.any (Outcome.IsBool b) = true := (f2_any h b).trans ha
      unfold junction at ho ⊢
      rw [ite_eq_left_of_eq_true _ _ (eq_true ha')] at ho
      rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
      exact ⟨o, ho, Or.inl rfl⟩
    · have hnv : ¬ os'.all Outcome.IsVal = true := by
        intro hall
        have := List.all_eq_true.mp hall x' hx'
        cases x' with
        | val v => exact Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp v rfl
        | violation => simp [Outcome.IsVal] at this
      obtain ⟨o', ho', -, hp'⟩ := AbsStep.combined_some hnv
      refine ⟨o', ?_, Or.inr (hp'.mpr ⟨x', hx', hp⟩)⟩
      unfold junction
      rw [ite_eq_right_of_eq_false _ _ (eq_false ha),
        ite_eq_right_of_eq_false _ _ (eq_false hnv)]
      exact ho'

/-! ## Reads -/

section Reads

variable {M M' : Memo} {rs : List Place}

theorem gets_lose (hL : LMemo M M' rs) :
    ∀ {ps : List Place} {os : List Outcome}, Gets M ps os → (∀ ρ ∈ ps, ρ ∈ rs) →
      ∃ os', Gets M' ps os' ∧ List.Forall₂ LRel os os' := by
  intro ps os h
  induction h with
  | nil => exact fun _ => ⟨[], .nil, .nil⟩
  | cons hM _ ih =>
    intro hs
    obtain ⟨x', hx', hl⟩ := hL _ (hs _ List.mem_cons_self) _ hM
    obtain ⟨os', hg, hf⟩ := ih fun ρ hρ => hs ρ (List.mem_cons_of_mem _ hρ)
    exact ⟨x' :: os', .cons hx' hg, .cons hl hf⟩

theorem gets_some (hL : LMemo M M' rs) :
    ∀ (ps : List Place), (∀ ρ ∈ ps, ρ ∈ rs ∧ ∃ x, M ρ = some x) → ∃ os', Gets M' ps os'
  | [], _ => ⟨[], .nil⟩
  | ρ :: ps, h => by
    obtain ⟨hρ, x, hx⟩ := h ρ List.mem_cons_self
    obtain ⟨x', hx', -⟩ := hL ρ hρ x hx
    obtain ⟨os', hg⟩ := gets_some hL ps fun ρ' hρ' => h ρ' (List.mem_cons_of_mem _ hρ')
    exact ⟨x' :: os', .cons hx' hg⟩

theorem forces_lose (hL : LMemo M M' rs) {t : Thunk} {rt : List Place} {o : Outcome}
    (h : Forces M t rt o) (hs : ∀ ρ ∈ rt, ρ ∈ rs) : ∃ o', Forces M' t rt o' ∧ LRel o o' := by
  cases h with
  | ready => exact ⟨_, .ready, Or.inl rfl⟩
  | pending hM =>
    obtain ⟨x', hx', hl⟩ := hL _ (hs _ List.mem_cons_self) _ hM
    exact ⟨x', .pending hx', hl⟩

theorem junction_reads_lose (hL : LMemo M M' rs) {b : Bool} :
    ∀ {ps qs : List Place} {os : List Outcome}, GetJunction M b ps qs os →
      (∀ ρ ∈ qs, ρ ∈ rs) → ∃ os', GetJunction M' b ps qs os' ∧ List.Forall₂ LRel os os' := by
  intro ps qs os h
  induction h with
  | nil => exact fun _ => ⟨[], .nil, .nil⟩
  | hit hM hd =>
    intro hs
    obtain ⟨x', hx', hl⟩ := hL _ (hs _ List.mem_cons_self) _ hM
    exact ⟨[x'], .hit hx' (by rw [← hl.isBool]; exact hd), .cons hl .nil⟩
  | next hM hd _ ih =>
    intro hs
    obtain ⟨x', hx', hl⟩ := hL _ (hs _ List.mem_cons_self) _ hM
    obtain ⟨os', hg, hf⟩ := ih fun ρ hρ => hs ρ (List.mem_cons_of_mem _ hρ)
    exact ⟨x' :: os', .next hx' (by rw [← hl.isBool]; exact hd) hg, .cons hl hf⟩

theorem chooses_lose (hL : LMemo M M' rs) :
    ∀ {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr} {qs : List Place} {o : Outcome},
      Chooses M Φ bs d qs o → (∀ ρ ∈ qs, ρ ∈ rs) → ∃ o', Chooses M' Φ bs d qs o' ∧ LRel o o' := by
  intro Φ bs d qs o h
  induction h with
  | default hM =>
    intro hs
    obtain ⟨x', hx', hl⟩ := hL _ (hs _ List.mem_cons_self) _ hM
    exact ⟨x', .default hx', hl⟩
  | isTrue hc hb =>
    intro hs
    obtain ⟨c', hc', hcl⟩ := hL _ (hs _ List.mem_cons_self) _ hc
    rw [hcl.bool] at hc'
    obtain ⟨x', hx', hl⟩ := hL _ (hs _ (by simp)) _ hb
    exact ⟨x', .isTrue hc' hx', hl⟩
  | isFalse hc _ ih =>
    intro hs
    obtain ⟨c', hc', hcl⟩ := hL _ (hs _ List.mem_cons_self) _ hc
    rw [hcl.bool] at hc'
    obtain ⟨o', hr', hl⟩ := ih fun ρ hρ => hs ρ (List.mem_cons_of_mem _ hρ)
    exact ⟨o', .isFalse hc' hr', hl⟩
  | other hc hn =>
    intro hs
    obtain ⟨c', hc', hcl⟩ := hL _ (hs _ List.mem_cons_self) _ hc
    rw [hcl.noValue hn] at hc'
    exact ⟨_, .other hc' hn, Or.inl rfl⟩

theorem finds_lose {c : Ctx} (hL : LMemo M M' rs) {op : Expr} :
    ∀ {Φ : Frame} {cond : Expr} {k : Nat} {ts : List Thunk} {qs : List Place} {o : Outcome},
      Finds c M op Φ cond k ts qs o → (∀ ρ ∈ qs, ρ ∈ rs) →
      ∃ o', Finds c M' op Φ cond k ts qs o' ∧ LRel o o' := by
  intro Φ cond k ts qs o h
  induction h with
  | nil => exact fun _ => ⟨_, .nil, Or.inl rfl⟩
  | isTrue hc hF =>
    intro hs
    obtain ⟨c', hc', hcl⟩ := hL _ (hs _ List.mem_cons_self) _ hc
    rw [hcl.bool] at hc'
    obtain ⟨o', hF', hl⟩ := forces_lose hL hF fun ρ hρ => hs ρ (List.mem_cons_of_mem _ hρ)
    exact ⟨o', .isTrue hc' hF', hl⟩
  | isFalse hc _ ih =>
    intro hs
    obtain ⟨c', hc', hcl⟩ := hL _ (hs _ List.mem_cons_self) _ hc
    rw [hcl.bool] at hc'
    obtain ⟨o', hr', hl⟩ := ih fun ρ hρ => hs ρ (List.mem_cons_of_mem _ hρ)
    exact ⟨o', .isFalse hc' hr', hl⟩
  | other hc hn =>
    intro hs
    obtain ⟨c', hc', hcl⟩ := hL _ (hs _ List.mem_cons_self) _ hc
    rw [hcl.noValue hn] at hc'
    exact ⟨_, .other hc' hn, Or.inl rfl⟩

theorem keys_lose {c : Ctx} (hL : LMemo M M' rs) :
    ∀ {ts : List Thunk} {qs : List Place} {os : List Outcome}, Keys c M ts qs os →
      (∀ ρ ∈ qs, ρ ∈ rs) → ∃ qs' os', Keys c M' ts qs' os' ∧ (∀ ρ ∈ qs', ρ ∈ qs) ∧
        (os' = os ∨ ∃ x' ∈ os', x'.HasPresent) := by
  intro ts qs os h
  induction h with
  | nil => exact fun _ => ⟨[], [], .nil, fun _ h => h, Or.inl rfl⟩
  | @cons t rest j ps rt rr oks os hF hp hk _ ih =>
    intro hs
    obtain ⟨rr', os', hr', hsr, hos⟩ := ih fun ρ hρ => hs ρ (by simp [hρ])
    obtain ⟨x', hF', hl⟩ := forces_lose hL hF fun ρ hρ => hs ρ (by simp [hρ])
    rcases hl with rfl | ⟨-, hp'⟩
    · obtain ⟨oks', hk', hf⟩ := gets_lose hL hk fun ρ hρ => hs ρ (by simp [hρ])
      refine ⟨rt ++ ps ++ rr', _, .cons hF' hp hk' hr', fun ρ hρ => ?_, ?_⟩
      · simp only [List.mem_append] at hρ ⊢
        rcases hρ with (h | h) | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (hsr ρ h)
      · rcases f2_cases hf with rfl | ⟨y, hy, hyp⟩
        · rcases hos with rfl | ⟨y, hy, hyp⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨y, by simp [hy], hyp⟩
        · exact Or.inr ⟨y, by simp [hy], hyp⟩
    · refine ⟨rt ++ rr', _, .none hF' (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp') hr', fun ρ hρ => ?_,
        Or.inr ⟨x', List.mem_cons_self, hp'⟩⟩
      simp only [List.mem_append] at hρ ⊢
      rcases hρ with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (hsr ρ h)
  | none hF hn _ ih =>
    intro hs
    obtain ⟨rr', os', hr', hsr, hos⟩ := ih fun ρ hρ => hs ρ (by simp [hρ])
    obtain ⟨x', hF', hl⟩ := forces_lose hL hF fun ρ hρ => hs ρ (by simp [hρ])
    rw [hl.noValue hn] at hF'
    refine ⟨_, _, .none hF' hn hr', fun ρ hρ => ?_, ?_⟩
    · simp only [List.mem_append] at hρ ⊢
      exact hρ.imp id (hsr ρ)
    · rcases hos with rfl | ⟨y, hy, hyp⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hyp⟩

end Reads

/-- The pairs of the names and the outcomes of the instances that a unit reads, related, without
`present` outcomes, are pairs of the first outcomes. -/
theorem zip_sub : ∀ {os os' : List Outcome}, List.Forall₂ LRel os os' →
    ∀ (names : List (Nat × Nat)) (p : (Nat × Nat) × Outcome), p ∈ names.zip os' →
      ¬ p.2.HasPresent → p ∈ names.zip os
  | _, _, .nil, names, p, hp, _ => by simp at hp
  | _, _, .cons _ _, [], p, hp, _ => by simp at hp
  | _ :: _, _ :: _, .cons hx hr, n :: ns, p, hp, hnp => by
    simp only [List.zip_cons_cons, List.mem_cons] at hp ⊢
    rcases hp with rfl | hp
    · rcases hx with rfl | ⟨-, hpp⟩
      · exact Or.inl rfl
      · exact absurd hpp hnp
    · exact Or.inr (zip_sub hr ns p hp hnp)

theorem sizePlaces_sub {os os' : List Outcome} (h : List.Forall₂ LRel os os')
    (names : List (Nat × Nat)) {ρ : Place} (hρ : ρ ∈ sizePlaces names os') :
    ρ ∈ sizePlaces names os := by
  unfold sizePlaces at hρ ⊢
  obtain ⟨⟨n, y⟩, hp, hf⟩ := List.mem_filterMap.mp hρ
  have hy : ¬ y.HasPresent := by
    intro hpy
    cases y with
    | val v => exact Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpy v rfl
    | violation S hS => simp at hf
  exact List.mem_filterMap.mpr ⟨(n, y), zip_sub h names (n, y) hp hy, hf⟩

theorem sizeOut_present {c : Ctx} {Φ : Frame} {m u : Nat} {x : Outcome} (hp : x.HasPresent) :
    sizeOut c Φ m u x = some x := by
  cases x with
  | val v => exact absurd rfl (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp v)
  | violation S hS => rfl

/-! ## The rule of a place over lost values -/

/-- **A rule over lost values**: over a memo in which values that are not rigid are replaced by
outcomes with a `present` source, the rule of a place in a context whose request supplies nothing
reads some of the places it read and gives the same outcome or one with a `present` source. -/
theorem step_lose {c : Ctx} (hreq : ∀ k, c.req k = none) {M M' : Memo} {π : Place}
    {rs : List Place} {o : Outcome} (h : Step c M π rs o) (hL : LMemo M M' rs) :
    ∃ rs' o', Step c M' π rs' o' ∧ (∀ ρ ∈ rs', ρ ∈ rs) ∧ Kept o o' := by
  have same : ∀ {rs' : List Place} {o' : Outcome}, Step c M' π rs' o' → (∀ ρ ∈ rs', ρ ∈ rs) →
      Kept o o' → ∃ rs' o', Step c M' π rs' o' ∧ (∀ ρ ∈ rs', ρ ∈ rs) ∧ Kept o o' :=
    fun hs hsub hk => ⟨_, _, hs, hsub, hk⟩
  have self : ∀ ρ ∈ rs, ρ ∈ rs := fun _ h => h
  have hd : ∀ {ρ : Place} {ps : List Place}, ρ ∈ ρ :: ps := List.mem_cons_self
  cases h with
  | isVeto read =>
    obtain ⟨x, found, rel⟩ := hL _ hd _ read
    apply same (.isVeto found) self
    rcases rel.kept with eq | lost
    · exact .inl (congrArg Outcome.inspectVeto eq)
    · exact .inr (x.inspectVeto_hasPresent.mpr lost)
  | boolean => exact same .boolean self (Or.inl rfl)
  | number => exact same .number self (Or.inl rfl)
  | text => exact same .text self (Or.inl rfl)
  | self => exact same .self self (Or.inl rfl)
  | apply => exact same .apply self (Or.inl rfl)
  | list => exact same .list self (Or.inl rfl)
  | givenPresent hb hr => exact same (.givenPresent hb hr) self (Or.inl rfl)
  | «name» hD hm hM =>
    obtain ⟨x', hx', hl⟩ := hL _ hd _ hM
    exact same (.name hD hm hx') self hl.kept
  | binder ht hF =>
    obtain ⟨o', hF', hl⟩ := forces_lose hL hF self
    exact same (.binder ht hF') self hl.kept
  | project he hD hm hM =>
    obtain ⟨e', he', hel⟩ := hL _ hd _ he
    rcases hel with rfl | ⟨-, hp⟩
    · obtain ⟨x', hx', hl⟩ := hL _ (by simp) _ hM
      exact same (.project he' hD hm hx') self hl.kept
    · exact same (.projectNone he' (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp)) (by simp) (Or.inr hp)
  | projectNone he hn =>
    obtain ⟨e', he', hel⟩ := hL _ hd _ he
    rw [hel.noValue hn] at he'
    exact same (.projectNone he' hn) self (Or.inl rfl)
  | givenBound hb hF =>
    obtain ⟨o', hF', hl⟩ := forces_lose hL hF self
    exact same (.givenBound hb hF') self hl.kept
  | givenSupplied hb hD hm hr hR =>
    rw [hreq] at hr
    cases hr
  | givenFallback hb hr hM =>
    obtain ⟨x', hx', hl⟩ := hL _ hd _ hM
    exact same (.givenFallback hb hr hx') self hl.kept
  | @unit Φ fs os osS o hg hs ho =>
    obtain ⟨os', hg', hf⟩ := gets_lose hL hg fun ρ hρ => List.mem_append_left _ hρ
    rcases f2_cases hf with rfl | ⟨x', hx', hp⟩
    · obtain ⟨osS', hs', hfS⟩ := gets_lose hL hs fun ρ hρ => List.mem_append_right _ hρ
      obtain ⟨o', ho', hk⟩ := strict_lose (List.rel_append hf hfS) ho
      exact same (.unit hg' hs' ho') self hk
    · obtain ⟨osS', hs'⟩ := gets_some hL _ fun ρ hρ =>
        ⟨List.mem_append_right _ (sizePlaces_sub hf _ hρ),
          AbsStep.gets_mem_left hs (sizePlaces_sub hf _ hρ)⟩
      obtain ⟨o', ho', hp'⟩ := Family.strict_present (List.mem_append_left osS' hx') hp
        (fun vs => unitOut c Φ (fs.map fun f => (f.2.1, f.2.2.1)) (fs.map fun f => f.2.2.2)
          (c.prog.factorsDim (fs.map fun f => ([], f.2.1, f.2.2.1, f.2.2.2))) (vs.drop fs.length))
      refine same (.unit hg' hs' ho') (fun ρ hρ => ?_) (Or.inr hp')
      rcases List.mem_append.mp hρ with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (sizePlaces_sub hf _ h)
  | sizeOf hΦ hD he hM ho =>
    obtain ⟨x', hx', hl⟩ := hL _ hd _ hM
    rcases hl with rfl | ⟨-, hp⟩
    · exact same (.sizeOf hΦ hD he hx' ho) self (Or.inl rfl)
    · exact same (.sizeOf hΦ hD he hx' (sizeOut_present hp)) self (Or.inr hp)
  | prim hg ho =>
    obtain ⟨os', hg', hf⟩ := gets_lose hL hg self
    obtain ⟨o', ho', hk⟩ := strict_lose hf ho
    exact same (.prim hg' ho') self hk
  | range hg ho =>
    obtain ⟨os', hg', hf⟩ := gets_lose hL hg self
    obtain ⟨o', ho', hk⟩ := strict_lose hf ho
    exact same (.range hg' ho') self hk
  | lower hg ho =>
    obtain ⟨os', hg', hf⟩ := gets_lose hL hg self
    obtain ⟨o', ho', hk⟩ := strict_lose hf ho
    exact same (.lower hg' ho') self hk
  | upper hg ho =>
    obtain ⟨os', hg', hf⟩ := gets_lose hL hg self
    obtain ⟨o', ho', hk⟩ := strict_lose hf ho
    exact same (.upper hg' ho') self hk
  | member hg ho =>
    obtain ⟨os', hg', hf⟩ := gets_lose hL hg self
    obtain ⟨o', ho', hk⟩ := strict_lose hf ho
    exact same (.member hg' ho') self hk
  | violate hg ho =>
    obtain ⟨os', hg', hf⟩ := gets_lose hL hg self
    obtain ⟨o', ho', hk⟩ := strict_lose hf ho
    exact same (.violate hg' ho') self hk
  | append hg ho =>
    obtain ⟨os', hg', hf⟩ := gets_lose hL hg self
    obtain ⟨o', ho', hk⟩ := strict_lose hf ho
    exact same (.append hg' ho') self hk
  | top hg ho =>
    obtain ⟨os', hg', hf⟩ := gets_lose hL hg self
    obtain ⟨o', ho', hk⟩ := strict_lose hf ho
    exact same (.top hg' ho') self hk
  | lookup hg ho =>
    obtain ⟨os', hg', hf⟩ := gets_lose hL hg self
    obtain ⟨o', ho', hk⟩ := strict_lose hf ho
    exact same (.lookup hg' ho') self hk
  | and hJ ho =>
    obtain ⟨os', hJ', hf⟩ := junction_reads_lose hL hJ self
    obtain ⟨o', ho', hk⟩ := junction_lose hf ho
    exact same (.and hJ' ho') self hk
  | or hJ ho =>
    obtain ⟨os', hJ', hf⟩ := junction_reads_lose hL hJ self
    obtain ⟨o', ho', hk⟩ := junction_lose hf ho
    exact same (.or hJ' ho') self hk
  | choose hC =>
    obtain ⟨o', hC', hl⟩ := chooses_lose hL hC self
    exact same (.choose hC') self hl.kept
  | map hl hv =>
    obtain ⟨x', hx', hll⟩ := hL _ hd _ hl
    rcases hll with rfl | ⟨-, hp⟩
    · exact same (.map hx' hv) self (Or.inl rfl)
    · exact same (.mapNone hx' (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp)) self (Or.inr hp)
  | mapNone hl hn =>
    obtain ⟨x', hx', hll⟩ := hL _ hd _ hl
    rw [hll.noValue hn] at hx'
    exact same (.mapNone hx' hn) self (Or.inl rfl)
  | filter hl hv hg ho =>
    obtain ⟨x', hx', hll⟩ := hL _ hd _ hl
    rcases hll with rfl | ⟨-, hp⟩
    · obtain ⟨os', hg', hf⟩ := gets_lose hL hg fun ρ hρ => List.mem_cons_of_mem _ hρ
      obtain ⟨o', ho', hk⟩ := strict_lose hf ho
      exact same (.filter hx' hv hg' ho') self hk
    · exact same (.filterNone hx' (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp)) (by simp) (Or.inr hp)
  | filterNone hl hn =>
    obtain ⟨x', hx', hll⟩ := hL _ hd _ hl
    rw [hll.noValue hn] at hx'
    exact same (.filterNone hx' hn) self (Or.inl rfl)
  | sort hl hv hg ho =>
    obtain ⟨x', hx', hll⟩ := hL _ hd _ hl
    rcases hll with rfl | ⟨-, hp⟩
    · obtain ⟨os', hg', hf⟩ := gets_lose hL hg fun ρ hρ => List.mem_cons_of_mem _ hρ
      obtain ⟨o', ho', hk⟩ := strict_lose hf ho
      exact same (.sort hx' hv hg' ho') self hk
    · exact same (.sortNone hx' (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp)) (by simp) (Or.inr hp)
  | sortNone hl hn =>
    obtain ⟨x', hx', hll⟩ := hL _ hd _ hl
    rw [hll.noValue hn] at hx'
    exact same (.sortNone hx' hn) self (Or.inl rfl)
  | find hl hv hF =>
    obtain ⟨x', hx', hll⟩ := hL _ hd _ hl
    rcases hll with rfl | ⟨-, hp⟩
    · obtain ⟨o', hF', hl'⟩ := finds_lose hL hF fun ρ hρ => List.mem_cons_of_mem _ hρ
      exact same (.find hx' hv hF') self hl'.kept
    · exact same (.findNone hx' (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp)) (by simp) (Or.inr hp)
  | findNone hl hn =>
    obtain ⟨x', hx', hll⟩ := hL _ hd _ hl
    rw [hll.noValue hn] at hx'
    exact same (.findNone hx' hn) self (Or.inl rfl)
  | any hl hv hJ ho =>
    obtain ⟨x', hx', hll⟩ := hL _ hd _ hl
    rcases hll with rfl | ⟨-, hp⟩
    · obtain ⟨os', hJ', hf⟩ := junction_reads_lose hL hJ fun ρ hρ => List.mem_cons_of_mem _ hρ
      obtain ⟨o', ho', hk⟩ := junction_lose hf ho
      exact same (.any hx' hv hJ' ho') self hk
    · exact same (.anyNone hx' (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp)) (by simp) (Or.inr hp)
  | anyNone hl hn =>
    obtain ⟨x', hx', hll⟩ := hL _ hd _ hl
    rw [hll.noValue hn] at hx'
    exact same (.anyNone hx' hn) self (Or.inl rfl)
  | all hl hv hJ ho =>
    obtain ⟨x', hx', hll⟩ := hL _ hd _ hl
    rcases hll with rfl | ⟨-, hp⟩
    · obtain ⟨os', hJ', hf⟩ := junction_reads_lose hL hJ fun ρ hρ => List.mem_cons_of_mem _ hρ
      obtain ⟨o', ho', hk⟩ := junction_lose hf ho
      exact same (.all hx' hv hJ' ho') self hk
    · exact same (.allNone hx' (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp)) (by simp) (Or.inr hp)
  | allNone hl hn =>
    obtain ⟨x', hx', hll⟩ := hL _ hd _ hl
    rw [hll.noValue hn] at hx'
    exact same (.allNone hx' hn) self (Or.inl rfl)
  | sum hl hv hg ho =>
    obtain ⟨x', hx', hll⟩ := hL _ hd _ hl
    rcases hll with rfl | ⟨-, hp⟩
    · obtain ⟨os', hg', hf⟩ := gets_lose hL hg fun ρ hρ => List.mem_cons_of_mem _ hρ
      obtain ⟨o', ho', hk⟩ := strict_lose hf ho
      exact same (.sum hx' hv hg' ho') self hk
    · exact same (.sumNone hx' (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp)) (by simp) (Or.inr hp)
  | sumNone hl hn =>
    obtain ⟨x', hx', hll⟩ := hL _ hd _ hl
    rw [hll.noValue hn] at hx'
    exact same (.sumNone hx' hn) self (Or.inl rfl)
  | product hl hv hg ho =>
    obtain ⟨x', hx', hll⟩ := hL _ hd _ hl
    rcases hll with rfl | ⟨-, hp⟩
    · obtain ⟨os', hg', hf⟩ := gets_lose hL hg fun ρ hρ => List.mem_cons_of_mem _ hρ
      obtain ⟨o', ho', hk⟩ := strict_lose hf ho
      exact same (.product hx' hv hg' ho') self hk
    · exact same (.productNone hx' (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp)) (by simp) (Or.inr hp)
  | productNone hl hn =>
    obtain ⟨x', hx', hll⟩ := hL _ hd _ hl
    rw [hll.noValue hn] at hx'
    exact same (.productNone hx' hn) self (Or.inl rfl)
  | first hl hv hF =>
    obtain ⟨x', hx', hll⟩ := hL _ hd _ hl
    rcases hll with rfl | ⟨-, hp⟩
    · obtain ⟨o', hF', hl'⟩ := forces_lose hL hF fun ρ hρ => List.mem_cons_of_mem _ hρ
      exact same (.first hx' hv hF') self hl'.kept
    · exact same (.firstNone hx' (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp)) (by simp) (Or.inr hp)
  | firstEmpty hl hv =>
    obtain ⟨x', hx', hll⟩ := hL _ hd _ hl
    rcases hll with rfl | ⟨-, hp⟩
    · exact same (.firstEmpty hx' hv) self (Or.inl rfl)
    · exact same (.firstNone hx' (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp)) self (Or.inr hp)
  | firstNone hl hn =>
    obtain ⟨x', hx', hll⟩ := hL _ hd _ hl
    rw [hll.noValue hn] at hx'
    exact same (.firstNone hx' hn) self (Or.inl rfl)
  | last hl hv ht hF =>
    obtain ⟨x', hx', hll⟩ := hL _ hd _ hl
    rcases hll with rfl | ⟨-, hp⟩
    · obtain ⟨o', hF', hl'⟩ := forces_lose hL hF fun ρ hρ => List.mem_cons_of_mem _ hρ
      exact same (.last hx' hv ht hF') self hl'.kept
    · exact same (.lastNone hx' (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp)) (by simp) (Or.inr hp)
  | lastEmpty hl hv =>
    obtain ⟨x', hx', hll⟩ := hL _ hd _ hl
    rcases hll with rfl | ⟨-, hp⟩
    · exact same (.lastEmpty hx' hv) self (Or.inl rfl)
    · exact same (.lastNone hx' (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp)) self (Or.inr hp)
  | lastNone hl hn =>
    obtain ⟨x', hx', hll⟩ := hL _ hd _ hl
    rw [hll.noValue hn] at hx'
    exact same (.lastNone hx' hn) self (Or.inl rfl)
  | unique hl hv hK ho =>
    obtain ⟨x', hx', hll⟩ := hL _ hd _ hl
    rcases hll with rfl | ⟨-, hp⟩
    · obtain ⟨qs', os', hK', hsq, hos⟩ := keys_lose hL hK fun ρ hρ => List.mem_cons_of_mem _ hρ
      rcases hos with rfl | ⟨y, hy, hyp⟩
      · refine same (.unique hx' hv hK' ho) (fun ρ hρ => ?_) (Or.inl rfl)
        rcases List.mem_cons.mp hρ with h | h
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsq ρ h)
      · obtain ⟨o', ho', hp'⟩ := Family.strict_present hy hyp _
        refine same (.unique hx' hv hK' ho') (fun ρ hρ => ?_) (Or.inr hp')
        rcases List.mem_cons.mp hρ with h | h
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsq ρ h)
    · exact same (.uniqueNone hx' (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp)) (by simp) (Or.inr hp)
  | uniqueNone hl hn =>
    obtain ⟨x', hx', hll⟩ := hL _ hd _ hl
    rw [hll.noValue hn] at hx'
    exact same (.uniqueNone hx' hn) self (Or.inl rfl)
  | index hl hv hK ho =>
    obtain ⟨x', hx', hll⟩ := hL _ hd _ hl
    rcases hll with rfl | ⟨-, hp⟩
    · obtain ⟨qs', os', hK', hsq, hos⟩ := keys_lose hL hK fun ρ hρ => List.mem_cons_of_mem _ hρ
      rcases hos with rfl | ⟨y, hy, hyp⟩
      · refine same (.index hx' hv hK' ho) (fun ρ hρ => ?_) (Or.inl rfl)
        rcases List.mem_cons.mp hρ with h | h
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsq ρ h)
      · obtain ⟨o', ho', hp'⟩ := Family.strict_present hy hyp _
        refine same (.index hx' hv hK' ho') (fun ρ hρ => ?_) (Or.inr hp')
        rcases List.mem_cons.mp hρ with h | h
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsq ρ h)
    · exact same (.indexNone hx' (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp)) (by simp) (Or.inr hp)
  | indexNone hl hn =>
    obtain ⟨x', hx', hll⟩ := hL _ hd _ hl
    rw [hll.noValue hn] at hx'
    exact same (.indexNone hx' hn) self (Or.inl rfl)

/-! ## Worlds with more places that may change -/

section Worlds

/-- An outcome that a place may have in `w`, or a place that may have a `present` source there. -/
def Cov (w : World) (π : Place) (o : Outcome) : Prop := MayOut w π o ∨ MayBePresent w π

/-- The `present` outcome of a place. -/
noncomputable abbrev pw (w : World) (ρ : Place) : Outcome := AbsStep.presentWitness w.ctx ρ

theorem pw_present (w : World) (ρ : Place) : (pw w ρ).HasPresent :=
  AbsStep.presentWitness_hasPresent w.ctx ρ

theorem pw_noVal {w : World} {ρ : Place} : ∀ v, pw w ρ = .val v → v.Rigid := fun v hv =>
  absurd hv (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue (pw_present w ρ) v)

theorem out_of_mbp {w : World} {π : Place} {o : Outcome} (h : MayBePresent w π)
    (hv : ∀ v, o = .val v → v.Rigid) : MayOut w π o :=
  let ⟨_, h₁, hp⟩ := h
  .free h₁ hp hv

theorem pw_out {w : World} {ρ : Place} (h : MayBePresent w ρ) : MayOut w ρ (pw w ρ) :=
  out_of_mbp h pw_noVal

theorem Cov.mbp {w : World} {π : Place} {o : Outcome} (h : Cov w π o) (hp : o.HasPresent) :
    MayBePresent w π :=
  h.elim (fun h => ⟨o, h, hp⟩) id

theorem Cov.out {w : World} {π : Place} {o : Outcome} (h : Cov w π o)
    (hv : ∀ v, o = .val v → v.Rigid) : MayOut w π o :=
  h.elim id fun h => out_of_mbp h hv

theorem Cov.rigid {w : World} {π : Place} {v : Value} (h : Cov w π (.val v)) (hr : v.Rigid) :
    MayOut w π (.val v) :=
  h.out fun _ hv => by cases hv; exact hr

theorem changing_mbp {w : World} {Φ : Frame} {e l b : Expr} (hb : e.bodyOp? = some (l, b))
    (hc : w.Changes ⟨Φ, l⟩) : MayBePresent w ⟨Φ, e⟩ :=
  ⟨_, .changing (o := pw w ⟨Φ, e⟩) hb hc pw_noVal, pw_present w ⟨Φ, e⟩⟩

theorem element_mbp {w : World} {Φ : Frame} {k : Nat} {t : Thunk} {op : Expr}
    (hk : Φ.bound[k]? = some ((t, 0), op)) : MayBePresent w ⟨Φ, .binder k⟩ :=
  ⟨_, .unknown (o := pw w ⟨Φ, .binder k⟩)
    ⟨k, rfl, by unfold Frame.positions; simp [List.getElem?_map, hk]⟩ pw_noVal,
    pw_present w _⟩

theorem pick_mbp {w : World} {Φ : Frame} {x l : Expr} {o₁ : Outcome}
    (hx : x.picksFrom? = some l) (h₁ : MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent) :
    MayBePresent w ⟨Φ, x⟩ :=
  ⟨_, .pickFree (o := pw w ⟨Φ, x⟩) hx h₁ hp pw_noVal, pw_present w _⟩

/-- A rule of the world, by `AStep.step`, or the place is a list operator whose list may change. -/
theorem cov_of_step {w : World} {M : Memo} {π : Place} {rs : List Place} {o o' : Outcome}
    (h : Step w.ctx M π rs o') (he : ¬ π.IsElement)
    (hr : ∀ r ∈ rs, ∀ x, M r = some x → MayOut w r x) (hk : Kept o o') : Cov w π o := by
  obtain ⟨Φ, e⟩ := π
  by_cases hch : ∃ l b, e.bodyOp? = some (l, b) ∧ w.Changes ⟨Φ, l⟩
  · obtain ⟨l, b, hb, hc⟩ := hch
    exact Or.inr (changing_mbp hb hc)
  · have ho := MayOut.step (AStep.step h he fun l b hb hc => hch ⟨l, b, hb, hc⟩) hr
    rcases hk with rfl | hp
    · exact Or.inl ho
    · exact Or.inr ⟨o', ho, hp⟩

theorem cov_of_aStep {w : World} {M : Memo} {π : Place} {rs : List Place} {o o' : Outcome}
    (h : AStep w M π rs o') (hr : ∀ r ∈ rs, ∀ x, M r = some x → MayOut w r x)
    (hk : Kept o o') : Cov w π o := by
  have ho := MayOut.step h hr
  rcases hk with rfl | hp
  · exact Or.inl ho
  · exact Or.inr ⟨o', ho, hp⟩

/-- The memo of one place. -/
noncomputable def memo1 (ρ : Place) (y : Outcome) : Memo := fun r => if r = ρ then some y else none

theorem memo1_at (ρ : Place) (y : Outcome) : memo1 ρ y ρ = some y := by simp [memo1]

theorem memo1_reads {w : World} {ρ : Place} {y : Outcome} (h : MayOut w ρ y) (rs : List Place) :
    ∀ r ∈ rs, ∀ x, memo1 ρ y r = some x → MayOut w r x := by
  intro r _ x hx
  by_cases hr : r = ρ
  · subst hr
    simp only [memo1, ite_true, Option.some.injEq] at hx
    subst hx
    exact h
  · simp [memo1, hr] at hx

/-- A rule for an operand with no value, over an operand that may have a `present` source. -/
theorem none_cov {w : World} {π : Place} {Φ : Frame} {l : Expr} {o : Outcome}
    (hmb : MayBePresent w ⟨Φ, l⟩) (he : ¬ π.IsElement)
    (hs : ∀ y, y.NoValue → Step w.ctx (memo1 ⟨Φ, l⟩ y) π [⟨Φ, l⟩] y) : Cov w π o := by
  obtain ⟨y, hy, hp⟩ := hmb
  exact cov_of_step (hs y (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp)) he (memo1_reads hy _) (Or.inr hp)

/-- The memo whose entries at the places read that the world may not give are `present`. -/
noncomputable def lostMemo (w : World) (M : Memo) (rs : List Place) : Memo := fun ρ =>
  if ρ ∈ rs ∧ ∃ x, M ρ = some x ∧ ¬ MayOut w ρ x then some (pw w ρ) else M ρ

theorem lost_lmemo {w : World} {M : Memo} {rs : List Place}
    (hc : ∀ r ∈ rs, ∀ x, M r = some x → Cov w r x) : LMemo M (lostMemo w M rs) rs := by
  intro ρ hρ x hx
  unfold lostMemo
  by_cases hm : MayOut w ρ x
  · have hn : ¬ (ρ ∈ rs ∧ ∃ x, M ρ = some x ∧ ¬ MayOut w ρ x) := by
      rintro ⟨-, x', hx', hm'⟩
      rw [hx] at hx'
      cases hx'
      exact hm' hm
    rw [ite_eq_right_of_eq_false _ _ (eq_false hn)]
    exact ⟨x, hx, Or.inl rfl⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hρ, x, hx, hm⟩)]
    refine ⟨_, rfl, Or.inr ⟨?_, pw_present w ρ⟩⟩
    by_contra hn
    exact hm ((hc ρ hρ x hx).out fun v hv => by
      by_contra hr
      exact hn ⟨v, hv, hr⟩)

theorem lost_out {w : World} {M : Memo} {rs : List Place}
    (hc : ∀ r ∈ rs, ∀ x, M r = some x → Cov w r x) :
    ∀ r ∈ rs, ∀ x, lostMemo w M rs r = some x → MayOut w r x := by
  intro r hr x hx
  unfold lostMemo at hx
  by_cases hy : r ∈ rs ∧ ∃ x, M r = some x ∧ ¬ MayOut w r x
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hy)] at hx
    cases hx
    obtain ⟨hr', x₀, hx₀, hm⟩ := hy
    exact pw_out ((hc r hr' x₀ hx₀).resolve_left hm)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hy)] at hx
    by_contra hm
    exact hy ⟨hr, x, hx, hm⟩

theorem supplied_ch {w : World} {n : Nat} {Ch Ch' : Place → Prop} {Φ : Frame} {l : Nat} {T : Ty}
    {o : Outcome} (h : Supplied (w.withChanges Ch) Φ l T o) :
    Supplied ((w.withChanges Ch').deeper n) Φ l T o := by
  cases h with
  | shape => exact .shape
  | rows hT => exact .rows hT

/-- `find` over a list that may or may not change. -/
theorem found_cov {w : World} {M : Memo} {Φ : Frame} {l cond : Expr} {v : Value}
    {ts : List Thunk} {k : Nat} {t : Thunk} {rt : List Place} {o o' : Outcome}
    (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) (ht : ts[k]? = some t)
    (hf : ∀ k' t', k' < k → ts[k']? = some t' →
      MayOut w ⟨Φ.extend (.find l cond) t' (k' + 1), cond⟩ (.val (.bool false)))
    (hc : MayOut w ⟨Φ.extend (.find l cond) t (k + 1), cond⟩ (.val (.bool true)))
    (hF : Forces M t rt o')
    (hr : ∀ r ∈ (⟨Φ, l⟩ :: elementPlaces (.find l cond) Φ (ts.take (k + 1)) cond) ++ rt,
      ∀ x, M r = some x → MayOut w r x)
    (hk : Kept o o') : Cov w ⟨Φ, .find l cond⟩ o := by
  by_cases hch : w.Changes ⟨Φ, l⟩
  · exact Or.inr (changing_mbp (e := .find l cond) rfl hch)
  · exact cov_of_aStep (.found hl hv ht hf hc hF hch) hr hk

/-- `unique` and `index` over what they read. -/
theorem keys_cov {w : World} {Φ : Frame} {x l : Expr} {b : Bool} {v : Value} {ts : List Thunk}
    {rs : List Place} {os os' : List Outcome} {o : Outcome}
    (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) (hK : KeysW w ts rs os')
    (hos : os' = os ∨ ∃ y ∈ os', y.HasPresent) (ho : strict os (keyedOut w.ctx Φ b) = some o) :
    Cov w ⟨Φ, x⟩ o := by
  rcases hos with rfl | ⟨y, hy, hp⟩
  · exact Or.inl (.step (.keys (M := fun _ => none) hx hl hv hK ho) fun _ _ _ h => by cases h)
  · obtain ⟨o', ho', hp'⟩ := Family.strict_present hy hp (keyedOut w.ctx Φ b)
    exact Or.inr ⟨o', .step (.keys (M := fun _ => none) hx hl hv hK ho')
      (fun _ _ _ h => by cases h), hp'⟩

/-- The members of a key, each an outcome or a `present` one. -/
theorem keys_fix {w : World} : ∀ (ps : List Place) (oks : List Outcome), oks.length = ps.length →
    (∀ (n : Nat) p x, ps[n]? = some p → oks[n]? = some x → Cov w p x) →
    ∃ oks', oks'.length = ps.length ∧
      (∀ (n : Nat) p x, ps[n]? = some p → oks'[n]? = some x → MayOut w p x) ∧
      (oks' = oks ∨ ∃ y ∈ oks', y.HasPresent)
  | [], [], _, _ => ⟨[], rfl, fun _ _ _ h => by simp at h, Or.inl rfl⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | p :: ps, x :: oks, hl, hk => by
    obtain ⟨oks', hl', hk', hos⟩ := keys_fix ps oks (by simpa using hl)
      fun n p' x' h1 h2 => hk (n + 1) p' x' (by simpa using h1) (by simpa using h2)
    by_cases hm : MayOut w p x
    · refine ⟨x :: oks', by simp [hl'], fun n p' x' h1 h2 => ?_, ?_⟩
      · cases n with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
          subst h1 h2
          exact hm
        | succ n => exact hk' n p' x' (by simpa using h1) (by simpa using h2)
      · rcases hos with rfl | ⟨y, hy, hyp⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hyp⟩
    · have hmb := (hk 0 p x (by simp) (by simp)).resolve_left hm
      refine ⟨pw w p :: oks', by simp [hl'], fun n p' x' h1 h2 => ?_,
        Or.inr ⟨_, List.mem_cons_self, pw_present w p⟩⟩
      cases n with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
        subst h1 h2
        exact pw_out hmb
      | succ n => exact hk' n p' x' (by simpa using h1) (by simpa using h2)

mutual

/-- **More places that may change**: in a world whose request supplies nothing, an outcome of a
place when the places `Ch` may change is one when more places may change, or the place may have a
`present` source there. -/
theorem mono_mayOut {w : World} {n : Nat} {Ch Ch' : Place → Prop} (hreq : ∀ k, w.ctx.req k = none)
    (hsub : ∀ ρ, Ch ρ → Ch' ρ) {π : Place} {o : Outcome} (h : MayOut (w.withChanges Ch) π o) :
    Cov ((w.withChanges Ch').deeper n) π o :=
  match h with
  | .step hA hr =>
    mono_aStep hreq hsub hA fun r hr' x hm => mono_mayOut hreq hsub (hr r hr' x hm)
  | .free h₁ hp _ => Or.inr ((mono_mayOut hreq hsub h₁).mbp hp)
  | .split h₁ h₂ hne hv => by
    rcases mono_mayOut hreq hsub h₁ with h₁' | hm
    · rcases mono_mayOut hreq hsub h₂ with h₂' | hm
      · exact Or.inl (.split h₁' h₂' hne hv)
      · exact Or.inr hm
    · exact Or.inr hm
  | .opened hb hD hm hs hv => Or.inl (.opened hb hD hm hs hv)
  | .unknown he hv => Or.inl (.unknown he hv)
  | .element hk _ _ => Or.inr (element_mbp hk)
  | .pick hx h₁ hp _ _ => by
    obtain ⟨o₁, h₁', hp'⟩ := (mono_mayOut hreq hsub h₁).mbp hp
    exact Or.inr (pick_mbp hx h₁' hp')
  | .pickFree hx h₁ hp hv => by
    obtain ⟨o₁, h₁', hp'⟩ := (mono_mayOut hreq hsub h₁).mbp hp
    exact Or.inl (.pickFree hx h₁' hp' hv)
  | .product h₁ hp ho => by
    obtain ⟨o₁, h₁', hp'⟩ := (mono_mayOut hreq hsub h₁).mbp hp
    rcases mono_mayOut hreq hsub ho with ho' | ⟨ob, hob, hpb⟩
    · exact Or.inl (.product h₁' hp' ho')
    · exact Or.inr ⟨ob, .product h₁' hp' hob, hpb⟩
  | .changing hb hc hv => Or.inl (.changing hb (hsub _ hc) hv)
termination_by structural h

/-- The rule of a place, over reads that the world with more places that may change covers. -/
theorem mono_aStep {w : World} {n : Nat} {Ch Ch' : Place → Prop} (hreq : ∀ k, w.ctx.req k = none)
    (hsub : ∀ ρ, Ch ρ → Ch' ρ) {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (h : AStep (w.withChanges Ch) M π rs o)
    (hc : ∀ r ∈ rs, ∀ x, M r = some x → Cov ((w.withChanges Ch').deeper n) r x) :
    Cov ((w.withChanges Ch').deeper n) π o :=
  match h with
  | .step hs he _ => by
    obtain ⟨rs', o', hs', hsr, hk⟩ := step_lose hreq hs (lost_lmemo hc)
    exact cov_of_step hs' he (fun r hr' x hm => lost_out hc r (hsr r hr') x hm) hk
  | .supplied hb hD hm hs ho =>
    Or.inl (.step (.supplied (M := fun _ => none) hb hD hm hs (supplied_ch ho))
      fun _ h => by cases h)
  | .openReads hb hD hm hs _ _ _ =>
    Or.inl (.opened hb hD hm (Or.inl hs) fun v hv => by simp [Ctx.raise] at hv)
  | .member hj hD hm hM => by
    rcases mono_mayOut hreq hsub hj with hj' | hmb
    · obtain ⟨x', hx', hl⟩ := lost_lmemo hc _ (by simp) _ hM
      exact cov_of_aStep (.member hj' hD hm hx') (lost_out hc) hl.kept
    · exact none_cov hmb (Lemma.Ir.QueryDepthW.QueryTwo.not_element fun _ h => by cases h)
        fun y hn => .projectNone (memo1_at _ _) hn
  | .head hl hv hF => by
    rcases mono_mayOut hreq hsub hl with hl' | hmb
    · obtain ⟨o', hF', hk⟩ := forces_lose (lost_lmemo hc) hF
        fun ρ hρ => List.mem_cons_of_mem _ hρ
      exact cov_of_aStep (.head hl' hv hF') (lost_out hc) hk.kept
    · exact none_cov hmb (Lemma.Ir.QueryDepthW.QueryTwo.not_element fun _ h => by cases h)
        fun y hn => .firstNone (memo1_at _ _) hn
  | .tail hl hv ht hF => by
    rcases mono_mayOut hreq hsub hl with hl' | hmb
    · obtain ⟨o', hF', hk⟩ := forces_lose (lost_lmemo hc) hF
        fun ρ hρ => List.mem_cons_of_mem _ hρ
      exact cov_of_aStep (.tail hl' hv ht hF') (lost_out hc) hk.kept
    · exact none_cov hmb (Lemma.Ir.QueryDepthW.QueryTwo.not_element fun _ h => by cases h)
        fun y hn => .lastNone (memo1_at _ _) hn
  | .found hl hv ht hf hcd hF _ => by
    rcases mono_mayOut hreq hsub hl with hl' | hmb
    · obtain ⟨o', hF', hk⟩ := forces_lose (lost_lmemo hc) hF
        fun ρ hρ => List.mem_append_right _ hρ
      exact found_cov hl' hv ht
        (fun k' t' hk' ht' => (mono_mayOut hreq hsub (hf k' t' hk' ht')).rigid
          (Decide.rigid_bool false))
        ((mono_mayOut hreq hsub hcd).rigid (Decide.rigid_bool true)) hF' (lost_out hc) hk.kept
    · exact none_cov hmb (Lemma.Ir.QueryDepthW.QueryTwo.not_element fun _ h => by cases h)
        fun y hn => .findNone (memo1_at _ _) hn
  | .keys hx hl hv hK ho => by
    rcases mono_mayOut hreq hsub hl with hl' | hmb
    · obtain ⟨rs', os', hK', hos⟩ := mono_keysW hreq hsub hK
      exact keys_cov hx hl' hv hK' hos ho
    · rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact none_cov hmb (Lemma.Ir.QueryDepthW.QueryTwo.not_element fun _ h => by cases h)
          fun y hn => .uniqueNone (memo1_at _ _) hn
      · exact none_cov hmb (Lemma.Ir.QueryDepthW.QueryTwo.not_element fun _ h => by cases h)
          fun y hn => .indexNone (memo1_at _ _) hn
termination_by structural h

/-- Forcing a thunk in the world with more places that may change. -/
theorem mono_forceOut {w : World} {n : Nat} {Ch Ch' : Place → Prop} (hreq : ∀ k, w.ctx.req k = none)
    (hsub : ∀ ρ, Ch ρ → Ch' ρ) {t : Thunk} {o : Outcome} (h : ForceOut (w.withChanges Ch) t o) :
    ForceOut ((w.withChanges Ch').deeper n) t o ∨
      ∃ e Ψ, t = .pending e Ψ ∧ MayBePresent ((w.withChanges Ch').deeper n) ⟨Ψ, e⟩ :=
  match h with
  | .ready => Or.inl .ready
  | .pending hm =>
    (mono_mayOut hreq hsub hm).elim (fun h => Or.inl (.pending h)) fun h => Or.inr ⟨_, _, rfl, h⟩
termination_by structural h

/-- What `unique` and `index` read in the world with more places that may change: the same
outcomes, or outcomes one of which has a `present` source. -/
theorem mono_keysW {w : World} {n : Nat} {Ch Ch' : Place → Prop} (hreq : ∀ k, w.ctx.req k = none)
    (hsub : ∀ ρ, Ch ρ → Ch' ρ) {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (h : KeysW (w.withChanges Ch) ts rs os) :
    ∃ rs' os', KeysW ((w.withChanges Ch').deeper n) ts rs' os' ∧ (os' = os ∨ ∃ y ∈ os', y.HasPresent) :=
  match h with
  | .nil => ⟨[], [], .nil, Or.inl rfl⟩
  | .cons hF hp hl hk hr => by
    obtain ⟨rr', os', hr', hos⟩ := mono_keysW hreq hsub hr
    rcases mono_forceOut hreq hsub hF with hF' | ⟨e, Ψ, rfl, hmb⟩
    · obtain ⟨oks', hl', hk', hoks⟩ := keys_fix _ _ hl
        fun n p x h1 h2 => mono_mayOut hreq hsub (hk n p x h1 h2)
      refine ⟨_, _, .cons hF' hp hl' hk' hr', ?_⟩
      rcases hoks with rfl | ⟨y, hy, hyp⟩
      · rcases hos with rfl | ⟨y, hy, hyp⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨y, by simp [hy], hyp⟩
      · exact Or.inr ⟨y, by simp [hy], hyp⟩
    · exact ⟨_, _, .none (.pending (pw_out hmb)) (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue (pw_present _ _)) hr',
        Or.inr ⟨_, List.mem_cons_self, pw_present _ _⟩⟩
  | .none hF hn hr => by
    obtain ⟨rr', os', hr', hos⟩ := mono_keysW hreq hsub hr
    rcases mono_forceOut hreq hsub hF with hF' | ⟨e, Ψ, rfl, hmb⟩
    · refine ⟨_, _, .none hF' hn hr', ?_⟩
      rcases hos with rfl | ⟨y, hy, hyp⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hyp⟩
    · exact ⟨_, _, .none (.pending (pw_out hmb)) (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue (pw_present _ _)) hr',
        Or.inr ⟨_, List.mem_cons_self, pw_present _ _⟩⟩
termination_by structural h

end

/-- **`MayBePresent` is monotone in the places that may change**, in a world whose request
supplies nothing. -/
theorem mbp_mono {w : World} {n : Nat} {Ch Ch' : Place → Prop} (hreq : ∀ k, w.ctx.req k = none)
    (hsub : ∀ ρ, Ch ρ → Ch' ρ) {π : Place} (h : MayBePresent (w.withChanges Ch) π) :
    MayBePresent ((w.withChanges Ch').deeper n) π :=
  let ⟨_, ho, hp⟩ := h
  (mono_mayOut hreq hsub ho).mbp hp

end Worlds

end ChangesMono

namespace QueryDepthW.Fix

/-- **`chOfA` is a fixpoint of the accepting world**, whose request supplies nothing: the operator of
`World.IsDeepFix` is monotone (`ChangesMono.mbp_mono`), so it has a least fixpoint (Knaster-Tarski),
and every fixpoint holds it, so it is `chOfA`. -/
theorem fix_existsA {c : Ctx} {A : Annotations} :
    World.IsDeepFix (Ctx.acceptingCh c (fun _ => False)) A (chOfA c A) := by
  let w := Ctx.acceptingCh c (fun _ => False)
  let f : (Place → Prop) →o (Place → Prop) :=
    ⟨fun Ch π => (∃ n, GoodP (w.deeper n) A π) ∧ MayBePresent (w.withChanges Ch) π,
      fun Ch Ch' h π hπ => ⟨hπ.1, ChangesMono.mbp_mono (fun _ => rfl) (fun ρ hρ => h ρ hρ) hπ.2⟩⟩
  have hfix : ∀ Ch, w.IsDeepFix A Ch ↔ f Ch = Ch := fun Ch => by
    constructor
    · intro h
      funext π
      exact propext (h π).symm
    · intro h π
      exact (Iff.of_eq (congrFun h π)).symm
  have hl : w.IsDeepFix A (OrderHom.lfp f) := (hfix _).mpr (OrderHom.map_lfp f)
  have heq : chOfA c A = OrderHom.lfp f := by
    funext π
    apply propext
    constructor
    · intro h
      exact h _ hl
    · intro h Ch hCh
      exact OrderHom.lfp_le f (le_of_eq ((hfix Ch).mp hCh)) π h
  rw [heq]
  exact hl

end QueryDepthW.Fix

end Lemma.Ir
