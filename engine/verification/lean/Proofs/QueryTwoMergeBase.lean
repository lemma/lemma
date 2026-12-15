module
public import Proofs.Explains
public import Proofs.ReadsSupExists

/-! Part F1 of the finite world (`sim_plan.md` section F), the merge of two runs of a rule, the
parts that read one run: a memo that keeps the outcomes of a run on its reads, or has an outcome
with no value there (`Keeps`), still runs every rule that stops at an outcome with no value
(forcing, `Gets`, `Chooses`, `Finds`, `Keys`, the sizes of a unit), and a strict operator over it
gives the outcome of the run or one with no value (`strict_near`). `GetJunction` reads on past an
outcome with no value, so it merges two runs (`gj_two`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace QueryTwo

/-- `M` keeps the outcomes of `N` on the places `S`, or has an outcome with no value there. -/
def Keeps (N M : Memo) (S : List Place) : Prop :=
  ∀ r ∈ S, M r = N r ∨ ∃ x, M r = some x ∧ x.NoValue

theorem Keeps.sub {N M : Memo} {S S' : List Place} (h : Keeps N M S) (hs : ∀ r ∈ S', r ∈ S) :
    Keeps N M S' :=
  fun r hr => h r (hs r hr)

/-- An outcome of the merge near an outcome of a run: the same, or one with no value. -/
def Near (x y : Outcome) : Prop := x = y ∨ x.NoValue

theorem keep_at {N M : Memo} {S : List Place} {r : Place} {o : Outcome} (hk : Keeps N M S)
    (hr : r ∈ S) (hm : N r = some o) : M r = some o ∨ ∃ x, M r = some x ∧ x.NoValue := by
  rcases hk r hr with h | h
  · exact Or.inl (h.trans hm)
  · exact Or.inr h

theorem keep_some {N M : Memo} {S : List Place} {r : Place} {o : Outcome} (hk : Keeps N M S)
    (hr : r ∈ S) (hm : N r = some o) : ∃ x, M r = some x := by
  rcases keep_at hk hr hm with h | ⟨x, hx, -⟩
  · exact ⟨o, h⟩
  · exact ⟨x, hx⟩

theorem noValue_isVal {x : Outcome} (h : x.NoValue) : x.IsVal = false := by
  cases x with
  | val v => exact absurd rfl (h v)
  | violation S hS => rfl

theorem noValue_isBool {x : Outcome} (b : Bool) (h : x.NoValue) : x.IsBool b = false := by
  cases x with
  | val v => exact absurd rfl (h v)
  | violation S hS => rfl

theorem near_eq_of_isVal {x y : Outcome} (h : Near x y) (hv : x.IsVal = true) : x = y := by
  rcases h with h | h
  · exact h
  · rw [noValue_isVal h] at hv; cases hv

theorem forall₂_eq_of_all {xs ys : List Outcome} (h : List.Forall₂ Near xs ys)
    (hv : xs.all Outcome.IsVal = true) : xs = ys := by
  induction h with
  | nil => rfl
  | cons hxy _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hv
    rw [near_eq_of_isVal hxy hv.1, ih hv.2]

theorem combined_noValue {os : List Outcome} {o : Outcome} (h : Outcome.combined os = some o) :
    o.NoValue := by
  unfold Outcome.combined violationOf at h
  split at h
  · cases h
  · intro v hv
    simp only [Option.some.injEq] at h
    rw [← h] at hv
    cases hv

/-- A strict operator over outcomes that are those of a run when they are all values: some outcome,
that of the run or one with no value. -/
theorem strict_near {os os' : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (h : strict os f = some o) (he : os'.all Outcome.IsVal = true → os' = os) :
    ∃ o', strict os' f = some o' ∧ Near o' o := by
  by_cases hv : os'.all Outcome.IsVal = true
  · rw [he hv]; exact ⟨o, h, Or.inl rfl⟩
  · obtain ⟨o', ho'⟩ := combined_isSome hv
    refine ⟨o', ?_, Or.inr (combined_noValue ho')⟩
    have hf : os'.all Outcome.IsVal = false := by simpa using hv
    simp only [strict, hf, Bool.false_eq_true, ite_false]
    exact ho'

theorem near_all {xs ys : List Outcome} (h : List.Forall₂ Near xs ys) :
    xs.all Outcome.IsVal = true → xs = ys :=
  forall₂_eq_of_all h

/-- `junction` always gives an outcome. -/
theorem junction_some (b : Bool) (os : List Outcome) : ∃ o, junction b os = some o := by
  unfold junction
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · exact combined_isSome (by assumption)

/-! ## One run -/

theorem forces_keep {N M : Memo} {t : Thunk} {rt : List Place} {o : Outcome}
    (h : Forces N t rt o) (hk : Keeps N M rt) : ∃ o', Forces M t rt o' ∧ Near o' o := by
  cases h with
  | ready => exact ⟨_, Forces.ready, Or.inl rfl⟩
  | pending hm =>
    rcases keep_at hk (by simp) hm with h' | ⟨x, hx, hn⟩
    · exact ⟨o, Forces.pending h', Or.inl rfl⟩
    · exact ⟨x, Forces.pending hx, Or.inr hn⟩

theorem gets_keep {N M : Memo} {ps : List Place} {os : List Outcome} (h : Gets N ps os) :
    Keeps N M ps → ∃ os', Gets M ps os' ∧ List.Forall₂ Near os' os := by
  induction h with
  | nil => intro; exact ⟨[], Gets.nil, List.Forall₂.nil⟩
  | cons hm hr ih =>
    intro hk
    obtain ⟨os', hg, hf⟩ := ih (hk.sub fun r hr => List.mem_cons_of_mem _ hr)
    rcases keep_at hk (by simp) hm with h' | ⟨x, hx, hn⟩
    · exact ⟨_, Gets.cons h' hg, List.Forall₂.cons (Or.inl rfl) hf⟩
    · exact ⟨_, Gets.cons hx hg, List.Forall₂.cons (Or.inr hn) hf⟩

/-- Places that all have an outcome are read by `Gets`. -/
theorem gets_defd {M : Memo} (ps : List Place) :
    (∀ r ∈ ps, ∃ x, M r = some x) → ∃ os, Gets M ps os := by
  induction ps with
  | nil => intro; exact ⟨[], Gets.nil⟩
  | cons p ps ih =>
    intro h
    obtain ⟨x, hx⟩ := h p (by simp)
    obtain ⟨os, hos⟩ := ih fun r hr => h r (by simp [hr])
    exact ⟨_, Gets.cons hx hos⟩

/-- A strict rule over places read by `Gets`. -/
theorem strict_keep {N M : Memo} {ps : List Place} {os : List Outcome}
    {f : List Value → Option Outcome} {o : Outcome} (h : Gets N ps os) (ho : strict os f = some o)
    (hk : Keeps N M ps) : ∃ os' o', Gets M ps os' ∧ strict os' f = some o' := by
  obtain ⟨os', hg, hf⟩ := gets_keep h hk
  obtain ⟨o', ho', -⟩ := strict_near ho (near_all hf)
  exact ⟨os', o', hg, ho'⟩

theorem chooses_keep {N M : Memo} {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr}
    {rs : List Place} {o : Outcome} (h : Chooses N Φ bs d rs o) :
    Keeps N M rs → ∃ rs' o', Chooses M Φ bs d rs' o' := by
  induction h with
  | default hm =>
    intro hk
    obtain ⟨x, hx⟩ := keep_some hk (by simp) hm
    exact ⟨_, _, Chooses.default hx⟩
  | isTrue hc hb =>
    intro hk
    rcases keep_at hk (by simp) hc with h' | ⟨x, hx, hn⟩
    · obtain ⟨y, hy⟩ := keep_some hk (by simp) hb
      exact ⟨_, _, Chooses.isTrue h' hy⟩
    · exact ⟨_, _, Chooses.other hx hn⟩
  | isFalse hc hr ih =>
    intro hk
    rcases keep_at hk (by simp) hc with h' | ⟨x, hx, hn⟩
    · obtain ⟨rs', o', h''⟩ := ih (hk.sub fun r hr => List.mem_cons_of_mem _ hr)
      exact ⟨_, _, Chooses.isFalse h' h''⟩
    · exact ⟨_, _, Chooses.other hx hn⟩
  | other hc hn =>
    intro hk
    rcases keep_at hk (by simp) hc with h' | ⟨x, hx, hn'⟩
    · exact ⟨_, _, Chooses.other h' hn⟩
    · exact ⟨_, _, Chooses.other hx hn'⟩

theorem finds_keep {c : Ctx} {op : Expr} {N M : Memo} {Φ : Frame} {cond : Expr} {k : Nat}
    {ts : List Thunk} {rs : List Place} {o : Outcome} (h : Finds c N op Φ cond k ts rs o) :
    Keeps N M rs → ∃ rs' o', Finds c M op Φ cond k ts rs' o' := by
  induction h with
  | nil => intro; exact ⟨_, _, Finds.nil⟩
  | isTrue hc hf =>
    intro hk
    rcases keep_at hk (by simp) hc with h' | ⟨x, hx, hn⟩
    · obtain ⟨o', hf', -⟩ := forces_keep hf (hk.sub fun r hr => List.mem_cons_of_mem _ hr)
      exact ⟨_, _, Finds.isTrue h' hf'⟩
    · exact ⟨_, _, Finds.other hx hn⟩
  | isFalse hc hr ih =>
    intro hk
    rcases keep_at hk (by simp) hc with h' | ⟨x, hx, hn⟩
    · obtain ⟨rs', o', h''⟩ := ih (hk.sub fun r hr => List.mem_cons_of_mem _ hr)
      exact ⟨_, _, Finds.isFalse h' h''⟩
    · exact ⟨_, _, Finds.other hx hn⟩
  | other hc hn =>
    intro hk
    rcases keep_at hk (by simp) hc with h' | ⟨x, hx, hn'⟩
    · exact ⟨_, _, Finds.other h' hn⟩
    · exact ⟨_, _, Finds.other hx hn'⟩

theorem keys_keep {c : Ctx} {N M : Memo} {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (h : Keys c N ts rs os) :
    Keeps N M rs → ∃ rs' os', Keys c M ts rs' os' ∧ (os'.all Outcome.IsVal = true → os' = os) := by
  induction h with
  | nil => intro; exact ⟨_, _, Keys.nil, fun _ => rfl⟩
  | cons hf hp hg hr ih =>
    intro hk
    obtain ⟨rs', os', hK, he⟩ := ih (hk.sub fun r hr => by simp [hr])
    obtain ⟨o', hf', hn⟩ := forces_keep hf (hk.sub fun r hr => by simp [hr])
    rcases hn with rfl | hn
    · obtain ⟨oks', hg', hn'⟩ := gets_keep hg (hk.sub fun r hr => by simp [hr])
      refine ⟨_, _, Keys.cons hf' hp hg' hK, fun hv => ?_⟩
      simp only [List.all_cons, List.all_append, Bool.and_eq_true] at hv
      rw [near_all hn' hv.2.1, he hv.2.2]
    · refine ⟨_, _, Keys.none hf' hn hK, fun hv => ?_⟩
      simp only [List.all_cons, Bool.and_eq_true] at hv
      rw [noValue_isVal hn] at hv
      cases hv.1
  | none hf hn hr ih =>
    intro hk
    obtain ⟨rs', os', hK, -⟩ := ih (hk.sub fun r hr => by simp [hr])
    obtain ⟨o', hf', hn'⟩ := forces_keep hf (hk.sub fun r hr => by simp [hr])
    have hn'' : o'.NoValue := by rcases hn' with rfl | h'; exacts [hn, h']
    refine ⟨_, _, Keys.none hf' hn'' hK, fun hv => ?_⟩
    simp only [List.all_cons, Bool.and_eq_true] at hv
    rw [noValue_isVal hn''] at hv
    cases hv.1

/-- The size places of outcomes near those of a run are size places of the run. -/
theorem sizePlaces_sub {os' os : List Outcome} (h : List.Forall₂ Near os' os) :
    ∀ (names : List (Nat × Nat)), ∀ r ∈ sizePlaces names os', r ∈ sizePlaces names os := by
  induction h with
  | nil => intro names r hr; cases names <;> simp [sizePlaces] at hr
  | @cons x' x os' os hxy _ ih =>
    intro names r hr
    cases names with
    | nil => simp [sizePlaces] at hr
    | cons n names =>
      have ih' := ih names
      unfold sizePlaces at hr ih' ⊢
      rw [List.zip_cons_cons, List.mem_filterMap] at hr
      rw [List.zip_cons_cons, List.mem_filterMap]
      obtain ⟨p, hp, hfp⟩ := hr
      rcases List.mem_cons.mp hp with rfl | hp
      · rcases hxy with rfl | hn
        · exact ⟨_, List.mem_cons_self, hfp⟩
        · cases x' with
          | val v => exact absurd rfl (hn v)
          | violation S hS => simp at hfp
      · obtain ⟨p', hp', hfp'⟩ := List.mem_filterMap.mp (ih' r (List.mem_filterMap.mpr ⟨p, hp, hfp⟩))
        exact ⟨p', List.mem_cons_of_mem _ hp', hfp'⟩

/-! ## Junctions -/

/-- The place has an outcome in `N` that is not the absorbing one. -/
def NA (b : Bool) (N : Memo) (r : Place) : Prop := ∃ o, N r = some o ∧ o.IsBool b = false

theorem isBool_true_eq {o : Outcome} {b : Bool} (h : o.IsBool b = true) : o = .val (.bool b) := by
  cases o with
  | val v =>
    cases v with
    | bool x => simp [Outcome.IsBool] at h; rw [h]
    | _ => simp [Outcome.IsBool] at h
  | violation S hS => simp [Outcome.IsBool] at h

/-- One run of a junction: the merge reads on past an outcome with no value only where the run
did. -/
theorem gj_one {N M : Memo} {b : Bool} {ps rs : List Place} {os : List Outcome}
    (h : GetJunction N b ps rs os) :
    (∀ r ∈ rs, M r = N r ∨ ∃ x, M r = some x ∧ x.NoValue ∧ NA b N r) →
    ∃ rs' os', GetJunction M b ps rs' os' := by
  induction h with
  | nil => intro; exact ⟨_, _, GetJunction.nil⟩
  | @hit π ps o hm hd =>
    intro hk
    rcases hk π (by simp) with h' | ⟨x, hx, hn, o', ho', hb'⟩
    · exact ⟨_, _, GetJunction.hit (h'.trans hm) hd⟩
    · rw [hm] at ho'; cases ho'; rw [hd] at hb'; cases hb'
  | @next π ps rs o os hm hd hr ih =>
    intro hk
    obtain ⟨rs', os', h'⟩ := ih (fun r hr' => hk r (by simp [hr']))
    rcases hk π (by simp) with e | ⟨x, hx, hn, -⟩
    · exact ⟨_, _, GetJunction.next (e.trans hm) hd h'⟩
    · exact ⟨_, _, GetJunction.next hx (noValue_isBool _ hn) h'⟩

/-- Two runs of a junction over the same places: the merge has an outcome with no value only
where both read the place with different outcomes, or where neither outcome is the absorbing
one. -/
theorem gj_two {N₁ N₂ M : Memo} {b : Bool} {ps r₁ : List Place} {os₁ : List Outcome}
    (h₁ : GetJunction N₁ b ps r₁ os₁) :
    ∀ {r₂ : List Place} {os₂ : List Outcome}, GetJunction N₂ b ps r₂ os₂ →
    (∀ r ∈ r₁, M r = N₁ r ∨ ∃ x, M r = some x ∧ x.NoValue ∧
      ((r ∈ r₂ ∧ N₁ r ≠ N₂ r) ∨ (NA b N₁ r ∧ NA b N₂ r))) →
    (∀ r ∈ r₂, M r = N₂ r ∨ ∃ x, M r = some x ∧ x.NoValue ∧
      ((r ∈ r₁ ∧ N₁ r ≠ N₂ r) ∨ (NA b N₁ r ∧ NA b N₂ r))) →
    (∀ r ∈ r₁, r ∈ r₂ → N₁ r = N₂ r → M r = N₁ r) →
    ∃ rs' os', GetJunction M b ps rs' os' := by
  induction h₁ with
  | nil => intro _ _ _ _ _ _; exact ⟨_, _, GetJunction.nil⟩
  | @hit π ps o hm hd =>
    intro r₂ os₂ h₂ hl hr hb
    cases h₂ with
    | hit hm₂ hd₂ =>
      have e : N₁ π = N₂ π := by rw [hm, hm₂, isBool_true_eq hd, isBool_true_eq hd₂]
      exact ⟨_, _, GetJunction.hit ((hb π (by simp) (by simp) e).trans hm) hd⟩
    | @next _ _ rs₂ o₂ os₂' hm₂ hd₂ hr₂ =>
      have hrest : ∃ rs' os', GetJunction M b ps rs' os' := by
        refine gj_one hr₂ fun r hr' => ?_
        rcases hr r (by simp [hr']) with e | ⟨x, hx, hn, hw⟩
        · exact Or.inl e
        · refine Or.inr ⟨x, hx, hn, ?_⟩
          rcases hw with ⟨hm', -⟩ | ⟨-, h2⟩
          · simp only [List.mem_singleton] at hm'
            subst hm'
            exact ⟨o₂, hm₂, hd₂⟩
          · exact h2
      obtain ⟨rs', os', hJ⟩ := hrest
      rcases hr π (by simp) with e | ⟨x, hx, hn, -⟩
      · exact ⟨_, _, GetJunction.next (e.trans hm₂) hd₂ hJ⟩
      · exact ⟨_, _, GetJunction.next hx (noValue_isBool _ hn) hJ⟩
  | @next π ps rs o os hm hd hr₁ ih =>
    intro r₂ os₂ h₂ hl hr hb
    cases h₂ with
    | @hit _ _ o₂ hm₂ hd₂ =>
      have hrest : ∃ rs' os', GetJunction M b ps rs' os' := by
        refine gj_one hr₁ fun r hr' => ?_
        rcases hl r (by simp [hr']) with e | ⟨x, hx, hn, hw⟩
        · exact Or.inl e
        · refine Or.inr ⟨x, hx, hn, ?_⟩
          rcases hw with ⟨hm', -⟩ | ⟨h1, -⟩
          · simp only [List.mem_singleton] at hm'
            subst hm'
            exact ⟨o, hm, hd⟩
          · exact h1
      obtain ⟨rs', os', hJ⟩ := hrest
      rcases hl π (by simp) with e | ⟨x, hx, hn, -⟩
      · exact ⟨_, _, GetJunction.next (e.trans hm) hd hJ⟩
      · exact ⟨_, _, GetJunction.next hx (noValue_isBool _ hn) hJ⟩
    | @next _ _ rs₂ o₂ os₂' hm₂ hd₂ hr₂ =>
      have na : NA b N₁ π ∧ NA b N₂ π := ⟨⟨o, hm, hd⟩, ⟨o₂, hm₂, hd₂⟩⟩
      obtain ⟨rs', os', hJ⟩ := ih hr₂
        (fun r hr' => by
          rcases hl r (by simp [hr']) with e | ⟨x, hx, hn, hw⟩
          · exact Or.inl e
          · refine Or.inr ⟨x, hx, hn, ?_⟩
            rcases hw with ⟨hm', hne⟩ | h2
            · rcases List.mem_cons.mp hm' with rfl | hm'
              · exact Or.inr na
              · exact Or.inl ⟨hm', hne⟩
            · exact Or.inr h2)
        (fun r hr' => by
          rcases hr r (by simp [hr']) with e | ⟨x, hx, hn, hw⟩
          · exact Or.inl e
          · refine Or.inr ⟨x, hx, hn, ?_⟩
            rcases hw with ⟨hm', hne⟩ | h2
            · rcases List.mem_cons.mp hm' with rfl | hm'
              · exact Or.inr na
              · exact Or.inl ⟨hm', hne⟩
            · exact Or.inr h2)
        (fun r h1 h2 e => hb r (by simp [h1]) (by simp [h2]) e)
      rcases hl π (by simp) with e | ⟨x, hx, hn, -⟩
      · exact ⟨_, _, GetJunction.next (e.trans hm) hd hJ⟩
      · exact ⟨_, _, GetJunction.next hx (noValue_isBool _ hn) hJ⟩

end QueryTwo

end QueryDepthW

end Lemma.Ir
