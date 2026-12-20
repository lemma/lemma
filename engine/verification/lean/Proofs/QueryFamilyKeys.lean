module
public import Proofs.QueryFamilyRows

/-! At `unique` and `index`, a place read that may have a
`present` source makes the place `Top` (`fam_keys_read_top`): the list (row 4), an element, or a
member of a key. The run that reads the `present` outcome there still completes: by the memo
(`keys_upd`) or each on its own (`keysW_upd`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Family

open QueryTwo Rank

variable {w : Late.World} {A : Annotations}

/-- `Keys` with the memo that gives `κ` an outcome `p` with no value: it still completes, and when
it read `κ`, `p` is among its outcomes. -/
theorem keys_upd {c : Ctx} {M : Memo} {R : List Place} {κ : Place} {p : Outcome}
    (hn : p.NoValue) :
    ∀ {ts : List Thunk} {rs : List Place} {os : List Outcome}, Keys c M ts rs os →
      (∀ r ∈ rs, r ∈ R) → ∃ rs' os', Keys c (upd M R κ p) ts rs' os' ∧ (κ ∈ rs → p ∈ os') := by
  intro ts rs os hK
  induction hK with
  | nil => exact fun _ => ⟨[], [], Keys.nil, by simp⟩
  | @cons t rest j ps rt rr oks os hF hp hk hr ih =>
    intro hsub
    obtain ⟨rr', os', hK', hm'⟩ := ih (fun r h => hsub r (by simp [h]))
    cases hF with
    | ready =>
      obtain ⟨oks', hg', hmk⟩ := gets_upd (ρ := κ) (p := p) hk (fun r h => hsub r (by simp [h]))
      refine ⟨_, _, Keys.cons Forces.ready hp hg' hK', ?_⟩
      intro hκ
      simp only [List.nil_append, List.mem_append] at hκ
      rcases hκ with hκ | hκ
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (hmk hκ))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hm' hκ))
    | @pending e Φ _ hm =>
      by_cases hq : (⟨Φ, e⟩ : Place) = κ
      · subst hq
        exact ⟨_, _, Keys.none (Forces.pending (upd_at _ _ _ _)) hn hK', fun _ =>
          List.mem_cons_self⟩
      · have hm'' : upd M R κ p ⟨Φ, e⟩ = some (.val (.inst j)) :=
          (upd_ne (hsub _ (by simp)) hq).trans hm
        obtain ⟨oks', hg', hmk⟩ := gets_upd (ρ := κ) (p := p) hk (fun r h => hsub r (by simp [h]))
        refine ⟨_, _, Keys.cons (Forces.pending hm'') hp hg' hK', ?_⟩
        intro hκ
        rcases List.mem_append.mp hκ with hκ | hκ
        · rcases List.mem_append.mp hκ with hκ | hκ
          · simp only [List.mem_singleton] at hκ
            exact absurd hκ.symm hq
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ (hmk hκ))
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hm' hκ))
  | @none t rest o rt rr os hF hn' hr ih =>
    intro hsub
    obtain ⟨rr', os', hK', hm'⟩ := ih (fun r h => hsub r (by simp [h]))
    cases hF with
    | ready => exact absurd rfl (hn' _)
    | @pending e Φ _ hm =>
      by_cases hq : (⟨Φ, e⟩ : Place) = κ
      · subst hq
        exact ⟨_, _, Keys.none (Forces.pending (upd_at _ _ _ _)) hn hK', fun _ =>
          List.mem_cons_self⟩
      · have hm'' : upd M R κ p ⟨Φ, e⟩ = some o := (upd_ne (hsub _ (by simp)) hq).trans hm
        refine ⟨_, _, Keys.none (Forces.pending hm'') hn' hK', ?_⟩
        intro hκ
        simp only [List.singleton_append, List.mem_cons] at hκ
        rcases hκ with hκ | hκ
        · exact absurd hκ.symm hq
        · exact List.mem_cons_of_mem _ (hm' hκ)

theorem zipWith_upd {ps : List Place} {oks : List Outcome} {κ : Place} {p : Outcome}
    (hl : oks.length = ps.length) :
    (List.zipWith (fun q x => if q = κ then p else x) ps oks).length = ps.length ∧
      (∀ (n : Nat) q x, ps[n]? = some q →
        (List.zipWith (fun q x => if q = κ then p else x) ps oks)[n]? = some x →
        (q = κ ∧ x = p) ∨ (q ≠ κ ∧ oks[n]? = some x)) ∧
      (κ ∈ ps → p ∈ List.zipWith (fun q x => if q = κ then p else x) ps oks) := by
  refine ⟨by simp [hl], ?_, ?_⟩
  · intro n q x hq hx
    rw [List.getElem?_zipWith, hq] at hx
    cases ho : oks[n]? with
    | none => simp [ho] at hx
    | some y =>
      simp only [ho, Option.some.injEq] at hx
      by_cases h : q = κ
      · exact Or.inl ⟨h, by simp [h] at hx; exact hx.symm⟩
      · simp only [h, ↓reduceIte] at hx
        exact Or.inr ⟨h, hx ▸ rfl⟩
  · intro hκ
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hκ
    have hn' : n < oks.length := hl ▸ hn
    refine List.mem_iff_getElem?.mpr ⟨n, ?_⟩
    rw [List.getElem?_zipWith, List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hn']
    simp

/-- `KeysW` with the outcome `p` at a place `κ` it reads: it still completes, and `p` is among its
outcomes. -/
theorem keysW_upd {κ : Place} {p : Outcome} (hp : Late.MayOut w κ p) (hn : p.NoValue) :
    ∀ (ts : List Thunk) {rs : List Place} {os : List Outcome}, Late.KeysW w ts rs os → κ ∈ rs →
      ∃ rs' os', Late.KeysW w ts rs' os' ∧ p ∈ os'
  | [], _, _, .nil, hκ => by simp at hκ
  | t :: rest, _, _, .cons (j := j) (ps := ps) (oks := oks) hf hpk hl hk hr, hκ => by
    rcases List.mem_append.mp hκ with hκ | hκ
    · rcases List.mem_append.mp hκ with hκ | hκ
      · cases t with
        | ready => simp [Thunk.reads] at hκ
        | pending e Ψ =>
          simp only [Thunk.reads, List.mem_singleton] at hκ
          subst hκ
          exact ⟨_, _, Late.KeysW.none (Late.ForceOut.pending hp) hn hr, List.mem_cons_self⟩
      · obtain ⟨hl', hk', hm'⟩ := zipWith_upd (κ := κ) (p := p) hl
        refine ⟨_, _, Late.KeysW.cons hf hpk hl' ?_ hr,
          List.mem_cons_of_mem _ (List.mem_append_left _ (hm' hκ))⟩
        intro n q x hq hx
        rcases hk' n q x hq hx with ⟨rfl, rfl⟩ | ⟨-, hx'⟩
        · exact hp
        · exact hk n q x hq hx'
    · obtain ⟨rr', os', hK', hm'⟩ := keysW_upd hp hn rest hr hκ
      exact ⟨_, _, Late.KeysW.cons hf hpk hl hk hK', List.mem_cons_of_mem _ (List.mem_append_right _ hm')⟩
  | t :: rest, _, _, .none hf hn' hr, hκ => by
    rcases List.mem_append.mp hκ with hκ | hκ
    · cases t with
      | ready => simp [Thunk.reads] at hκ
      | pending e Ψ =>
        simp only [Thunk.reads, List.mem_singleton] at hκ
        subst hκ
        exact ⟨_, _, Late.KeysW.none (Late.ForceOut.pending hp) hn hr, List.mem_cons_self⟩
    · obtain ⟨rr', os', hK', hm'⟩ := keysW_upd hp hn rest hr hκ
      exact ⟨_, _, Late.KeysW.none hf hn' hK', List.mem_cons_of_mem _ hm'⟩

/-- The memo run of `unique` or `index` with a key place or element `κ` that may have a `present`
source: with that outcome at `κ` it gives one. -/
theorem keys_memo_top {Φ : Frame} {x l : Expr} {b : Bool} {v : Value} {ts : List Thunk}
    (hstep : ∀ (M' : Memo) (rk' : List Place) (os' : List Outcome) (o' : Outcome),
      M' ⟨Φ, l⟩ = some (.val v) → Keys w.ctx M' ts rk' os' →
      strict os' (keyedOut w.ctx Φ b) = some o' → Step w.ctx M' ⟨Φ, x⟩ (⟨Φ, l⟩ :: rk') o')
    (he : ¬ Place.IsElement ⟨Φ, x⟩)
    (hc : ∀ l' b', (⟨Φ, x⟩ : Place).expr.bodyOp? = some (l', b') → ¬ w.Changes ⟨Φ, l'⟩)
    (hcut : ∀ y, (⟨Φ, x⟩ : Place).expr.through? = some y → ¬ w.CutAt Φ y)
    {M : Memo} {rk : List Place} {os : List Outcome} (hl : M ⟨Φ, l⟩ = some (.val v))
    (hK : Keys w.ctx M ts rk os) (hval : Valid w M (⟨Φ, l⟩ :: rk)) {κ : Place} (hκ : κ ∈ rk)
    (hlκ : (⟨Φ, l⟩ : Place) ≠ κ) {p : Outcome} (hp : Late.MayOut w κ p) (hpp : p.HasPresent) :
    Late.MayBePresent w ⟨Φ, x⟩ := by
  obtain ⟨rk', os', hK', hmem⟩ :=
    keys_upd (R := ⟨Φ, l⟩ :: rk) (κ := κ) (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpp) hK
      (fun r h => List.mem_cons_of_mem _ h)
  obtain ⟨o', ho', hpo⟩ := strict_present (hmem hκ) hpp (keyedOut w.ctx Φ b)
  have hl' : upd M (⟨Φ, l⟩ :: rk) κ p ⟨Φ, l⟩ = some (.val v) :=
    (upd_ne List.mem_cons_self hlκ).trans hl
  exact mbp_of_step (hstep _ _ _ _ hl' hK' ho') he hc (fun r x h => upd_valid hval hp r x h) hpo
    fun y hy h => absurd h (hcut y hy)

/-- The run of `unique` or `index` that reads each on its own, with a place `κ` it reads that may
have a `present` source: with that outcome there it gives one. -/
theorem keysW_top {Φ : Frame} {x l : Expr} {b : Bool}
    (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true)) {v : Value} {ts : List Thunk}
    (hl : Late.MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) {rk : List Place}
    {os : List Outcome} (hK : Late.KeysW w ts rk os) {κ : Place} (hκ : κ ∈ rk) {p : Outcome}
    (hp : Late.MayOut w κ p) (hpp : p.HasPresent) (hcut : ¬ w.CutAt Φ l) :
    Late.MayBePresent w ⟨Φ, x⟩ := by
  obtain ⟨rk', os', hK', hmem⟩ := keysW_upd hp (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpp) ts hK hκ
  obtain ⟨o', ho', hpo⟩ := strict_present hmem hpp (keyedOut w.ctx Φ b)
  exact ⟨o', Late.MayOut.step (M := fun _ => none) (Late.AStep.keys hx hl hv hK' ho') (none_reads _), hpo⟩

/-- **L.4, keys.** A run of `unique` or `index` that reads a place that may have a `present` source
(the list, an element, or a member of a key): the place may have one too. With no such place read,
every place read has at most one outcome (`pinned`), so `Keys` is concrete. -/
theorem fam_keys_read_top (T : w.Tops) {Φ : Frame} {x l : Expr} (hx : x = .unique l ∨ x = .index l)
    {M : Memo} {rs : List Place} {o : Outcome} (hA : Late.AStep w M ⟨Φ, x⟩ rs o) (hval : Valid w M rs)
    {κ : Place} (hκ : κ ∈ rs) (hm : Late.MayBePresent w κ) : Late.MayBePresent w ⟨Φ, x⟩ := by
  obtain ⟨p, hp, hpp⟩ := hm
  have hlist : (⟨Φ, l⟩ : Place) = κ → Late.MayBePresent w ⟨Φ, x⟩ := by
    rintro rfl
    exact fam_keys_top hx ⟨p, hp, hpp⟩
  by_cases hcut : w.CutAt Φ l
  · exact fam_keys_top hx (T hcut.1 _ hcut.2)
  have hcut' : ∀ y, (x.through? = some y) → ¬ w.CutAt Φ y := by
    intro y hy
    rcases hx with rfl | rfl <;> cases hy <;> exact hcut
  rcases hx with rfl | rfl
  · cases hA with
    | step hs he hc =>
      cases hs with
      | unique hl hv hK ho =>
        rcases List.mem_cons.mp hκ with h | hκ'
        · exact hlist h.symm
        by_cases hlκ : (⟨Φ, l⟩ : Place) = κ
        · exact hlist hlκ
        exact keys_memo_top (b := false) (fun _ _ _ _ h1 h2 h3 => Step.unique h1 hv h2 h3) he hc hcut' hl
          hK hval hκ' hlκ hp hpp
      | uniqueNone =>
        simp only [List.mem_singleton] at hκ
        exact hlist hκ.symm
    | keys hx' hl hv hK ho =>
      have hx2 := hx'
      rcases hx' with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
      rcases List.mem_cons.mp hκ with h | hκ'
      · exact hlist h.symm
      exact keysW_top hx2 hl hv hK hκ' hp hpp hcut
  · cases hA with
    | step hs he hc =>
      cases hs with
      | index hl hv hK ho =>
        rcases List.mem_cons.mp hκ with h | hκ'
        · exact hlist h.symm
        by_cases hlκ : (⟨Φ, l⟩ : Place) = κ
        · exact hlist hlκ
        exact keys_memo_top (b := true) (fun _ _ _ _ h1 h2 h3 => Step.index h1 hv h2 h3) he hc hcut' hl
          hK hval hκ' hlκ hp hpp
      | indexNone =>
        simp only [List.mem_singleton] at hκ
        exact hlist hκ.symm
    | keys hx' hl hv hK ho =>
      have hx2 := hx'
      rcases hx' with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
      rcases List.mem_cons.mp hκ with h | hκ'
      · exact hlist h.symm
      exact keysW_top hx2 hl hv hK hκ' hp hpp hcut

end Family

end QueryDepthW

end Lemma.Ir
