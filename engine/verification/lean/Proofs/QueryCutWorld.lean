module

public import Proofs.QueryCutValues
public import Proofs.QueryChangesMono
public import Proofs.QueryFamilyKeys

/-! **The world of a round of the query is a family world** (`cut_fam`): a world with late reads over the
requests that a plan may accept, whose table holds what the rounds before found.

Every late read is taken from the table, so every other read of a good place is of a good place below
it, and one induction on the order of the places (`μ`) gives what holds of every good place (`At`): its
reads are below it, its values are good and clean, and below it when it does not change, and the world
covers the one with no table (`At.cov`): an outcome there is one here, or the place may have a
`present` source here. So the places that may change are those that may have such a source. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Late

open QueryDepthW QueryDepthW.Rank QueryDepthW.Family QueryDepthW.QueryTwo ChangesMono

/-- The world with no table, whose places that may change are `Ch`. -/
abbrev World.truth (w : World) (Ch : Place → Prop) : Ir.World := (w.toWorld.withChanges Ch).deeper 0

/-- **A world of a round**: `Ch` are the places that may change in the world with no table, over a
request that supplies nothing, and the table holds good, clean values and elements of that world. -/
structure Round (w : World) (A : Annotations) (Ch : Place → Prop) : Prop where
  cut : w.cut
  hyp : TS.Hyp w A
  rows : w.Rows
  req : ∀ k, w.ctx.req k = none
  sound : w.Sound
  changes : ∀ π, w.Changes π ↔ Ch π ∧ GoodP w A π
  fix : ∀ {π}, GoodP w A π → (Ch π ↔ Ir.MayBePresent (w.truth Ch) π)
  out : ∀ {ρ : Place} {v : Value}, GoodP w A ρ → w.out ρ (.val v) → LooseV w A v ∧ CleanV w.ctx.prog A v
  elem : ∀ {ρ : Place} {t : Thunk}, GoodP w A ρ → w.elem ρ t → LooseT w A t ∧ CleanT w.ctx.prog A t

/-- What the induction proves of a good place. -/
structure At (w : World) (A : Annotations) (Ch : Place → Prop) (π : Place) : Prop where
  cov : ∀ {o}, Ir.MayOut (w.truth Ch) π o → MayOut w π o ∨ MayBePresent w π
  fact : ∀ {o}, MayOut w π o → Fact w A π o
  elem : ∀ {t}, ElemFrom w π t → LooseT w A t ∧ CleanT w.ctx.prog A t ∧ (w.Tight π → GoodT w A π t)
  read : ∀ {ρ}, MayRead' w π ρ → GoodP w A ρ ∧ μ w A ρ < μ w A π
  step : ∀ {M : Memo} {rs : List Place} {o : Outcome}, AStep w M π rs o →
    (∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') → ∀ r ∈ rs, GoodP w A r ∧ μ w A r < μ w A π

/-- The good places below `π` satisfy `At`. -/
def Below (w : World) (A : Annotations) (Ch : Place → Prop) (π : Place) : Prop :=
  ∀ ρ, GoodP w A ρ → μ w A ρ < μ w A π → At w A Ch ρ

variable {w : World} {A : Annotations} {Ch : Place → Prop}

/-! ## Operands -/

theorem good_operand (H : TS.Hyp w A) {Φ : Frame} {e l : Expr} (hg : GoodP w A ⟨Φ, e⟩)
    (h : e.bodyOp?.map (·.1) = some l ∨ e.picksFrom? = some l ∨ e = .unique l ∨ e = .index l) :
    GoodP w A ⟨Φ, l⟩ ∧ μ w A ⟨Φ, l⟩ < μ w A ⟨Φ, e⟩ :=
  (ranked_operand H hg.1 h).imp_left fun h => ⟨h, hg.2⟩

theorem good_project (H : TS.Hyp w A) {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
    (hg : GoodP w A ⟨Φ, .project e l ds ty⟩) :
    GoodP w A ⟨Φ, e⟩ ∧ μ w A ⟨Φ, e⟩ < μ w A ⟨Φ, .project e l ds ty⟩ :=
  (RKR.project_operand H hg.1).imp_left fun h => ⟨h, hg.2⟩

theorem good_through (H : TS.Hyp w A) {Φ : Frame} {e x : Expr} (hg : GoodP w A ⟨Φ, e⟩)
    (h : e.through? = some x) : GoodP w A ⟨Φ, x⟩ ∧ μ w A ⟨Φ, x⟩ < μ w A ⟨Φ, e⟩ := by
  cases e <;> simp only [Expr.through?, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · exact good_project H hg
  · exact good_operand H hg (Or.inr (Or.inl rfl))
  · exact good_operand H hg (Or.inr (Or.inl rfl))
  · exact good_operand H hg (Or.inr (Or.inr (Or.inl rfl)))
  · exact good_operand H hg (Or.inr (Or.inr (Or.inr rfl)))
  · exact (RKB.part H (by simp [Expr.parts]) rfl (by simp [Expr.IsGiven]) (by simp) (by simp)
      hg.1).imp_left fun h => ⟨h, hg.2⟩

/-- A step whose place `x` (`Expr.through?`) has no value that is not rigid takes nothing through it. -/
theorem short_of {c : Ctx} {M : Memo} {π : Place} {rs : List Place} {o : Outcome} (h : Step c M π rs o)
    {x : Expr} (hx : π.expr.through? = some x)
    (hr : ∀ v, M ⟨π.frame, x⟩ = some (.val v) → v.Rigid) : Short π x rs o := by
  have ni : ∀ {j : Instance}, ¬ (Value.inst j).Rigid := fun h => by
    cases h with | scalar h => simp [view] at h
  have nl : ∀ {v : Value} {ts}, v.asList? = some ts → ¬ v.Rigid := fun hv h => by
    rw [h.asList_none] at hv; cases hv
  cases h <;> simp only [Expr.through?, reduceCtorEq, Option.some.injEq] at hx <;> subst hx <;>
    simp only at hr
  case project h _ _ _ => exact absurd (hr _ h) ni
  case projectNone _ hn => exact .none (Or.inl rfl) hn
  case first h hv _ => exact absurd (hr _ h) (nl hv)
  case firstEmpty h hv => exact absurd (hr _ h) (nl hv)
  case firstNone _ hn => exact .none (Or.inl rfl) hn
  case last h hv _ _ => exact absurd (hr _ h) (nl hv)
  case lastEmpty h hv => exact absurd (hr _ h) (nl hv)
  case lastNone _ hn => exact .none (Or.inl rfl) hn
  case unique h hv _ _ => exact absurd (hr _ h) (nl hv)
  case uniqueNone _ hn => exact .none (Or.inl rfl) hn
  case index h hv _ _ => exact absurd (hr _ h) (nl hv)
  case indexNone _ hn => exact .none (Or.inl rfl) hn
  case lookup hg ho =>
    refine .none (Or.inr ⟨_, _, rfl⟩) ?_
    rintro v rfl
    obtain ⟨vs, hvs, h⟩ := (Lemma.Ir.FSeek.strict_cases ho).resolve_left (by rintro ⟨_, _, h⟩; cases h)
    cases hg with
    | cons hM _ =>
      unfold lookupOut at h
      split at h
      · exact nl rfl (hr _ (hM.trans (by rw [mapM_value_head hvs _ rfl])))
      · cases h

/-! ## The places that may change -/

/-- What may have a `present` source here may have one in the world with no table. -/
theorem Round.present (R : Round w A Ch) {π : Place} (h : MayBePresent w π) :
    Ir.MayBePresent (w.truth Ch) π :=
  mbp_mono (w := w.toWorld) (Ch := w.Changes) R.req (fun ρ h => ((R.changes ρ).mp h).1) (h.sound R.sound)

/-- A good place changes when it may have a `present` source. -/
theorem Round.change (R : Round w A Ch) {π : Place} (hg : GoodP w A π) (h : MayBePresent w π) :
    w.Changes π :=
  (R.changes π).mpr ⟨(R.fix hg).mpr (R.present h), hg⟩

theorem At.top {π : Place} (a : At w A Ch π) (h : Ir.MayBePresent (w.truth Ch) π) :
    MayBePresent w π :=
  let ⟨o, ho, hp⟩ := h
  (a.cov ho).elim (fun h => ⟨o, h, hp⟩) id

/-- The places that change may have a `present` source. -/
theorem Round.top (R : Round w A Ch) {π : Place} (a : At w A Ch π) (h : w.Changes π) :
    MayBePresent w π :=
  a.top ((R.fix ((R.changes π).mp h).2).mp ((R.changes π).mp h).1)

theorem rigid_out {π : Place} {o : Outcome} (h : MayBePresent w π) (hv : ∀ v, o = .val v → v.Rigid) :
    MayOut w π o :=
  let ⟨_, h₁, hp⟩ := h
  .free h₁ hp hv

theorem fact_rigid (S : w.Sound) {π : Place} {o : Outcome} (h : MayOut w π o)
    (hv : ∀ v, o = .val v → v.Rigid) : Fact w A π o where
  out := h.sound S
  rank _ _ := outRk_rigid hv
  loose _ v h := ⟨π, goodV_rigid (hv v h)⟩
  row _ _ _ v h := by
    have := hv v h
    refine ⟨fun dd _ i hi => ?_, fun dd _ ts hts => ?_⟩
    · subst hi; cases this with | scalar h => simp [view] at h
    · rw [this.asList_none] at hts; cases hts
  clean _ _ v h := cleanV_rigid (hv v h)

/-! ## The reads of a step -/

/-- The reads of a step at a good place are good and below it, when their outcomes are of the world and
nothing is taken through the value of a place that changes. -/
theorem step_reads (R : Round w A Ch) {π : Place} (hg : GoodP w A π) (B : Below w A Ch π) {M : Memo}
    {rs : List Place} {o : Outcome} (hs : Step w.ctx M π rs o)
    (hval : ∀ r ∈ rs, GoodP w A r → μ w A r < μ w A π → ∀ x, M r = some x → MayOut w r x)
    (hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩)
    (hl : ∀ x, π.expr.through? = some x → w.Changes ⟨π.frame, x⟩ →
      rs = [⟨π.frame, x⟩] ∨ ∃ t ks, π.expr = .lookup t ks) :
    ∀ r ∈ rs, GoodP w A r ∧ μ w A r < μ w A π := by
  by_cases hch : ∃ x, π.expr.through? = some x ∧ w.Changes ⟨π.frame, x⟩ ∧ ∀ t ks, π.expr ≠ .lookup t ks
  · obtain ⟨x, hx, hx', hn⟩ := hch
    obtain rfl := (hl x hx hx').resolve_right fun ⟨t, ks, h⟩ => hn t ks h
    intro r hr
    rw [List.mem_singleton.mp hr]
    exact good_through R.hyp hg hx
  · have key : ∀ (k : Nat) (σ : Place), rs[k]? = some σ → GoodP w A σ ∧ μ w A σ < μ w A π := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro σ hk
        refine cut_step_rank R.hyp R.cut (fun _ _ _ _ => R.req _) hg hs hk (fun r hr o hM => ?_)
          (fun x hx hn h => hch ⟨x, hx, h, hn⟩) hc
        obtain ⟨i, hi, hri⟩ := RankPrefix.mem_take_index hr
        obtain ⟨hgr, hlt⟩ := ih i hi r hri
        exact (B r hgr hlt).fact (hval r (List.mem_of_getElem? hri) hgr hlt o hM)
    intro r hr
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    exact key k _ (List.getElem?_eq_getElem hk)

/-- The memo `M` with a `present` outcome for each value that is not rigid of a place that may have a
`present` source. -/
noncomputable def lost (w : World) (M : Memo) : Memo := fun r =>
  if (∃ v, M r = some (.val v) ∧ ¬ v.Rigid) ∧ MayBePresent w r then some (pw w.toWorld r) else M r

theorem lost_lose (M : Memo) (rs : List Place) : LMemo M (lost w M) rs := by
  intro ρ _ x hx
  unfold lost
  split
  · rename_i h
    obtain ⟨⟨v, hv, hr⟩, -⟩ := h
    rw [hx] at hv
    exact ⟨_, rfl, Or.inr ⟨⟨v, Option.some.inj hv, hr⟩, pw_present _ _⟩⟩
  · exact ⟨x, hx, Or.inl rfl⟩

theorem lost_valid {M : Memo} {r : Place} (h : ∀ x, M r = some x → MayOut w r x ∨ MayBePresent w r)
    {x : Outcome} (hx : lost w M r = some x) :
    MayOut w r x ∧ ((∃ v, x = .val v ∧ ¬ v.Rigid) → ¬ MayBePresent w r) := by
  unfold lost at hx
  split at hx
  · rename_i hm
    cases hx
    exact ⟨rigid_out hm.2 pw_noVal, fun ⟨v, hv, hr⟩ => absurd (pw_noVal v hv) hr⟩
  · rename_i hn
    have hv : (∃ v, x = .val v ∧ ¬ v.Rigid) → ¬ MayBePresent w r := fun ⟨v, hv, hr⟩ hm =>
      hn ⟨⟨v, hv ▸ hx, hr⟩, hm⟩
    refine ⟨(h x hx).elim id fun hm => rigid_out hm fun v hv' => ?_, hv⟩
    by_contra hr
    exact hv ⟨v, hv', hr⟩ hm

/-- **A step whose reads are covered** gives its outcome, or one with a `present` source, from outcomes
of the world, where a place that may have a `present` source has no value that is not rigid. -/
theorem lost_step (R : Round w A Ch) {π : Place} (hg : GoodP w A π) (B : Below w A Ch π) {M : Memo}
    {rs : List Place} {o : Outcome} (hs : Step w.ctx M π rs o) (he : ¬ π.IsElement)
    (hval : ∀ r ∈ rs, GoodP w A r → μ w A r < μ w A π → ∀ x, M r = some x → MayOut w r x ∨ MayBePresent w r)
    (hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) :
    ∃ (M' : Memo) (rs' : List Place) (o' : Outcome), AStep w M' π rs' o' ∧ Step w.ctx M' π rs' o' ∧
      Kept o o' ∧ ∀ r ∈ rs', (GoodP w A r ∧ μ w A r < μ w A π) ∧ ∀ x, M' r = some x → MayOut w r x ∧
        ((∃ v, x = .val v ∧ ¬ v.Rigid) → ¬ MayBePresent w r) := by
  obtain ⟨rs', o', hs', hsub, hk⟩ := step_lose R.req hs (lost_lose (w := w) M rs)
  have hv : ∀ r ∈ rs', GoodP w A r → μ w A r < μ w A π → ∀ x, lost w M r = some x → MayOut w r x ∧
      ((∃ v, x = .val v ∧ ¬ v.Rigid) → ¬ MayBePresent w r) := fun r hr hgr hlt x hx =>
    lost_valid (hval r (hsub r hr) hgr hlt) hx
  have hsh : ∀ x, π.expr.through? = some x → w.Changes ⟨π.frame, x⟩ → Short π x rs' o' := by
    intro x hx hch
    obtain ⟨hgx, hlt⟩ := good_through R.hyp hg hx
    refine short_of hs' hx fun v hv => ?_
    by_contra hr
    unfold lost at hv
    split at hv
    · exact hr (pw_noVal v (Option.some.inj hv))
    · rename_i hn
      exact hn ⟨⟨v, hv, hr⟩, R.top (B _ hgx hlt) hch⟩
  have hgd := step_reads R hg B hs' (fun r hr hgr hlt x hx => (hv r hr hgr hlt x hx).1) hc
    fun x hx hch => (hsh x hx hch).1
  exact ⟨_, rs', o', .step hs' he hc fun x hx hch => hsh x hx hch.2, hs', hk,
    fun r hr => ⟨hgd r hr, hv r hr (hgd r hr).1 (hgd r hr).2⟩⟩

/-! ## The elements of a list that does not change -/

section Elems

variable (R : Round w A Ch) {Φ : Frame} {x l : Expr} (hgl : GoodP w A ⟨Φ, l⟩)
  (hlt : μ w A ⟨Φ, l⟩ < μ w A ⟨Φ, x⟩) (B : Below w A Ch ⟨Φ, x⟩) (hc : ¬ w.Changes ⟨Φ, l⟩)
  {v : Value} (hl : MayOut w ⟨Φ, l⟩ (.val v)) {ts : List Thunk} (hv : v.asList? = some ts)
  {t : Thunk} (ht : t ∈ ts)

include R hgl hlt B hc hl hv ht

theorem elem_good : GoodT w A ⟨Φ, l⟩ t ∧ CleanT w.ctx.prog A t :=
  have hf := (B _ hgl hlt).fact hl
  ⟨RKR.goodT_asList (hf.rank hgl (fun _ => hc) _ rfl) hv ht, (hf.clean R.cut hgl _ rfl).elem hv ht⟩

theorem elem_reads : ∀ r ∈ t.reads, GoodP w A r ∧ μ w A r < μ w A ⟨Φ, x⟩ := fun r hr =>
  have h := elem_good R hgl hlt B hc hl hv ht
  (RKR.reads_lt h.1 hlt r hr).imp_left fun hg => ⟨hg, fun _ => h.2.reads hr⟩

/-- An instance that an element may be is good and clean. -/
theorem elem_inst {j : Instance} (hj : ForceOut w t (.val (.inst j))) :
    GoodI w A j ∧ CleanI w.ctx.prog A j := by
  have h := elem_good R hgl hlt B hc hl hv ht
  cases hj with
  | ready =>
    obtain ⟨h, hcl⟩ := h
    cases h with
    | ready h => cases hcl with | ready hcl => exact ⟨RKR.goodI_of h, hcl.inst⟩
  | pending hm =>
    have hr := elem_reads R hgl hlt B hc hl hv ht _ List.mem_cons_self
    have hf := (B _ hr.1 hr.2).fact hm
    exact ⟨hf.goodI hr.1, (hf.clean R.cut hr.1 _ rfl).inst⟩

/-- The places of the key of a row that `unique` and `index` read. -/
theorem elem_keys (hg : GoodP w A ⟨Φ, x⟩) (hx : x = .unique l ∨ x = .index l) {j : Instance}
    (hj : ForceOut w t (.val (.inst j))) {ps : List Place} (hk : keyPlaces w.ctx.prog j = some ps) :
    ∀ p ∈ ps, GoodP w A p ∧ μ w A p < μ w A ⟨Φ, x⟩ := by
  intro p hp
  have hi := elem_inst R hgl hlt B hc hl hv ht hj
  refine (RKR.keyPlaces_elem R.hyp hg.1 hx (.list (hl.sound R.sound) hv ht) (hj.sound R.sound) hi.1 hk
    hp).imp_left fun h => ⟨h, fun _ => ?_⟩
  obtain ⟨-, l', m, -, -, rfl⟩ := TS.keyPlaces_mem hk hp
  exact hi.2.frameOf _

end Elems

/-! ## The world covers the one with no table -/

/-- Forcing a thunk whose place is covered. -/
theorem force_cov {M : Memo} {t : Thunk} {rt : List Place} {o : Outcome} (h : Forces M t rt o)
    (hr : ∀ r ∈ rt, ∀ x, M r = some x → MayOut w r x ∨ MayBePresent w r) :
    ∃ M' o', Forces M' t rt o' ∧ Kept o o' ∧ ∀ r x, M' r = some x → MayOut w r x := by
  cases h with
  | ready => exact ⟨fun _ => none, _, .ready, Or.inl rfl, fun _ _ h => by cases h⟩
  | pending h =>
    rcases hr _ List.mem_cons_self _ h with h | ⟨p, hp, hpp⟩
    · exact ⟨single _ o, o, .pending (single_eq _ _), Or.inl rfl, single_valid h⟩
    · exact ⟨single _ p, p, .pending (single_eq _ _), Or.inr hpp, single_valid hp⟩

theorem cov_step {M : Memo} {π : Place} {rs : List Place} {o o' : Outcome} (h : AStep w M π rs o')
    (hr : ∀ r ∈ rs, ∀ x, M r = some x → MayOut w r x) (hk : Kept o o') :
    MayOut w π o ∨ MayBePresent w π := by
  have ho := MayOut.step h hr
  rcases hk with rfl | hp
  · exact Or.inl ho
  · exact Or.inr ⟨o', ho, hp⟩

/-- The members of a key, each an outcome or a `present` one. -/
theorem keys_covered : ∀ (ps : List Place) (oks : List Outcome), oks.length = ps.length →
    (∀ (n : Nat) p x, ps[n]? = some p → oks[n]? = some x → MayOut w p x ∨ MayBePresent w p) →
    ∃ oks', oks'.length = ps.length ∧
      (∀ (n : Nat) p x, ps[n]? = some p → oks'[n]? = some x → MayOut w p x) ∧
      (oks' = oks ∨ ∃ y ∈ oks', y.HasPresent)
  | [], [], _, _ => ⟨[], rfl, fun _ _ _ h => by simp at h, Or.inl rfl⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | p :: ps, x :: oks, hl, hk => by
    obtain ⟨oks', hl', hk', hos⟩ := keys_covered ps oks (by simpa using hl)
      fun n p' x' h1 h2 => hk (n + 1) p' x' (by simpa using h1) (by simpa using h2)
    obtain ⟨y, hy, hyx⟩ : ∃ y, MayOut w p y ∧ Kept x y := by
      rcases hk 0 p x (by simp) (by simp) with h | ⟨y, hy, hyp⟩
      · exact ⟨x, h, Or.inl rfl⟩
      · exact ⟨y, hy, Or.inr hyp⟩
    refine ⟨y :: oks', by simp [hl'], fun n p' x' h1 h2 => ?_, ?_⟩
    · cases n with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
        subst h1 h2
        exact hy
      | succ n => exact hk' n p' x' (by simpa using h1) (by simpa using h2)
    · rcases hyx with rfl | hyp
      · rcases hos with rfl | ⟨z, hz, hzp⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, hzp⟩
      · exact Or.inr ⟨y, List.mem_cons_self, hyp⟩

/-- What `unique` and `index` read of a list: the same outcomes, or outcomes one of which has a
`present` source. -/
theorem keysW_cov {c : Ir.World} (hcx : c.ctx = w.ctx) : ∀ {ts : List Thunk} {rs : List Place} {os : List Outcome},
    Ir.KeysW c ts rs os →
    (∀ t ∈ ts, ∀ {o}, Ir.ForceOut c t o → ForceOut w t o ∨ ∃ p, ForceOut w t p ∧ p.HasPresent) →
    (∀ t ∈ ts, ∀ {j}, ForceOut w t (.val (.inst j)) → ∀ {ps}, keyPlaces w.ctx.prog j = some ps →
      ∀ p ∈ ps, ∀ {x}, Ir.MayOut c p x → MayOut w p x ∨ MayBePresent w p) →
    ∃ rs' os', KeysW w ts rs' os' ∧ (os' = os ∨ ∃ y ∈ os', y.HasPresent)
  | _, _, _, .nil, _, _ => ⟨[], [], .nil, Or.inl rfl⟩
  | _, _, _, .cons hF hp hl hk hr, hf, hks => by
    obtain ⟨rr', os', hr', hos⟩ := keysW_cov hcx hr (fun t ht => hf t (List.mem_cons_of_mem _ ht))
      fun t ht => hks t (List.mem_cons_of_mem _ ht)
    rw [hcx] at hp
    rcases hf _ List.mem_cons_self hF with hF' | ⟨p, hF', hpp⟩
    · obtain ⟨oks', hl', hk', hoks⟩ := keys_covered _ _ hl fun n p x h1 h2 =>
        hks _ List.mem_cons_self hF' hp p (List.mem_of_getElem? h1) (hk n p x h1 h2)
      refine ⟨_, _, .cons hF' hp hl' hk' hr', ?_⟩
      rcases hoks with rfl | ⟨y, hy, hyp⟩
      · rcases hos with rfl | ⟨y, hy, hyp⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨y, by simp [hy], hyp⟩
      · exact Or.inr ⟨y, by simp [hy], hyp⟩
    · exact ⟨_, _, .none hF' (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpp) hr', Or.inr ⟨_, List.mem_cons_self, hpp⟩⟩
  | _, _, _, .none hF hn hr, hf, hks => by
    obtain ⟨rr', os', hr', hos⟩ := keysW_cov hcx hr (fun t ht => hf t (List.mem_cons_of_mem _ ht))
      fun t ht => hks t (List.mem_cons_of_mem _ ht)
    rcases hf _ List.mem_cons_self hF with hF' | ⟨p, hF', hpp⟩
    · refine ⟨_, _, .none hF' hn hr', ?_⟩
      rcases hos with rfl | ⟨y, hy, hyp⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hyp⟩
    · exact ⟨_, _, .none hF' (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpp) hr', Or.inr ⟨_, List.mem_cons_self, hpp⟩⟩

/-- A projection of an instance that its operand may be, whose member may have a `present` source. -/
theorem member_top {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {j : Instance}
    {D : Definition} {m : MemberDecl} (hc : w.Changes ⟨Φ, e⟩ → MayBePresent w ⟨Φ, e⟩)
    (hj : MayOut w ⟨Φ, e⟩ (.val (.inst j)))
    (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
    (hρ : MayBePresent w ⟨j.frame l, m.expr⟩) : MayBePresent w ⟨Φ, .project e l ds ty⟩ := by
  by_cases hc' : w.CutAt Φ e
  · exact proj_none (hc hc'.2)
  · obtain ⟨p, hp, hpp⟩ := hρ
    exact ⟨p, .step (.member hj hD hm (single_eq _ _) fun h => absurd h hc') (fun r _ x h =>
      single_valid hp r x h), hpp⟩

/-- The member that a projection reads is good and below it, when it is not read late. -/
theorem member_below (R : Round w A Ch) {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
    (hg : GoodP w A ⟨Φ, .project e l ds ty⟩) (B : Below w A Ch ⟨Φ, .project e l ds ty⟩) {j : Instance}
    {D : Definition} {m : MemberDecl} (hj : MayOut w ⟨Φ, e⟩ (.val (.inst j)))
    (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
    (hl : w.Changes ⟨Φ, e⟩ → j.path ≠ rowPath) :
    GoodP w A ⟨j.frame l, m.expr⟩ ∧ μ w A ⟨j.frame l, m.expr⟩ < μ w A ⟨Φ, .project e l ds ty⟩ := by
  obtain ⟨hge, hlt⟩ := good_project R.hyp hg
  have hf := (B _ hge hlt).fact hj
  refine (RKR.project_lt R.hyp hg.1 hf.out (hf.goodI hge) hD hm
    fun ⟨d, Γ, ops, a, dd, hd, ho, hF, hT⟩ => ?_).imp_left
      fun h => ⟨h, fun hc => (hf.clean hc hge _ rfl).inst.frameOf _⟩
  by_cases hc : w.Changes ⟨Φ, e⟩
  · exact hl hc
  · exact (hf.row R.cut hge (fun _ => hc) _ rfl).1 dd ⟨Γ, hd ▸ ho.toT, hF, hT⟩ _ rfl

theorem cov_astep (R : Round w A Ch) {π : Place} (hg : GoodP w A π) (B : Below w A Ch π) {M : Memo}
    {rs : List Place} {o : Outcome} (h : Ir.AStep (w.truth Ch) M π rs o)
    (hr : ∀ r ∈ rs, ∀ x, M r = some x → Ir.MayOut (w.truth Ch) r x) :
    MayOut w π o ∨ MayBePresent w π := by
  have nch : ∀ {ρ}, ¬ Ch ρ → ¬ w.Changes ρ := fun h h' => h ((R.changes _).mp h').1
  cases h with
  | step hs he hc =>
    obtain ⟨M', rs', o', hA, -, hk, hd⟩ := lost_step R hg B hs he
      (fun r hr' hgr hlt x hx => (B r hgr hlt).cov (hr r hr' x hx)) fun l b hb => nch (hc l b hb)
    exact cov_step hA (fun r hr x hx => ((hd r hr).2 x hx).1) hk
  | supplied hb hD hm hs ho =>
    exact Or.inr (present_of fun _ hv => .opened hb hD hm hs hv)
  | openReads hb hD hm hs =>
    exact Or.inr (present_of fun _ hv => .opened hb hD hm (Or.inl hs) hv)
  | @member _ Φ e l ds ty j D m _ hj hD hm hM =>
    obtain ⟨hge, hlt⟩ := good_project R.hyp hg
    by_cases hp : MayBePresent w ⟨Φ, e⟩
    · exact Or.inr (proj_none hp)
    have hc : ¬ w.Changes ⟨Φ, e⟩ := fun h => hp (R.top (B _ hge hlt) h)
    have hj' := ((B _ hge hlt).cov hj).resolve_right hp
    obtain ⟨hgm, hlm⟩ := member_below R hg B hj' hD hm fun h => absurd h hc
    rcases (B _ hgm hlm).cov (hr _ (by simp) _ hM) with h | h
    · exact Or.inl (.step (.member hj' hD hm (single_eq _ _) fun h => absurd h.2 hc) fun r _ x hx =>
        single_valid h r x hx)
    · exact Or.inr (member_top (fun h => absurd h hc) hj' hD hm h)
  | @head _ Φ l v t ts rt _ hl hv hF =>
    obtain ⟨hgl, hlt⟩ := good_operand R.hyp hg (Or.inr (Or.inl rfl))
    by_cases hp : MayBePresent w ⟨Φ, l⟩
    · exact Or.inr (first_none hp)
    have hc : ¬ w.Changes ⟨Φ, l⟩ := fun h => hp (R.top (B _ hgl hlt) h)
    have hl' := ((B _ hgl hlt).cov hl).resolve_right hp
    have hd := elem_reads R hgl hlt B hc hl' hv List.mem_cons_self
    obtain ⟨M', o', hF', hk, hv'⟩ := force_cov (w := w) hF fun r hr' x hx => by
      rw [Lemma.Ir.QuerySimStepList.forces_reads hF] at hr'
      exact (B r (hd r hr').1 (hd r hr').2).cov (hr r (List.mem_cons_of_mem _ (by rw [Lemma.Ir.QuerySimStepList.forces_reads hF]; exact hr')) x hx)
    exact cov_step (.head hl' hv hF' fun h => hc h.2) (fun r _ x hx => hv' r x hx) hk
  | @tail _ Φ l v t ts rt _ hl hv ht hF =>
    obtain ⟨hgl, hlt⟩ := good_operand R.hyp hg (Or.inr (Or.inl rfl))
    by_cases hp : MayBePresent w ⟨Φ, l⟩
    · exact Or.inr (last_none hp)
    have hc : ¬ w.Changes ⟨Φ, l⟩ := fun h => hp (R.top (B _ hgl hlt) h)
    have hl' := ((B _ hgl hlt).cov hl).resolve_right hp
    have hd := elem_reads R hgl hlt B hc hl' hv (List.mem_of_getLast? ht)
    obtain ⟨M', o', hF', hk, hv'⟩ := force_cov (w := w) hF fun r hr' x hx => by
      rw [Lemma.Ir.QuerySimStepList.forces_reads hF] at hr'
      exact (B r (hd r hr').1 (hd r hr').2).cov (hr r (List.mem_cons_of_mem _ (by rw [Lemma.Ir.QuerySimStepList.forces_reads hF]; exact hr')) x hx)
    exact cov_step (.tail hl' hv ht hF' fun h => hc h.2) (fun r _ x hx => hv' r x hx) hk
  | @found _ Φ l cond v ts k t rt _ hl hv ht hf hcd hF hch =>
    obtain ⟨hgl, hlt⟩ := good_operand R.hyp hg (Or.inl rfl)
    have hc := nch hch
    by_cases hp : MayBePresent w ⟨Φ, l⟩
    · exact absurd (R.change hgl hp) hc
    have hl' := ((B _ hgl hlt).cov hl).resolve_right hp
    have hcond : ∀ k' t', ts[k']? = some t' → ∀ b, Ir.MayOut (w.truth Ch)
        ⟨Φ.extend (.find l cond) t' (k' + 1), cond⟩ (.val (.bool b)) →
        MayOut w ⟨Φ.extend (.find l cond) t' (k' + 1), cond⟩ (.val (.bool b)) := by
      intro k' t' ht' b hb
      obtain ⟨hgc, hlc⟩ := body_good R.hyp hg rfl hc ((B _ hgl hlt).fact hl') hv
        (List.mem_of_getElem? ht') (Nat.succ_ne_zero k')
      exact ((B _ hgc hlc).cov hb).elim id fun h => rigid_out h fun v hv => by
        cases hv; exact Decide.rigid_bool b
    have hd := elem_reads R hgl hlt B hc hl' hv (List.mem_of_getElem? ht)
    obtain ⟨M', o', hF', hk, hv'⟩ := force_cov (w := w) hF fun r hr' x hx => by
      rw [Lemma.Ir.QuerySimStepList.forces_reads hF] at hr'
      exact (B r (hd r hr').1 (hd r hr').2).cov (hr r (List.mem_append_right _ (by rw [Lemma.Ir.QuerySimStepList.forces_reads hF]; exact hr')) x hx)
    exact cov_step (.found hl' hv ht (fun k' t' hk' ht' => hcond k' t' ht' _ (hf k' t' hk' ht'))
      (hcond k t ht _ hcd) hF' hc) (fun r _ x hx => hv' r x hx) hk
  | @keys _ Φ x l b v ts rs os _ hx hl hv hK ho =>
    have hx' : x = .unique l ∨ x = .index l := hx.imp (·.1) (·.1)
    obtain ⟨hgl, hlt⟩ := good_operand R.hyp hg (Or.inr (Or.inr hx'))
    by_cases hp : MayBePresent w ⟨Φ, l⟩
    · exact Or.inr (fam_keys_top hx' hp)
    have hc : ¬ w.Changes ⟨Φ, l⟩ := fun h => hp (R.top (B _ hgl hlt) h)
    have hl' := ((B _ hgl hlt).cov hl).resolve_right hp
    obtain ⟨rs', os', hK', hos⟩ := keysW_cov (w := w) (c := w.truth Ch) rfl hK (fun t ht o hF => by
        cases hF with
        | ready => exact Or.inl .ready
        | pending hm =>
          have hd := elem_reads R hgl hlt B hc hl' hv ht _ List.mem_cons_self
          exact ((B _ hd.1 hd.2).cov hm).imp .pending fun ⟨p, hp, hpp⟩ => ⟨p, .pending hp, hpp⟩)
      fun t ht j hj ps hps p hp x hm =>
        have hd := elem_keys R hgl hlt B hc hl' hv ht hg hx' hj hps p hp
        (B _ hd.1 hd.2).cov hm
    rcases hos with rfl | ⟨y, hy, hyp⟩
    · exact Or.inl (.step (.keys (M := fun _ => none) hx hl' hv hK' ho fun h => hc h.2)
        fun _ _ _ h => by cases h)
    · obtain ⟨o', ho', hp'⟩ := strict_present hy hyp (keyedOut w.ctx Φ b)
      exact Or.inr ⟨o', .step (.keys (M := fun _ => none) hx hl' hv hK' ho' fun h => hc h.2)
        (fun _ _ _ h => by cases h), hp'⟩

/-- An outcome of the world with no table is one here, or the place may have a `present` source. -/
theorem cov_out (R : Round w A Ch) {π : Place} {o : Outcome}
    (h : Ir.MayOut (w.truth Ch) π o) : GoodP w A π → Below w A Ch π →
    MayOut w π o ∨ MayBePresent w π :=
  match h with
  | .step hA hr => fun hg B => cov_astep R hg B hA hr
  | .free h₁ hp _ => fun hg B => Or.inr ((cov_out R h₁ hg B).elim (fun h => ⟨_, h, hp⟩) id)
  | .split h₁ h₂ hne hv => fun hg B =>
    (cov_out R h₁ hg B).elim (fun h₁' => (cov_out R h₂ hg B).imp_left fun h₂' => .split h₁' h₂' hne hv)
      Or.inr
  | .opened hb hD hm hs _ => fun _ _ => Or.inr (present_of fun _ hv => .opened hb hD hm hs hv)
  | .unknown he _ => fun _ _ => Or.inr (present_of fun _ hv => .unknown he hv)
  | .element hk _ _ => fun _ _ => Or.inr (present_of fun _ hv => .unknown (isElement_of_bound hk) hv)
  | .pick hx h₁ hp _ _ => fun hg B =>
    have hd := good_operand R.hyp hg (Or.inr (Or.inl hx))
    Or.inr (fam_pick_top hx ((B _ hd.1 hd.2).top ⟨_, h₁, hp⟩))
  | .pickFree hx h₁ hp _ => fun hg B =>
    have hd := good_operand R.hyp hg (Or.inr (Or.inl hx))
    Or.inr (fam_pick_top hx ((B _ hd.1 hd.2).top ⟨_, h₁, hp⟩))
  | .product h₁ hp _ => fun hg B =>
    have hd := good_operand R.hyp hg (Or.inl rfl)
    Or.inr (fam_bodyOp_top rfl ((B _ hd.1 hd.2).top ⟨_, h₁, hp⟩))
  | .changing (l := l) hb hc _ => fun hg B =>
    have hd := good_operand R.hyp hg (Or.inl (by simp [hb]))
    Or.inr (fam_bodyOp_top hb ((B _ hd.1 hd.2).top ((R.fix hd.1).mp hc)))
termination_by structural h

/-! ## Other places below a good place -/

/-- The body of a list operator at the unknown element of its list. -/
theorem good_body (H : TS.Hyp w A) {Φ : Frame} {e l b : Expr} (hg : GoodP w A ⟨Φ, e⟩)
    (hb : e.bodyOp? = some (l, b)) :
    GoodP w A ⟨Φ.extend e (.pending l Φ) 0, b⟩ ∧ μ w A ⟨Φ.extend e (.pending l Φ) 0, b⟩ < μ w A ⟨Φ, e⟩ :=
  (ranked_body H hg.1 hb).imp_left fun h => ⟨h, fun hc => (hg.2 hc).extend (.pending (hg.2 hc)) fun h =>
    absurd rfl h⟩

/-- The list that an unknown element is of. -/
theorem good_element (H : TS.Hyp w A) {Φ : Frame} {k : Nat} {l : Expr} {Ψ : Frame} {op : Expr}
    (hg : GoodP w A ⟨Φ, .binder k⟩) (hk : Φ.bound[k]? = some ((.pending l Ψ, 0), op)) :
    GoodP w A ⟨Ψ, l⟩ ∧ μ w A ⟨Ψ, l⟩ < μ w A ⟨Φ, .binder k⟩ :=
  (ranked_element H hg.1 hk).imp_left fun h => ⟨h, fun hc =>
    ((hg.2 hc).binder (k := k) (t := .pending l Ψ) (by rw [Frame.binders, List.getElem?_map, hk]; rfl)).reads
      (ρ := ⟨Ψ, l⟩) List.mem_cons_self⟩

theorem good_fallback (R : Round w A Ch) {Φ : Frame} {l : Nat} {e : Expr}
    (hg : GoodP w A ⟨Φ, .given l (some e)⟩) : GoodP w A ⟨Φ, e⟩ ∧ μ w A ⟨Φ, e⟩ < μ w A ⟨Φ, .given l (some e)⟩ := by
  refine (RKP.fallback_lt R.hyp hg.1 fun hL => ?_).imp_left fun h => ⟨h, hg.2⟩
  obtain ⟨-, -, -, -, -, -, -, hrq⟩ := RKP.leaf_given hL
  rcases hrq with ⟨n, hn⟩ | h0
  · rw [R.req] at hn
    cases hn
  · cases h0

/-- The instance that stands for the rows that a request may yet give is good. -/
theorem Round.row (R : Round w A Ch) (dd : Nat) : GoodI w A (.mk dd rowPath []) :=
  .mk (by
      have : Key.rows rowPath = 0 := rfl
      rw [this]
      exact Nat.zero_le _) (fun _ => R.rows) (Ren.ms_rowPath w.ctx dd) (by simp)

/-- The type of an instance that the operand of a projection may be. -/
theorem project_inst (H : TS.Hyp w A) {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
    (hg : GoodP w A ⟨Φ, .project e l ds ty⟩) {j : Instance} (hj : Ir.MayOut w ⟨Φ, e⟩ (.val (.inst j))) :
    InstTyW w.ctx.prog A j := by
  obtain ⟨⟨r, l', h⟩, -⟩ := hg.1.inv
  obtain ⟨d, Γ, ops, a, hd, hocc, hF, -⟩ := tiedW_inv (by simp) h
  have hP : PlaceTyW w.ctx.prog A ⟨Φ, .project e l ds ty⟩ d Γ a := ⟨hocc.toOcc, hF⟩
  obtain ⟨pa, hpa⟩ := TS.occ_part H hP.1 rfl (by simp [Expr.IsGiven])
    (show e ∈ (Expr.project e l ds ty).parts by simp [Expr.parts])
  obtain ⟨T0, hT0⟩ := TS.typedP_of H hP (by simp [Expr.IsSizeOf])
  cases hT0 with
  | project hT1 _ _ =>
    obtain ⟨j', hj', hi, -⟩ := TS.outOK_elem_val (TS.mayOut_ok H hj)
      (fun h0 => Lemma.Ir.Value.Rigid.ne_inst h0 j rfl) ⟨hpa, hF⟩ hT1
    cases hj'
    exact hi

/-- The member of an instance that the operand of a projection may be is a good place. -/
theorem member_goodP (R : Round w A Ch) {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
    (hg : GoodP w A ⟨Φ, .project e l ds ty⟩) (B : Below w A Ch ⟨Φ, .project e l ds ty⟩) {j : Instance}
    {D : Definition} {m : MemberDecl} (hj : MayOut w ⟨Φ, e⟩ (.val (.inst j)))
    (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m) :
    GoodP w A ⟨j.frame l, m.expr⟩ := by
  obtain ⟨hge, hlt⟩ := good_project R.hyp hg
  have hf := (B _ hge hlt).fact hj
  exact ⟨(member_good R.hyp (hf.goodI hge) (project_inst R.hyp hg hf.out) hD hm).1, fun hc =>
    (hf.clean hc hge _ rfl).inst.frameOf _⟩

/-- The expression of a projection has no type of a row. -/
theorem project_noRow (H : TS.Hyp w A) {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
    {j : Instance} (hj : Ir.MayOut w ⟨Φ, e⟩ (.val (.inst j))) :
    NoRow w.ctx.prog A ⟨Φ, .project e l ds ty⟩ := by
  rintro T hT ⟨Γ, ho, hF, ht⟩
  cases rowy_principal hT ht with
  | project hte hmm _ =>
    obtain ⟨a, hoc⟩ := ho.toOcc (A := A) H
    obtain ⟨pa, hpa⟩ := TS.occ_part H hoc rfl (by simp [Expr.IsGiven])
      (show e ∈ (Expr.project e l ds _).parts by simp [Expr.parts])
    obtain ⟨j', hj', -, S, hS, hd⟩ := TS.outOK_elem_val (TS.mayOut_ok H hj)
      (fun h0 => Lemma.Ir.Value.Rigid.ne_inst h0 j rfl) ⟨hpa, hF⟩ hte
    cases hj'
    simp only [Elem.instDefs, Option.some.injEq] at hS
    subst hS
    obtain ⟨T', -, hs⟩ := hmm _ hd
    exact callee_not_row hT hs

/-! ## The reads of a rule -/

theorem elementPlaces_mem {op e : Expr} {Φ : Frame} {ts : List Thunk} {ρ : Place}
    (h : ρ ∈ elementPlaces op Φ ts e) : ∃ t ∈ ts, ∃ n, ρ = ⟨Φ.extend op t (n + 1), e⟩ := by
  unfold elementPlaces at h
  obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp h
  exact ⟨ts[j], List.getElem_mem hj, j, rfl⟩

/-- The reads of `unique` and `index`. -/
theorem keysW_reads {p : Place → Prop} : ∀ {ts : List Thunk} {rs : List Place} {os : List Outcome},
    KeysW w ts rs os → (∀ t ∈ ts, ∀ r ∈ t.reads, p r) →
    (∀ t ∈ ts, ∀ {j}, ForceOut w t (.val (.inst j)) → ∀ {ps}, keyPlaces w.ctx.prog j = some ps →
      ∀ r ∈ ps, p r) → ∀ r ∈ rs, p r
  | _, _, _, .nil, _, _ => by simp
  | _, _, _, .cons hF hp _ _ hr, h1, h2 => by
    intro r hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact h1 _ List.mem_cons_self r hm
      · exact h2 _ List.mem_cons_self hF hp r hm
    · exact keysW_reads hr (fun t ht => h1 t (List.mem_cons_of_mem _ ht))
        (fun t ht => h2 t (List.mem_cons_of_mem _ ht)) r hm
  | _, _, _, .none _ _ hr, h1, h2 => by
    intro r hm
    rcases List.mem_append.mp hm with hm | hm
    · exact h1 _ List.mem_cons_self r hm
    · exact keysW_reads hr (fun t ht => h1 t (List.mem_cons_of_mem _ ht))
        (fun t ht => h2 t (List.mem_cons_of_mem _ ht)) r hm

/-- The outcomes that `unique` and `index` read: of the places read, or ready elements. -/
theorem keysW_outs : ∀ {ts : List Thunk} {rs : List Place} {os : List Outcome},
    KeysW w ts rs os → ∀ o ∈ os, (∃ r ∈ rs, MayOut w r o) ∨ ∃ v, o = .val v ∧ Thunk.ready v ∈ ts
  | _, _, _, .nil => by simp
  | _, _, _, .cons (t := t) (ps := ps) hF _ hl hk hr => by
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · cases hF with
      | ready => exact Or.inr ⟨_, rfl, List.mem_cons_self⟩
      | pending h => exact Or.inl ⟨_, by simp [Thunk.reads], h⟩
    · rcases List.mem_append.mp ho with ho | ho
      · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem ho
        have hn' : n < ps.length := hl ▸ hn
        exact Or.inl ⟨ps[n], by simp, hk n _ _ (List.getElem?_eq_getElem hn') (List.getElem?_eq_getElem hn)⟩
      · rcases keysW_outs hr o ho with ⟨r, hr, h⟩ | ⟨v, hv, h⟩
        · exact Or.inl ⟨r, List.mem_append_right _ hr, h⟩
        · exact Or.inr ⟨v, hv, List.mem_cons_of_mem _ h⟩
  | _, _, _, .none hF _ hr => by
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · cases hF with
      | ready => exact Or.inr ⟨_, rfl, List.mem_cons_self⟩
      | pending h => exact Or.inl ⟨_, by simp [Thunk.reads], h⟩
    · rcases keysW_outs hr o ho with ⟨r, hr, h⟩ | ⟨v, hv, h⟩
      · exact Or.inl ⟨r, List.mem_append_right _ hr, h⟩
      · exact Or.inr ⟨v, hv, List.mem_cons_of_mem _ h⟩

/-- The reads of the rule of a good place are good and below it. -/
theorem astep_reads (R : Round w A Ch) {π : Place} (hg : GoodP w A π) (B : Below w A Ch π) {M : Memo}
    {rs : List Place} {o : Outcome} (h : AStep w M π rs o)
    (hr : ∀ r ∈ rs, ∀ x, M r = some x → MayOut w r x) :
    ∀ r ∈ rs, GoodP w A r ∧ μ w A r < μ w A π := by
  cases h with
  | step hs he hc hl =>
    exact step_reads R hg B hs (fun r hr' _ _ => hr r hr') hc fun x hx hch => (hl x hx ⟨R.cut, hch⟩).1
  | supplied => simp
  | openReads _ _ _ _ _ _ _ hl => exact absurd R.cut hl
  | member hj hD hm _ hl =>
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · exact good_project R.hyp hg
    · exact member_below R hg B hj hD hm fun h => hl ⟨R.cut, h⟩
  | @head _ Φ l v t ts rt _ hl hv hF hn =>
    obtain ⟨hgl, hlt⟩ := good_operand R.hyp hg (Or.inr (Or.inl rfl))
    intro r hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact ⟨hgl, hlt⟩
    · rw [Lemma.Ir.QuerySimStepList.forces_reads hF] at hr'
      exact elem_reads R hgl hlt B (fun h => hn ⟨R.cut, h⟩) hl hv List.mem_cons_self r hr'
  | @tail _ Φ l v t ts rt _ hl hv ht hF hn =>
    obtain ⟨hgl, hlt⟩ := good_operand R.hyp hg (Or.inr (Or.inl rfl))
    intro r hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact ⟨hgl, hlt⟩
    · rw [Lemma.Ir.QuerySimStepList.forces_reads hF] at hr'
      exact elem_reads R hgl hlt B (fun h => hn ⟨R.cut, h⟩) hl hv (List.mem_of_getLast? ht) r hr'
  | @found _ Φ l cond v ts k t rt _ hl hv ht hf hcd hF hch =>
    obtain ⟨hgl, hlt⟩ := good_operand R.hyp hg (Or.inl rfl)
    intro r hr'
    rcases List.mem_append.mp hr' with hr' | hr'
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · exact ⟨hgl, hlt⟩
      · obtain ⟨t', ht', n, rfl⟩ := elementPlaces_mem hr'
        exact body_good R.hyp hg rfl hch ((B _ hgl hlt).fact hl) hv (List.mem_of_mem_take ht')
          (Nat.succ_ne_zero n)
    · rw [Lemma.Ir.QuerySimStepList.forces_reads hF] at hr'
      exact elem_reads R hgl hlt B hch hl hv (List.mem_of_getElem? ht) r hr'
  | @keys _ Φ x l b v ts rs os _ hx hl hv hK ho hn =>
    have hx' : x = .unique l ∨ x = .index l := hx.imp (·.1) (·.1)
    obtain ⟨hgl, hlt⟩ := good_operand R.hyp hg (Or.inr (Or.inr hx'))
    have hc : ¬ w.Changes ⟨Φ, l⟩ := fun h => hn ⟨R.cut, h⟩
    intro r hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact ⟨hgl, hlt⟩
    · exact keysW_reads (p := fun r => GoodP w A r ∧ μ w A r < μ w A ⟨Φ, x⟩) hK
        (fun t ht => elem_reads R hgl hlt B hc hl hv ht)
        (fun t ht j hj ps hps => elem_keys R hgl hlt B hc hl hv ht hg hx' hj hps) r hr'

/-- The places that a good place may read are good and below it. -/
theorem read_below (R : Round w A Ch) {π ρ : Place} (hg : GoodP w A π) (B : Below w A Ch π)
    (h : MayRead' w π ρ) : GoodP w A ρ ∧ μ w A ρ < μ w A π := by
  cases h with
  | step hA hr hρ => exact astep_reads R hg B hA hr _ hρ
  | listOf hb _ => exact good_operand R.hyp hg (Or.inl (by simp [hb]))
  | body hb _ _ => exact good_body R.hyp hg hb
  | element _ _ hn => exact absurd R.cut hn
  | pick _ _ _ _ hn => exact absurd R.cut hn
  | keyElem _ _ _ _ hn => exact absurd R.cut hn
  | keyPlace _ _ _ _ _ _ _ hn => exact absurd R.cut hn
  | supplied _ _ _ hr => rw [R.req] at hr; cases hr

/-! ## The values of a place -/

/-- The values of the good places below `π`. -/
def Vals (w : World) (A : Annotations) (π r : Place) (x : Value) : Prop :=
  (GoodP w A r ∧ μ w A r < μ w A π) ∧ MayOut w r (.val x)

/-- `Vals`, where a value that is not rigid is of a place that may have no `present` source. -/
def Firm (w : World) (A : Annotations) (π r : Place) (x : Value) : Prop :=
  Vals w A π r x ∧ (¬ x.Rigid → ¬ MayBePresent w r)

/-- What a value is of a place that may have a `present` source. -/
theorem fact_top (R : Round w A Ch) {π : Place} {o : Outcome} (hg : GoodP w A π) (ho : MayOut w π o)
    (hp : MayBePresent w π) (h : ∀ v, o = .val v → LooseV w A v ∧ CleanV w.ctx.prog A v) :
    Fact w A π o where
  out := ho.sound R.sound
  rank _ ht := absurd (R.change hg hp) (ht R.cut)
  loose _ v hv := (h v hv).1
  row _ _ ht := absurd (R.change hg hp) (ht R.cut)
  clean _ _ v hv := (h v hv).2

/-- **What a value of a place is, from where it comes from.** -/
theorem fact_origin (R : Round w A Ch) {π : Place} (hg : GoodP w A π) (B : Below w A Ch π) {v : Value}
    (ho : MayOut w π (.val v)) (he : ¬ π.IsElement)
    (hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩)
    (h₁ : Origin w.ctx.prog A (Vals w A π) π v)
    (h₂ : ¬ MayBePresent w π → Origin w.ctx.prog A (Firm w A π) π v) : Fact w A π (.val v) := by
  have hf : ∀ r x, Vals w A π r x → Fact w A r (.val x) := fun r x h => (B r h.1.1 h.1.2).fact h.2
  have hf' : ∀ r x, Firm w A π r x → Fact w A r (.val x) := fun r x h => hf r x h.1
  have htr : ∀ r x, Firm w A π r x → ¬ x.Rigid → w.Tight r := fun r x h hx _ hch =>
    h.2 hx (R.top (B r h.1.1.1 h.1.1.2) hch)
  refine ⟨ho.sound R.sound, fun _ ht y hy => ?_, fun _ y hy => ?_, fun _ _ ht y hy => ?_, fun _ _ y hy => ?_⟩ <;>
    cases hy
  · refine (h₂ fun hp => ht R.cut (R.change hg hp)).closed (below_keeps R.hyp hg hf' hc) fun r x h => ?_
    by_cases hx : x.Rigid
    · exact goodV_rigid hx
    · exact ((hf' r x h).rank h.1.1.1 (htr r x h hx) _ rfl).mono h.1.1.2.le
  · exact h₁.closed (loose_keeps R.hyp hg hf hc) fun r x h => (hf r x h).loose h.1.1 _ rfl
  · refine (h₂ fun hp => ht R.cut (R.change hg hp)).row R.hyp (hg.2 R.cut) he (fun r x h => ?_)
      fun l b u _ h => TS.mayOut_ok R.hyp (hf' _ _ h).out
    by_cases hx : x.Rigid
    · refine ⟨fun dd _ i hi => ?_, fun dd _ ts hts => ?_⟩
      · subst hi; exact absurd rfl (Lemma.Ir.Value.Rigid.ne_inst hx i)
      · rw [hx.asList_none] at hts; cases hts
    · exact (hf' r x h).row R.cut h.1.1.1 (htr r x h hx) _ rfl
  · exact h₁.closed (clean_keeps R.hyp hg hf hc R.cut) fun r x h => (hf r x h).clean R.cut h.1.1 _ rfl

/-- The value of a forced element, of a place that may have a `present` source when the element may. -/
theorem forced_vals {π : Place} {M : Memo} {t : Thunk} {rt : List Place} {v : Value}
    (hF : Forces M t rt (.val v)) (hd : ∀ r ∈ t.reads, GoodP w A r ∧ μ w A r < μ w A π)
    (hr : ∀ r ∈ rt, ∀ x, M r = some x → MayOut w r x) : Forced (Vals w A π) t v := by
  cases hF with
  | ready => exact Or.inl rfl
  | pending hM =>
    exact Or.inr ⟨_, _, rfl, hd _ List.mem_cons_self, hr _ List.mem_cons_self _ hM⟩

theorem forced_firm {π : Place} {t : Thunk} {v : Value} (h : Forced (Vals w A π) t v)
    (ht : ∀ e Ψ, t = .pending e Ψ → MayBePresent w ⟨Ψ, e⟩ → MayBePresent w π) (hn : ¬ MayBePresent w π) :
    Forced (Firm w A π) t v :=
  h.imp_right fun ⟨e, Ψ, he, hs⟩ => ⟨e, Ψ, he, hs, fun _ hp => hn (ht e Ψ he hp)⟩

/-- A pick of the first, the last or a found element of a list that does not change may have a `present`
source when the element may. -/
theorem head_top {Φ : Frame} {l e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk}
    (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some (.pending e Ψ :: ts)) (hn : ¬ w.CutAt Φ l)
    (hp : MayBePresent w ⟨Ψ, e⟩) : MayBePresent w ⟨Φ, .first l⟩ :=
  let ⟨p, hp, hpp⟩ := hp
  ⟨p, .step (.head hl hv (.pending (single_eq _ _)) hn) (fun r _ x h => single_valid hp r x h), hpp⟩

theorem tail_top {Φ : Frame} {l e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk}
    (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) (ht : ts.getLast? = some (.pending e Ψ))
    (hn : ¬ w.CutAt Φ l) (hp : MayBePresent w ⟨Ψ, e⟩) : MayBePresent w ⟨Φ, .last l⟩ :=
  let ⟨p, hp, hpp⟩ := hp
  ⟨p, .step (.tail hl hv ht (.pending (single_eq _ _)) hn) (fun r _ x h => single_valid hp r x h), hpp⟩

theorem found_top {Φ : Frame} {l cond e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk} {k : Nat}
    (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) (ht : ts[k]? = some (.pending e Ψ))
    (hf : ∀ k' t', k' < k → ts[k']? = some t' →
      MayOut w ⟨Φ.extend (.find l cond) t' (k' + 1), cond⟩ (.val (.bool false)))
    (hc : MayOut w ⟨Φ.extend (.find l cond) (.pending e Ψ) (k + 1), cond⟩ (.val (.bool true)))
    (hch : ¬ w.Changes ⟨Φ, l⟩) (hp : MayBePresent w ⟨Ψ, e⟩) : MayBePresent w ⟨Φ, .find l cond⟩ :=
  let ⟨p, hp, hpp⟩ := hp
  ⟨p, .step (.found hl hv ht hf hc (.pending (single_eq _ _)) hch) (fun r _ x h => single_valid hp r x h),
    hpp⟩

theorem fact_astep (R : Round w A Ch) {π : Place} (hg : GoodP w A π) (B : Below w A Ch π) {M : Memo}
    {rs : List Place} {o : Outcome} (h : AStep w M π rs o)
    (hr : ∀ r ∈ rs, ∀ x, M r = some x → MayOut w r x) : Fact w A π o := by
  have ho := MayOut.step h hr
  have hd := astep_reads R hg B h hr
  by_cases hrig : ∀ v, o = .val v → v.Rigid
  · exact fact_rigid R.sound ho hrig
  obtain ⟨v, rfl⟩ : ∃ v, o = .val v := by
    by_contra hn
    exact hrig fun v hv => absurd ⟨v, hv⟩ hn
  replace hrig : ¬ v.Rigid := fun h => hrig fun v' hv => by cases hv; exact h
  have firm : ∀ {l : Place}, (GoodP w A l ∧ μ w A l < μ w A π) → ∀ {x}, MayOut w l (.val x) →
      ¬ w.Changes l → Firm w A π l x := fun h x hx hc => ⟨⟨h, hx⟩, fun _ hp => hc (R.change h.1 hp)⟩
  cases h with
  | step hs he hc hl =>
    refine fact_origin R hg B ho he hc ((step_origin R.hyp (fun _ _ _ _ => R.req _) hg.1 hs
      (TS.mayOut_ok R.hyp (ho.sound R.sound))
      fun r hr' x hx => TS.mayOut_ok R.hyp ((hr r hr' x hx).sound R.sound)).mono fun r x h =>
        ⟨hd r h.1, hr r h.1 _ h.2⟩) fun hn => ?_
    obtain ⟨M', rs', o', hA, hs', hk, hd'⟩ := lost_step R hg B hs he (fun r hr' _ _ x hx => Or.inl (hr r hr' x hx)) hc
    have hv' : ∀ r ∈ rs', ∀ x, M' r = some x → MayOut w r x := fun r hr x hx => ((hd' r hr).2 x hx).1
    rcases hk with rfl | hp
    · exact (step_origin R.hyp (fun _ _ _ _ => R.req _) hg.1 hs'
        (TS.mayOut_ok R.hyp (ho.sound R.sound))
        fun r hr' x hx => TS.mayOut_ok R.hyp ((hv' r hr' x hx).sound R.sound)).mono fun r x h =>
          ⟨⟨(hd' r h.1).1, hv' r h.1 _ h.2⟩, fun hx => ((hd' r h.1).2 _ h.2).2 ⟨x, rfl, hx⟩⟩
    · exact absurd ⟨o', .step hA hv', hp⟩ hn
  | @supplied _ Φ l fb D m _ hb hD hm hs ho' =>
    refine fact_top R hg ho (present_of fun _ hv => .opened hb hD hm hs hv) fun x hx => ?_
    cases hx
    cases ho' with
    | rows hT =>
      refine ⟨⟨⟨Φ, .given l fb⟩, .list fun t ht => ?_⟩, .mk (fun i hi => by cases hi) fun ts hts t ht => ?_⟩
      · rw [List.mem_singleton.mp ht, hg.1.possibleRow]
        exact .ready (.inst (R.row _))
      · cases hts
        rw [List.mem_singleton.mp ht, hg.1.possibleRow]
        exact .ready (.mk (fun i hi => by cases hi; exact .mk (by simp)) fun ts hts => by cases hts)
  | @member _ Φ e l ds ty j D m _ hj hD hm hM hl =>
    have hgm := hd _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hmo := hr _ (List.mem_cons_of_mem _ List.mem_cons_self) _ hM
    have hno := project_noRow (Φ := Φ) (l := l) (ds := ds) (ty := ty) R.hyp (hj.sound R.sound)
    have hge := good_project R.hyp hg
    exact fact_origin R hg B ho (Lemma.Ir.QueryDepthW.QueryTwo.not_element fun _ h => by cases h) (no_body rfl)
      (.read ⟨hgm, hmo⟩ fun T hT h => absurd h (hno T hT)) fun hn =>
        .read ⟨⟨hgm, hmo⟩, fun _ hp => hn (member_top (R.top (B _ hge.1 hge.2)) hj hD hm hp)⟩
          fun T hT h => absurd h (hno T hT)
  | @head _ Φ l u t ts rt _ hl hv hF hn =>
    have hgl := hd _ List.mem_cons_self
    have hc : ¬ w.Changes ⟨Φ, l⟩ := fun h => hn ⟨R.cut, h⟩
    have hF' := forced_vals (w := w) (A := A) (π := ⟨Φ, .first l⟩) hF
      (elem_reads R hgl.1 hgl.2 B hc hl hv List.mem_cons_self) fun r hr' => hr r (List.mem_cons_of_mem _ hr')
    have hp : ∀ dd, TyAt w.ctx.prog A ⟨Φ, .first l⟩ (.elem (.row dd)) → TyAt w.ctx.prog A ⟨Φ, l⟩ (.list (.row dd)) :=
      fun dd hT => tyAt_part ⟨dd, Or.inl rfl⟩ (by simp [Expr.parts]) rfl (by simp [Expr.IsGiven]) hT
        fun Γ h => by cases h with | first h => exact h
    have hq : ∀ dd, ¬ TyAt w.ctx.prog A ⟨Φ, .first l⟩ (.list (.row dd)) :=
      fun dd ⟨Γ, _, _, hT⟩ => by cases rowy_principal ⟨dd, Or.inr rfl⟩ hT
    exact fact_origin R hg B ho (Lemma.Ir.QueryDepthW.QueryTwo.not_element fun _ h => by cases h) (no_body rfl)
      (.elem ⟨hgl, hl⟩ hv List.mem_cons_self hF' hp hq) fun hn' =>
        .elem (firm hgl hl hc) hv List.mem_cons_self (forced_firm hF' (fun e Ψ he hp => by
          subst he; exact head_top hl hv hn hp) hn') hp hq
  | @tail _ Φ l u t ts rt _ hl hv ht hF hn =>
    have hgl := hd _ List.mem_cons_self
    have hc : ¬ w.Changes ⟨Φ, l⟩ := fun h => hn ⟨R.cut, h⟩
    have hF' := forced_vals (w := w) (A := A) (π := ⟨Φ, .last l⟩) hF
      (elem_reads R hgl.1 hgl.2 B hc hl hv (List.mem_of_getLast? ht)) fun r hr' => hr r (List.mem_cons_of_mem _ hr')
    have hp : ∀ dd, TyAt w.ctx.prog A ⟨Φ, .last l⟩ (.elem (.row dd)) → TyAt w.ctx.prog A ⟨Φ, l⟩ (.list (.row dd)) :=
      fun dd hT => tyAt_part ⟨dd, Or.inl rfl⟩ (by simp [Expr.parts]) rfl (by simp [Expr.IsGiven]) hT
        fun Γ h => by cases h with | last h => exact h
    have hq : ∀ dd, ¬ TyAt w.ctx.prog A ⟨Φ, .last l⟩ (.list (.row dd)) :=
      fun dd ⟨Γ, _, _, hT⟩ => by cases rowy_principal ⟨dd, Or.inr rfl⟩ hT
    exact fact_origin R hg B ho (Lemma.Ir.QueryDepthW.QueryTwo.not_element fun _ h => by cases h) (no_body rfl)
      (.elem ⟨hgl, hl⟩ hv (List.mem_of_getLast? ht) hF' hp hq) fun hn' =>
        .elem (firm hgl hl hc) hv (List.mem_of_getLast? ht) (forced_firm hF' (fun e Ψ he hp => by
          subst he; exact tail_top hl hv ht hn hp) hn') hp hq
  | @found _ Φ l cond u ts k t rt _ hl hv ht hf hcd hF hch =>
    have hgl := hd _ (List.mem_append_left _ List.mem_cons_self)
    have hF' := forced_vals (w := w) (A := A) (π := ⟨Φ, .find l cond⟩) hF
      (elem_reads R hgl.1 hgl.2 B hch hl hv (List.mem_of_getElem? ht)) fun r hr' => hr r (List.mem_append_right _ hr')
    have hp : ∀ dd, TyAt w.ctx.prog A ⟨Φ, .find l cond⟩ (.elem (.row dd)) → TyAt w.ctx.prog A ⟨Φ, l⟩ (.list (.row dd)) :=
      fun dd hT => tyAt_operand ⟨dd, Or.inl rfl⟩ rfl hT fun Γ h => by cases h with | find h _ => exact h
    have hq : ∀ dd, ¬ TyAt w.ctx.prog A ⟨Φ, .find l cond⟩ (.list (.row dd)) :=
      fun dd ⟨Γ, _, _, hT⟩ => by cases rowy_principal ⟨dd, Or.inr rfl⟩ hT
    exact fact_origin R hg B ho (Lemma.Ir.QueryDepthW.QueryTwo.not_element fun _ h => by cases h)
      (fun l' b' h => by simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ hch)
      (.elem ⟨hgl, hl⟩ hv (List.mem_of_getElem? ht) hF' hp hq) fun hn' =>
        .elem (firm hgl hl hch) hv (List.mem_of_getElem? ht) (forced_firm hF' (fun e Ψ he hp => by
          subst he; exact found_top hl hv ht hf hcd hch hp) hn') hp hq
  | @keys _ Φ x l b u ts rs os _ hx hl hv hK ho' hn =>
    have hgl := hd _ List.mem_cons_self
    have hc : ¬ w.Changes ⟨Φ, l⟩ := fun h => hn ⟨R.cut, h⟩
    obtain ⟨vs, hvs, h⟩ := (Lemma.Ir.FSeek.strict_cases ho').resolve_left (by rintro ⟨_, _, h⟩; cases h)
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exfalso
      unfold keyedOut at h
      obtain ⟨rows, -, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · exact absurd rfl (Lemma.Ir.RankFamE.violationOf_noValue h v)
      · split at h <;> cases h <;> exact hrig (Decide.rigid_bool _)
    · obtain ⟨rows, hrows, rfl⟩ := keyedOut_index h
      have hm := Lemma.Ir.RankFamE.parseRows_mem _ _ _ _ hrows
      have hno : NoRow w.ctx.prog A ⟨Φ, .index l⟩ :=
        noRow_of fun Γ T hT h => by obtain ⟨dd, rfl | rfl⟩ := hT <;> cases h
      have elt : ∀ y ∈ vs, Elt (Vals w A ⟨Φ, .index l⟩) y := fun y hy => by
        rcases keysW_outs hK _ (Lemma.Ir.BoundProof.mapM_value_mem hvs y hy) with ⟨r, hr', hM⟩ | ⟨z, hz, hm⟩
        · exact Or.inl ⟨r, hd r (List.mem_cons_of_mem _ hr'), hM⟩
        · cases hz
          exact Or.inr ⟨_, _, _, ⟨hgl, hl⟩, hv, hm⟩
      have elt' : ¬ MayBePresent w ⟨Φ, .index l⟩ → ∀ y ∈ vs, Elt (Firm w A ⟨Φ, .index l⟩) y := fun hn' y hy => by
        rcases keysW_outs hK _ (Lemma.Ir.BoundProof.mapM_value_mem hvs y hy) with ⟨r, hr', hM⟩ | ⟨z, hz, hm⟩
        · exact Or.inl ⟨r, ⟨hd r (List.mem_cons_of_mem _ hr'), hM⟩, fun _ ⟨p, hp, hpp⟩ =>
            hn' (keysW_top (Or.inr ⟨rfl, rfl⟩) hl hv hK hr' hp hpp hn)⟩
        · cases hz
          exact Or.inr ⟨_, _, _, firm hgl hl hc, hv, hm⟩
      exact fact_origin R hg B ho (Lemma.Ir.QueryDepthW.QueryTwo.not_element fun _ h => by cases h) (no_body rfl)
        (.keyed hno (fun r hr => elt _ (hm r hr).1) fun r hr x hx => elt _ ((hm r hr).2 x hx))
        fun hn' => .keyed hno (fun r hr => elt' hn' _ (hm r hr).1) fun r hr x hx => elt' hn' _ ((hm r hr).2 x hx)

theorem good_pending {e : Expr} {Ψ : Frame} (h : LooseT w A (.pending e Ψ))
    (hc : CleanT w.ctx.prog A (.pending e Ψ)) : GoodP w A ⟨Ψ, e⟩ := by
  obtain ⟨κ, h⟩ := h
  cases h with
  | pending hg _ => cases hc with | pending hc => exact ⟨hg, fun _ => hc⟩

/-- The values of a picked element. -/
theorem pick_vals (R : Round w A Ch) {t : Thunk} {v : Value} (ht : LooseT w A t ∧ CleanT w.ctx.prog A t)
    (h : PickOut w t (.val v)) : LooseV w A v ∧ CleanV w.ctx.prog A v := by
  cases h with
  | ready =>
    obtain ⟨⟨κ, h⟩, hc⟩ := ht
    cases h with
    | ready h => cases hc with | ready hc => exact ⟨⟨κ, h⟩, hc⟩
  | pending hn _ => exact absurd R.cut hn
  | late _ h => exact R.out (good_pending ht.1 ht.2) h

theorem elem_top' {Φ : Frame} {k : Nat} {l : Expr} {Ψ : Frame} {op : Expr}
    (hk : Φ.bound[k]? = some ((.pending l Ψ, 0), op)) : MayBePresent w ⟨Φ, .binder k⟩ :=
  present_of fun _ hv => .unknown (isElement_of_bound hk) hv

theorem fact_out (R : Round w A Ch) {π : Place} (hg : GoodP w A π) (B : Below w A Ch π) {o : Outcome}
    (h : MayOut w π o) : Fact w A π o := by
  cases h with
  | step hA hr => exact fact_astep R hg B hA hr
  | free h₁ hp hv => exact fact_rigid R.sound (.free h₁ hp hv) hv
  | split h₁ h₂ hne hv => exact fact_rigid R.sound (.split h₁ h₂ hne hv) hv
  | opened hb hD hm hs hv => exact fact_rigid R.sound (.opened hb hD hm hs hv) hv
  | unknown he hv => exact fact_rigid R.sound (.unknown he hv) hv
  | pickFree hx h₁ hp hv => exact fact_rigid R.sound (.pickFree hx h₁ hp hv) hv
  | changing hb hc hv => exact fact_rigid R.sound (.changing hb hc hv) hv
  | element hk ht ho =>
    refine fact_top R hg (.element hk ht ho) (elem_top' hk) fun v hv => ?_
    subst hv
    have hd := good_element R.hyp hg hk
    have he := (B _ hd.1 hd.2).elem ht
    exact pick_vals R ⟨he.1, he.2.1⟩ ho
  | pick hx h₁ hp ht ho =>
    refine fact_top R hg (.pick hx h₁ hp ht ho) (fam_pick_top hx ⟨_, h₁, hp⟩) fun v hv => ?_
    subst hv
    have hd := good_operand R.hyp hg (Or.inr (Or.inl hx))
    have he := (B _ hd.1 hd.2).elem ht
    exact pick_vals R ⟨he.1, he.2.1⟩ ho
  | product h₁ hp ho =>
    refine fact_top R hg (.product h₁ hp ho) (fam_bodyOp_top rfl ⟨_, h₁, hp⟩) fun v hv => ?_
    subst hv
    have hd := good_body R.hyp hg rfl
    have hf := (B _ hd.1 hd.2).fact ho
    exact ⟨hf.loose hd.1 _ rfl, hf.clean R.cut hd.1 _ rfl⟩
  | lateMember hl hj hp hD hm h =>
    have hd := good_project R.hyp hg
    refine fact_top R hg (.lateMember hl hj hp hD hm h) (proj_none (R.top (B _ hd.1 hd.2) hl.2)) fun v hv => ?_
    subst hv
    exact R.out (member_goodP R hg B hj hD hm) h

/-! ## The elements of the lists of a place -/

theorem elem_out (R : Round w A Ch) {π : Place} (hg : GoodP w A π) (B : Below w A Ch π) {t : Thunk}
    (h : ElemFrom w π t) :
    LooseT w A t ∧ CleanT w.ctx.prog A t ∧ (w.Tight π → GoodT w A π t) := by
  have below : ∀ {ρ}, GoodP w A ρ ∧ μ w A ρ < μ w A π → ElemFrom w ρ t →
      (MayBePresent w ρ → MayBePresent w π) →
      LooseT w A t ∧ CleanT w.ctx.prog A t ∧ (w.Tight π → GoodT w A π t) := fun hd ht hp =>
    have he := (B _ hd.1 hd.2).elem ht
    ⟨he.1, he.2.1, fun hT => (he.2.2 fun _ hch =>
      hT R.cut (R.change hg (hp (R.top (B _ hd.1 hd.2) hch)))).mono hd.2.le⟩
  have top : MayBePresent w π → LooseT w A t ∧ CleanT w.ctx.prog A t →
      LooseT w A t ∧ CleanT w.ctx.prog A t ∧ (w.Tight π → GoodT w A π t) := fun hp h =>
    ⟨h.1, h.2, fun hT => absurd (R.change hg hp) (hT R.cut)⟩
  cases h with
  | list h hv ht hn =>
    have hf := fact_out R hg B h
    have hT : w.Tight π := hn
    have := RKR.goodT_asList (hf.rank hg hT _ rfl) hv ht
    exact ⟨⟨_, this⟩, (hf.clean R.cut hg _ rfl).elem hv ht, fun _ => this⟩
  | map =>
    have hd := good_body R.hyp hg rfl
    have : GoodT w A _ _ := .pending hd.1.1 hd.2.le
    exact ⟨⟨_, this⟩, .pending (hd.1.2 R.cut), fun _ => this⟩
  | pass hr hf ht => exact below (read_below R hg B hr) ht (fam_flow_top hr hf)
  | member hj hD hm hr ht =>
    have hge := good_project R.hyp hg
    exact below (read_below R hg B hr) ht (member_top (R.top (B _ hge.1 hge.2)) hj hD hm)
  | picked _ _ _ _ _ hn => exact absurd R.cut hn
  | @head Φ l e Ψ v ts o _ hl hv ho ht hn =>
    have hgl := good_operand R.hyp hg (Or.inr (Or.inl rfl))
    exact below (elem_reads R hgl.1 hgl.2 B (fun h => hn ⟨R.cut, h⟩) hl hv List.mem_cons_self ⟨Ψ, e⟩
      List.mem_cons_self) ht (head_top hl hv hn)
  | @tail Φ l e Ψ v ts o _ hl hv hlt ho ht hn =>
    have hgl := good_operand R.hyp hg (Or.inr (Or.inl rfl))
    exact below (elem_reads R hgl.1 hgl.2 B (fun h => hn ⟨R.cut, h⟩) hl hv (List.mem_of_getLast? hlt) ⟨Ψ, e⟩
      List.mem_cons_self) ht (tail_top hl hv hlt hn)
  | @found Φ l cond e Ψ v ts k o _ hl hv hk hf hc hch ho ht =>
    have hgl := good_operand R.hyp hg (Or.inl rfl)
    exact below (elem_reads R hgl.1 hgl.2 B hch hl hv (List.mem_of_getElem? hk) ⟨Ψ, e⟩
      List.mem_cons_self) ht (found_top hl hv hk hf hc hch)
  | fallback hb hr ho ht => exact below (good_fallback R hg) ht (fam_fallback_top hb hr)
  | @lateRows Φ l fb _ _ _ _ hb hD hm hs _ =>
    refine top (present_of fun _ hv => .opened hb hD hm hs hv) ?_
    rw [hg.1.possibleRow]
    exact ⟨⟨⟨Φ, .given l fb⟩, .ready (.inst (R.row _))⟩, .ready (.mk (fun i hi => by cases hi; exact .mk (by simp))
        fun ts hts => by cases hts)⟩
  | lateMember hl hj hp hD hm ht =>
    have hd := good_project R.hyp hg
    exact top (proj_none (R.top (B _ hd.1 hd.2) hl.2)) (R.elem (member_goodP R hg B hj hD hm) ht)
  | lateElement _ hk he ht =>
    have hd := good_element R.hyp hg hk
    have h := (B _ hd.1 hd.2).elem he
    exact top (elem_top' hk) (R.elem (good_pending h.1 h.2.1) ht)
  | latePicked _ hx h₁ hp hl ht =>
    have hd := good_operand R.hyp hg (Or.inr (Or.inl hx))
    have h := (B _ hd.1 hd.2).elem hl
    exact top (fam_pick_top hx ⟨_, h₁, hp⟩) (R.elem (good_pending h.1 h.2.1) ht)

/-! ## The induction -/

/-- **Every good place of the world of a round satisfies `At`.** -/
theorem Round.at (R : Round w A Ch) : ∀ π, GoodP w A π → At w A Ch π := by
  intro π
  induction π using (InvImage.wf (μ w A) wellFounded_lt).induction with
  | _ π IH =>
    intro hg
    have B : Below w A Ch π := fun ρ hρ hlt => IH ρ hlt hρ
    exact ⟨fun h => cov_out R h hg B, fact_out R hg B, elem_out R hg B, read_below R hg B,
      astep_reads R hg B⟩

theorem Round.ranked (R : Round w A Ch) : RankedWorld w A where
  read hg h := (R.at _ hg).read h
  step hg h hr := (R.at _ hg).step h hr
  operand := good_operand R.hyp
  project := good_project R.hyp
  body := good_body R.hyp
  element := good_element R.hyp
  elem hg h := by
    have he := (R.at _ hg).elem h
    refine ⟨good_pending he.1 he.2.1, fun hT => ?_⟩
    cases he.2.2 hT with
    | pending _ h => exact h
  out hg h := ((R.at _ hg).fact h).rank hg
  loose hg h := ((R.at _ hg).fact h).loose hg _ rfl
  row hc hg h hT := ((R.at _ hg).fact h).row hc hg hT _ rfl
  clean hc hg h := ((R.at _ hg).fact h).clean hc hg _ rfl

/-- **The world of a round is a family world.** -/
theorem Round.fam (R : Round w A Ch) : FamWorld w A :=
  have top : ∀ π, w.Changes π → MayBePresent w π := fun π h =>
    have h' := (R.changes π).mp h
    R.top (R.at π h'.2) h
  { sound := R.sound
    ranked := R.ranked
    hyp := R.hyp
    fix := fun π hg => ⟨top π, R.change hg⟩
    changes := top
    two := two_goodW (fun _ => top) R.ranked (instPin_accepting R.sound R.req)
    noReq := fun _ => R.req
    rhyp := fun h => absurd R.cut h }

/-! ## The rounds -/

/-- **The world of a round of `c`**: that of the requests that a plan may accept, whose late reads give
the outcomes `out` and the elements `elem`. Its good places are those at paths of up to `n` rows more
than one. Only a good place with a clean frame changes: a late read gives no other place. -/
noncomputable def round (c : Ctx) (n : Nat) (O : Place → Outcome → Prop) (E : Place → Thunk → Prop) :
    World :=
  { c.acceptingCh (fun π => chOfA c c.ann π ∧
      Ir.GoodP ((c.acceptingCh fun _ => False).deeper n) c.ann π ∧ CleanF c.prog c.ann π.frame) with
    more := n, cut := True, out := O, elem := E }

/-- The tables of the rounds: what they hold of a good place is good and clean, and the world without
them gives it. -/
structure Table (c : Ctx) (n : Nat) (O : Place → Outcome → Prop) (E : Place → Thunk → Prop) : Prop where
  sound : (round c n O E).Sound
  out : ∀ {ρ : Place} {v : Value}, GoodP (round c n O E) c.ann ρ → O ρ (.val v) →
    LooseV (round c n O E) c.ann v ∧ CleanV c.prog c.ann v
  elem : ∀ {ρ : Place} {t : Thunk}, GoodP (round c n O E) c.ann ρ → E ρ t →
    LooseT (round c n O E) c.ann t ∧ CleanT c.prog c.ann t

theorem Table.round {c : Ctx} {n : Nat} (hS : Setup c c.ann) {O : Place → Outcome → Prop}
    {E : Place → Thunk → Prop} (T : Table c n O E) :
    Round (round c n O E) c.ann (chOfA c c.ann) where
  cut := trivial
  hyp := ⟨TS.setup_none hS⟩
  rows := trivial
  req _ := rfl
  sound := T.sound
  changes _ := and_congr_right fun _ =>
    ⟨fun h => ⟨Fix.good_with (w := (Ctx.acceptingCh c fun _ => False).deeper n) h.1, fun _ => h.2⟩,
      fun h => ⟨Fix.good_of_with (w := (Ctx.acceptingCh c fun _ => False).deeper n)
        (Ch := (Late.round c n O E).Changes) h.1, h.2 trivial⟩⟩
  fix {π} hg := (Fix.fix_existsA (c := c) (A := c.ann) π).trans
    ⟨fun h => h.2, fun h => ⟨⟨n, Fix.good_of_with (w := (Ctx.acceptingCh c fun _ => False).deeper n)
      (Ch := (Late.round c n O E).Changes) hg.1⟩, h⟩⟩
  out := T.out
  elem := T.elem

/-! ## The next table -/

/-- A place that may read a place has an outcome, in a world whose request supplies nothing. -/
theorem read_some (hreq : ∀ k, w.ctx.req k = none) {π ρ : Place} (h : MayRead' w π ρ) :
    ∃ o, MayOut w π o := by
  have top : ∀ {π}, MayBePresent w π → ∃ o, MayOut w π o := fun ⟨o, h, _⟩ => ⟨o, h⟩
  cases h with
  | step hA hr _ => exact ⟨_, .step hA hr⟩
  | listOf hb hc => exact top (present_of fun _ hv => .changing hb hc hv)
  | body hb h₁ hp => exact top (fam_bodyOp_top hb ⟨_, h₁, hp⟩)
  | element hk => exact top (elem_top' hk)
  | pick hx h₁ hp => exact top (fam_pick_top hx ⟨_, h₁, hp⟩)
  | keyElem hx h₁ hp => exact top (fam_keys_top hx ⟨_, h₁, hp⟩)
  | keyPlace hx h₁ hp => exact top (fam_keys_top hx ⟨_, h₁, hp⟩)
  | supplied _ _ _ hr => rw [hreq] at hr; cases hr

/-- A place with an element has an outcome. -/
theorem elem_some (hreq : ∀ k, w.ctx.req k = none) (T : ∀ π, w.Changes π → MayBePresent w π) {π : Place}
    {t : Thunk} (h : ElemFrom w π t) : ∃ o, MayOut w π o := by
  have top : ∀ {π}, MayBePresent w π → ∃ o, MayOut w π o := fun ⟨o, h, _⟩ => ⟨o, h⟩
  cases h with
  | list h => exact ⟨_, h⟩
  | map h₁ hp => exact top (fam_bodyOp_top rfl ⟨_, h₁, hp⟩)
  | pass hr => exact read_some hreq hr
  | member _ _ _ hr => exact read_some hreq hr
  | picked hx h₁ hp => exact top (fam_pick_top hx ⟨_, h₁, hp⟩)
  | head hl hv ho _ hn =>
    exact ⟨_, .step (.head hl hv (.pending (single_eq _ _)) hn) fun r _ x h => single_valid ho r x h⟩
  | tail hl hv ht ho _ hn =>
    exact ⟨_, .step (.tail hl hv ht (.pending (single_eq _ _)) hn) fun r _ x h => single_valid ho r x h⟩
  | found hl hv hk hf hc hch ho _ =>
    exact ⟨_, .step (.found hl hv hk hf hc (.pending (single_eq _ _)) hch) fun r _ x h =>
      single_valid ho r x h⟩
  | fallback hb hr ho _ =>
    exact ⟨_, .step (.step (.givenFallback hb hr (single_eq _ _)) (Lemma.Ir.QueryDepthW.QueryTwo.not_element fun _ h => by cases h)
      (no_body rfl)) fun r _ x h => single_valid ho r x h⟩
  | lateRows _ hb hD hm hs _ => exact top (present_of fun _ hv => .opened hb hD hm hs hv)
  | lateMember hl => exact top (proj_none (T _ hl.2))
  | lateElement _ hk => exact top (elem_top' hk)
  | latePicked _ hx h₁ hp => exact top (fam_pick_top hx ⟨_, h₁, hp⟩)

/-- The outcomes of the next table: those of the world of a round at the places `made`, and those that
the table holds elsewhere. -/
def World.nextOut (w : World) (made : Place → Prop) (ρ : Place) (o : Outcome) : Prop :=
  (made ρ ∧ MayOut w ρ o) ∨ (¬ made ρ ∧ w.out ρ o)

/-- The elements of the next table. -/
def World.nextElem (w : World) (made : Place → Prop) (ρ : Place) (t : Thunk) : Prop :=
  (made ρ ∧ ElemFrom w ρ t) ∨ (¬ made ρ ∧ w.elem ρ t)

theorem table_empty (c : Ctx) (n : Nat) : Table c n (fun _ _ => False) (fun _ _ => False) :=
  ⟨⟨fun h => h.elim, fun h => h.elim, fun h => h.elim⟩, fun _ h => h.elim, fun _ h => h.elim⟩

/-- **The next table is a table of the rounds.** -/
theorem Table.next {c : Ctx} {n : Nat} (hS : Setup c c.ann) {O : Place → Outcome → Prop} {E : Place → Thunk → Prop}
    (T : Table c n O E) (made : Place → Prop) :
    Table c n ((Late.round c n O E).nextOut made) ((Late.round c n O E).nextElem made) := by
  have R := T.round hS
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro π o (⟨-, h⟩ | ⟨-, h⟩)
    · exact h.sound T.sound
    · exact T.sound.out h
  · rintro π t (⟨-, h⟩ | ⟨-, h⟩)
    · exact h.sound T.sound
    · exact T.sound.elem h
  · rintro π t (⟨-, h⟩ | ⟨-, h⟩)
    · exact (elem_some R.req R.fam.changes h).imp fun _ h => h.sound T.sound
    · exact T.sound.some h
  · rintro ρ v hg (⟨-, h⟩ | ⟨-, h⟩)
    · exact ⟨R.ranked.loose hg h, R.ranked.clean trivial hg h⟩
    · exact T.out hg h
  · rintro ρ t hg (⟨-, h⟩ | ⟨-, h⟩)
    · have := (R.at ρ hg).elem h
      exact ⟨this.1, this.2.1⟩
    · exact T.elem hg h

end Late

end Lemma.Ir
