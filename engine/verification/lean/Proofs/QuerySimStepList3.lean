module
public import Proofs.QuerySimStepList2

/-! Shared steps of P4 of the simulation (RFC-violations §7): a list operator whose list has no
value; a list that may have a `present` source in the target, whose operator then may have one, and
reads its body at the unknown element and its picks at elements of the list; a forced element of a
related list; and the reads and outcomes of the elements of related lists. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QuerySimStepList

open QuerySimStepBasic

/-- Source reads, covered at every related target place. -/
def HCov (w : World) (M : Memo) (rs : List Place) : Prop :=
  ∀ r ∈ rs, ∀ o, M r = some o → ∀ r', PRel w r r' → Covered w r' o

theorem HCov.sub {w : World} {M : Memo} {rs rs' : List Place} (h : HCov w M rs)
    (hs : ∀ r ∈ rs', r ∈ rs) : HCov w M rs' :=
  fun r hr => h r (hs r hr)

theorem notElem {Ψ : Frame} {e : Expr} (he : ∀ k, e ≠ .binder k) :
    ¬ (⟨Ψ, e⟩ : Place).IsElement := by
  rintro ⟨k, hk, -⟩
  exact he k hk

/-! ## A list with no value -/

/-- A list operator whose list has no value: the target has a related outcome with no value. -/
theorem none_case {w : World} {Φ Ψ : Frame} {l x : Expr} {o : Outcome}
    (hΦ : FRel w Φ Ψ) (hc : Covered w ⟨Ψ, l⟩ o) (hn : o.NoValue)
    (hA : ∀ o', o'.NoValue → AStep w (memo1 ⟨Ψ, l⟩ o') ⟨Ψ, x⟩ [⟨Ψ, l⟩] o') :
    StepCov w ⟨Ψ, x⟩ [⟨Φ, l⟩] o := by
  obtain ⟨o', ho', hor⟩ := hc.exact (fun v hv => absurd hv (hn v))
  have hA' := hA o' ((ORel.noValue hor).mp hn)
  have hr := memo1_hr ho' [⟨Ψ, l⟩]
  refine ⟨Or.inl ⟨o', MayOut.step hA' hr, hor⟩, fun r hr' => ?_⟩
  simp only [List.mem_singleton] at hr'
  subst hr'
  exact ⟨⟨Ψ, l⟩, ⟨rfl, hΦ⟩, MayRead'.step hA' hr (by simp)⟩

/-- A list operator whose list has no value: the target has a related outcome with no value, by its
rule when its list does not change, and as any violation (`MayOut.changing`) when it does. -/
theorem none_caseC {w : World} {Φ Ψ : Frame} {l x b : Expr} {o : Outcome}
    (hΦ : FRel w Φ Ψ) (hc : Covered w ⟨Ψ, l⟩ o) (hn : o.NoValue) (hb : x.bodyOp? = some (l, b))
    (hA : ¬ w.Changes ⟨Ψ, l⟩ → ∀ o', o'.NoValue → AStep w (memo1 ⟨Ψ, l⟩ o') ⟨Ψ, x⟩ [⟨Ψ, l⟩] o') :
    StepCov w ⟨Ψ, x⟩ [⟨Φ, l⟩] o := by
  by_cases hch : w.Changes ⟨Ψ, l⟩
  · obtain ⟨o', -, hor⟩ := hc.exact (fun v hv => absurd hv (hn v))
    have hn' := (ORel.noValue hor).mp hn
    refine ⟨Or.inl ⟨o', MayOut.changing hb hch (fun v hv => absurd hv (hn' v)), hor⟩,
      fun r hr' => ?_⟩
    simp only [List.mem_singleton] at hr'
    subst hr'
    exact ⟨⟨Ψ, l⟩, ⟨rfl, hΦ⟩, MayRead'.listOf hb hch⟩
  · exact none_case hΦ hc hn (hA hch)

/-! ## A list that may have a `present` source -/

/-- A list operator whose list may have a `present` source may have one, and reads its list. -/
theorem pres_setup {w : World} {Ψ : Frame} {l x : Expr} (hp : MayBePresent w ⟨Ψ, l⟩)
    (hA : ∀ o', o'.NoValue → AStep w (memo1 ⟨Ψ, l⟩ o') ⟨Ψ, x⟩ [⟨Ψ, l⟩] o') :
    MayBePresent w ⟨Ψ, x⟩ ∧ MayRead' w ⟨Ψ, x⟩ ⟨Ψ, l⟩ := by
  obtain ⟨S, hS, hm, hpr⟩ := MayBePresent.violation hp
  have hA' := hA _ (hasPresent_noValue hpr)
  have hr := memo1_hr hm [⟨Ψ, l⟩]
  exact ⟨⟨_, MayOut.step hA' hr, hpr⟩, MayRead'.step hA' hr (by simp)⟩

/-- An outcome with no value nests within any limit. -/
theorem p5_noValue_depth {o : Outcome} {n : Nat} (h : o.NoValue) : o.DepthLE n := by
  cases o with
  | val v => exact absurd rfl (h v)
  | violation => trivial

theorem p5_present_depth {o : Outcome} {n : Nat} (h : o.HasPresent) : o.DepthLE n :=
  p5_noValue_depth (hasPresent_noValue h)

/-- The violation `present` of a frame has a `present` source. -/
theorem p5_raise_present (c : Ctx) (Ψ : Frame) : (c.raise Ψ .present).HasPresent :=
  ⟨⟨c.subject Ψ, .present⟩, by simp [Ctx.raise, Outcome.sources], rfl⟩

/-- A list that changes may have a `present` source: a case of a related list whose list changes is
one of a list that may have a `present` source. -/
theorem p5_split {w : World} (hfix : ∀ ρ, w.Changes ρ → MayBePresent w ρ) {L : Place} {P : Prop}
    (h : P ∨ MayBePresent w L) : (¬ w.Changes L ∧ P) ∨ MayBePresent w L := by
  by_cases hch : w.Changes L
  · exact Or.inr (hfix _ hch)
  · rcases h with h | h
    · exact Or.inl ⟨hch, h⟩
    · exact Or.inr h

/-- A list operator whose list may have a `present` source may have one, and reads its list: by its
rule when its list does not change, and by `MayOut.changing` and `MayRead'.listOf` when it does. -/
theorem pres_setupC {w : World} {Ψ : Frame} {l x b : Expr} (hp : MayBePresent w ⟨Ψ, l⟩)
    (hb : x.bodyOp? = some (l, b))
    (hA : ¬ w.Changes ⟨Ψ, l⟩ → ∀ o', o'.NoValue → AStep w (memo1 ⟨Ψ, l⟩ o') ⟨Ψ, x⟩ [⟨Ψ, l⟩] o') :
    MayBePresent w ⟨Ψ, x⟩ ∧ MayRead' w ⟨Ψ, x⟩ ⟨Ψ, l⟩ := by
  by_cases hch : w.Changes ⟨Ψ, l⟩
  · exact ⟨⟨w.ctx.raise Ψ .present, MayOut.changing hb hch (fun v h => by simp [Ctx.raise] at h),
      p5_raise_present _ _⟩, MayRead'.listOf hb hch⟩
  · exact pres_setup hp (hA hch)

/-- The rule of a list operator in the target, when its list does not change. -/
theorem p5_step {w : World} {M : Memo} {Ψ : Frame} {x l b : Expr} {rs : List Place} {o : Outcome}
    (h : Step w.ctx M ⟨Ψ, x⟩ rs o) (hne : ∀ k, x ≠ .binder k) (hb : x.bodyOp? = some (l, b))
    (hch : ¬ w.Changes ⟨Ψ, l⟩) (hd : o.DepthLE w.depthLimit) : AStep w M ⟨Ψ, x⟩ rs o :=
  AStep.step h (notElem hne) (fun l' b' hb' => by
    rw [hb] at hb'
    cases hb'
    exact hch) hd

/-- The rule of an operator with no body in the target. -/
theorem p5_stepN {w : World} {M : Memo} {Ψ : Frame} {x : Expr} {rs : List Place} {o : Outcome}
    (h : Step w.ctx M ⟨Ψ, x⟩ rs o) (hne : ∀ k, x ≠ .binder k) (hb : x.bodyOp? = none)
    (hd : o.DepthLE w.depthLimit) : AStep w M ⟨Ψ, x⟩ rs o :=
  AStep.step h (notElem hne) (p3_noChange (π := ⟨Ψ, x⟩) hb) hd

/-- The body of a list operator at an element of a list that may have a `present` source relates
to its body at the unknown element, which it reads. -/
theorem body_reads {w : World} {Φ Ψ : Frame} {x l b : Expr} (hΦ : FRel w Φ Ψ)
    (hop : x.bodyOp? = some (l, b)) (hp : MayBePresent w ⟨Ψ, l⟩) {ts : List Thunk}
    (hel : ∀ t ∈ ts, ElemCov w ⟨Ψ, l⟩ t) :
    ∀ r ∈ elementPlaces x Φ ts b, ∃ r', PRel w r r' ∧ MayRead' w ⟨Ψ, x⟩ r' := by
  intro r hr
  obtain ⟨j, t, ht, rfl⟩ := mem_elementPlaces hr
  obtain ⟨o₁, h₁, hp₁⟩ := hp
  exact ⟨⟨Ψ.extend x (.pending l Ψ) 0, b⟩, ⟨rfl, FRel.elem hΦ (Nat.succ_ne_zero j) hop
    ⟨o₁, h₁, hp₁⟩ (hel t (List.mem_of_getElem? ht))⟩, MayRead'.body hop h₁ hp₁⟩

/-- A pick from a list that may have a `present` source: the forced element is covered, and its
reads relate to reads of the pick. -/
theorem pick_forced {w : World} {Ψ : Frame} {x l : Expr} {M : Memo} {t : Thunk}
    {rt : List Place} {o : Outcome} (hx : x.picksFrom? = some l) (hp : MayBePresent w ⟨Ψ, l⟩)
    (hel : ElemCov w ⟨Ψ, l⟩ t) (hF : Forces M t rt o) (hcov : HCov w M rt) :
    Covered w ⟨Ψ, x⟩ o ∧ ∀ r ∈ rt, ∃ r', PRel w r r' ∧ MayRead' w ⟨Ψ, x⟩ r' := by
  obtain ⟨o₁, h₁, hp₁⟩ := hp
  have hpx : MayBePresent w ⟨Ψ, x⟩ :=
    ⟨o₁, MayOut.pickFree hx h₁ hp₁ (fun v hv => absurd hv (hasPresent_noValue hp₁ v)), hp₁⟩
  cases hel with
  | @pending _ e Φt Ψt hEF hΦt =>
    cases hF with
    | pending hM =>
      have hc := hcov _ (by simp) _ hM ⟨Ψt, e⟩ ⟨rfl, hΦt⟩
      obtain ⟨hcv, hrd⟩ := cov_lift (π := ⟨Ψ, x⟩)
        (fun o' ho' => MayOut.pick hx h₁ hp₁ hEF (.pending ho'))
        (fun _ _ => MayRead'.pick hx h₁ hp₁ hEF) (fun _ _ ht => ElemFrom.picked hx h₁ hp₁ hEF ht) hc
      refine ⟨hcv, fun r hr => ?_⟩
      simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨⟨Ψt, e⟩, ⟨rfl, hΦt⟩, hrd⟩
  | scalar hv =>
    cases hF with
    | ready => exact ⟨Covered.free hpx (fun v' h' => by cases h'; exact hv), by simp⟩
  | ready hEF hFo hor =>
    cases hF with
    | ready => exact ⟨Or.inl ⟨_, MayOut.pick hx h₁ hp₁ hEF hFo, hor⟩, by simp⟩

/-! ## A forced element of a related list -/

/-- A forced element of a related list: the target forces the related element, read after `pre`. -/
theorem forced_rel {w : World} {π : Place} {pre : List Place} {M : Memo} {t t' : Thunk}
    {rt : List Place} {o : Outcome} (htr : TRel w t t') (hF : Forces M t rt o)
    (hcov : HCov w M rt) (htd : ∀ v, t' = .ready v → Value.DepthLE w.depthLimit v)
    (hft : ∀ e Ψt, t' = .pending e Ψt → ∀ o', MayOut w ⟨Ψt, e⟩ o' →
      ∀ t₀, ElemFrom w ⟨Ψt, e⟩ t₀ → ElemFrom w π t₀)
    (hA : ∀ M' rt' o', o'.DepthLE w.depthLimit → Forces M' t' rt' o' →
      AStep w M' π (pre ++ rt') o') :
    Covered w π o ∧ (∀ r ∈ rt, ∃ r', PRel w r r' ∧ MayRead' w π r') ∧
      ∀ r ∈ pre, MayRead' w π r := by
  cases hF with
  | @ready v =>
    obtain ⟨v', rfl, hvv⟩ : ∃ v', t' = .ready v' ∧ VRel w v v' := by
      cases htr with
      | same => exact ⟨v, rfl, .same⟩
      | ready h => exact ⟨_, rfl, h⟩
    have hA' := hA (fun _ => none) [] (.val v') (htd _ rfl) .ready
    have hr : ∀ r ∈ pre ++ [], ∀ x, (fun _ => none : Memo) r = some x → MayOut w r x := by
      intro r _ x hx; cases hx
    exact ⟨Or.inl ⟨_, MayOut.step hA' hr, .val hvv⟩, by simp,
      fun r hr' => MayRead'.step hA' hr (by simp [hr'])⟩
  | @pending e Φt _ hM =>
    obtain ⟨Ψt, rfl, hΦt⟩ : ∃ Ψt, t' = .pending e Ψt ∧ FRel w Φt Ψt := by
      cases htr with
      | same => exact ⟨_, rfl, .same⟩
      | pending h => exact ⟨_, rfl, h⟩
    have hc := hcov _ (by simp) _ hM ⟨Ψt, e⟩ ⟨rfl, hΦt⟩
    have hA'' : ∀ o', o'.DepthLE w.depthLimit → AStep w (memo1 ⟨Ψt, e⟩ o') π (pre ++ [⟨Ψt, e⟩]) o' :=
      fun o' hd => hA _ _ _ hd (.pending (memo1_self _ o'))
    obtain ⟨o', ho'⟩ := Covered.exists_mayOut hc
    obtain ⟨hcv, hrd⟩ := single_lift hA'' (by simp) (fun _ => hft _ _ rfl o' ho') hc
    refine ⟨hcv, fun r hr => ?_, fun r hr => MayRead'.step (hA'' o' (MayOut.depth ho'))
      (memo1_hr ho' _) (by simp [hr])⟩
    simp only [List.mem_singleton] at hr
    subst hr
    exact ⟨⟨Ψt, e⟩, ⟨rfl, hΦt⟩, hrd⟩

/-! ## Outcomes -/

theorem strict_cases {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (h : strict os f = some o) :
    (∃ vs, os.mapM Outcome.value? = some vs ∧ f vs = some o) ∨ ∃ S hS, o = .violation S hS := by
  unfold strict at h
  split at h
  · exact Or.inl (Option.bind_eq_some_iff.mp h)
  · exact Or.inr (combined_violation h)

theorem viol_free {S : List Source} {hS : S ≠ []} :
    ∀ v, Outcome.violation S hS = .val v → v.Rigid := by
  intro v hv
  cases hv

theorem exact_bool {w : World} {π : Place} {b : Bool} (h : Covered w π (.val (.bool b))) :
    MayOut w π (.val (.bool b)) := by
  obtain ⟨o', ho', hor⟩ := h.exact (fun v hv => by cases hv; exact Or.inl (.scalar (by simp [view])))
  cases hor with
  | val hv =>
    rw [VRel.eq_of_view hv (by simp [view])] at ho'
    exact ho'

/-- The table of `index` at a place that may have a `present` source, which reads the list. -/
theorem keyed_cov {w : World} {π L : Place} {c : Ctx} {M : Memo} {ts : List Thunk}
    {rs : List Place} {os : List Outcome} (hK : Keys c M ts rs os) {vs : List Value}
    (hvs : os.mapM Outcome.value? = some vs) {rows : List (Instance × List Value)}
    (hrows : c.prog.parseRows vs.length vs = some rows) (hp : MayBePresent w π)
    (hr : MayRead' w π L) (hf : Place.Flows π L) (hel : ∀ t ∈ ts, ElemCov w L t)
    (hcov : HCov w M rs) :
    Covered w π (.val (.keyed rows)) := by
  refine Covered.of_present_list hp rfl fun t ht => ?_
  obtain ⟨r, hrm, rfl⟩ := List.mem_map.mp ht
  obtain ⟨t₀, ht₀, rt, hF, hsub⟩ := keys_rows hK hvs _ hrows r hrm
  obtain ⟨t'', j', hEF, hFo, hIj⟩ := forced_inst (hel t₀ ht₀) hF (hcov.sub hsub)
  exact ElemCov.ready (ElemFrom.pass hr hf hEF) hFo (.val (.inst hIj))

/-- Outcomes of the elements of related lists, read in a target memo. -/
theorem elems_rel {w : World} {M : Memo} {Φ Ψ : Frame} {op l b : Expr}
    {ts ts' : List Thunk} {os : List Outcome} {src : List Place} {oL : Outcome}
    (hΦ : FRel w Φ Ψ) (hts : List.Forall₂ (TRel w) ts ts')
    (hg : Gets M (elementPlaces op Φ ts b) os) (hsrc : ∀ r ∈ elementPlaces op Φ ts b, r ∈ src)
    (hcov : HCov w M src) :
    ∃ os', Gets (emem w Φ op ts src M ⟨Ψ, l⟩ oL) (elementPlaces op Ψ ts' b) os' ∧
      List.Forall₂ (JRel w) os os' := by
  obtain ⟨os', hg', hf⟩ := gets_rel hg (ep_forall₂ (Φ := Φ) (Ψ := Ψ) (op := op) (e := b) hts)
    (fun p p' o hR hp ho => emem_rel hcov hΦ p p' o hR (hsrc p hp) ho)
  exact ⟨os', hg', hf.imp fun _ _ h => jrel_of_ex h⟩

/-- The target memo of related lists may have what the target reads. -/
theorem emem_ok {w : World} {M : Memo} {Φ Ψ : Frame} {op l b : Expr}
    {ts ts' : List Thunk} {src : List Place} {oL : Outcome}
    (hΦ : FRel w Φ Ψ) (hts : List.Forall₂ (TRel w) ts ts') (hcov : HCov w M src)
    (hmL : MayOut w ⟨Ψ, l⟩ oL) (rs' : List Place)
    (hrs : ∀ r ∈ rs', r = ⟨Ψ, l⟩ ∨ r ∈ elementPlaces op Ψ ts' b) :
    ∀ r ∈ rs', ∀ x, emem w Φ op ts src M ⟨Ψ, l⟩ oL r = some x → MayOut w r x :=
  emem_hr hmL hts.length_eq (fun j t t' ht ht' hs o ho =>
    hcov _ hs o ho _ ⟨rfl, .keep hΦ (forall₂_idx hts j t t' ht ht')⟩) rs' hrs

/-- The element places of related lists relate. -/
theorem eps_rel {w : World} {Φ Ψ : Frame} {op b : Expr} {ts ts' : List Thunk}
    (hΦ : FRel w Φ Ψ) (hts : List.Forall₂ (TRel w) ts ts') :
    ∀ r ∈ elementPlaces op Φ ts b, ∃ r' ∈ elementPlaces op Ψ ts' b, PRel w r r' := by
  intro r hr
  obtain ⟨r', hr', hR⟩ := forall₂_mem_left (ep_forall₂ (Φ := Φ) (Ψ := Ψ) (op := op) (e := b) hts) hr
  exact ⟨r', hr', hR.prel hΦ⟩

theorem forall₂_getLast {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {x : α} (hx : l.getLast? = some x) :
    ∃ y, l'.getLast? = some y ∧ R x y := by
  rw [List.getLast?_eq_getElem?] at hx ⊢
  rw [← h.length_eq]
  exact forall₂_get h hx

theorem gets_single {M : Memo} {op b : Expr} {Φ : Frame} {ts : List Thunk} {o : Outcome}
    (h : Gets M (elementPlaces op Φ ts b) [o]) :
    ∃ t, ts = [t] ∧ M ⟨Φ.extend op t 1, b⟩ = some o := by
  cases ts with
  | nil =>
    simp only [elementPlaces, List.mapIdx_nil] at h
    cases h
  | cons t ts =>
    cases ts with
    | nil =>
      simp only [elementPlaces, List.mapIdx_cons, List.mapIdx_nil, Nat.zero_add] at h
      cases h with
      | cons hm _ => exact ⟨t, rfl, hm⟩
    | cons t₂ ts =>
      simp only [elementPlaces, List.mapIdx_cons] at h
      cases h with
      | cons _ hr => cases hr

end QuerySimStepList

end Lemma.Ir
