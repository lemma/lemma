import Proofs.Passes

/-! The bound and the assembly of `plan` (`core/src/planning/mod.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open ir.program evaluation.request planning planning.rejections planning.layout Specification

/-! ## The bound (6.6) -/

/-- What a scope adds to the bound. -/
noncomputable def scopeBound (p : Program) (rows s : Nat) : Nat :=
  passedFrames p rows (frameCount p (countOf p rows)) s * (sizeOf p s + 1)

theorem scope_bound_spec (p : Program) (rows : Nat) (hc : Countable p) (layout : Layout)
    (hl : IsLayout p layout) (frames : Slice (Option Usize)) (scope : Usize)
    (hs : scope.val < p.scopes.val.length)
    (h : ScopeNumbers p frames.val (passedFrames p rows (frameCount p (countOf p rows)))) :
    planning.bound.scope_bound layout frames scope ⦃ r =>
      Saturates r (scopeBound p rows scope.val) ⦄ := by
  unfold planning.bound.scope_bound
  have hn := number_at h hs
  step with hn as ⟨o, ho⟩
  have hsizes : layout.sizes.val.length = p.scopes.val.length := by
    have := congrArg List.length hl.sizes
    simpa using this
  step as ⟨i, hi⟩
  have hsize : i.val = sizeOf p scope.val := by
    have := congrArg (·[scope.val]?) hl.sizes
    simpa [hsizes, hs, ← hi] using this
  have hsmall : i.val ≤ 1048576 := by
    rw [hsize]
    exact (List.length_filter_le _ _).trans hc.size.terms
  step as ⟨i', hi'⟩
  unfold scopeBound
  rw [← hsize, ← hi']
  exact times_spec o i' ho

theorem bound_countable (p : Program) (rows : Usize) (hc : Countable p)
    (hp : Premises p) (layout : Layout) (hl : IsLayout p layout) :
    planning.bound.bound p rows layout ⦃ r => Saturates r
      ((List.range p.scopes.val.length).map (scopeBound p rows.val)).sum ⦄ := by
  unfold planning.bound.bound
  step as ⟨instances, hin⟩
  have hcf := count_frames_spec p rows.val hc (alloc.vec.Vec.deref instances)
    (by rw [deref_val]; exact hin)
  step with hcf as ⟨frames0, hlen, hframes0⟩
  have hps := passes_spec (limit := rows) hc hp (frames := frames0) ⟨hlen, hframes0⟩
  step with hps as ⟨frames, hframes⟩
  unfold planning.bound.bound_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Option Usize × Usize) => p.scopes.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ p.scopes.val.length ∧ Saturates q.1
      ((List.range q.2.val).map (scopeBound p rows.val)).sum)
  · rintro ⟨all, scope⟩ ⟨hi, h⟩
    unfold planning.bound.bound_loop.body
    simp only at hi h ⊢
    have hlenf := hframes.length
    split_ifs with hlt
    · have hi' : scope.val < p.scopes.val.length := by scalar_tac
      have hsb := scope_bound_spec p rows.val hc layout hl (alloc.vec.Vec.deref frames) scope hi'
        (by rw [deref_val]; exact hframes)
      step with hsb as ⟨o, ho⟩
      step as ⟨all', hall'⟩
      step as ⟨scope', hscope'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hscope', List.range_succ, List.map_append, List.sum_append]
      simpa using hall'
    · simp only [spec_ok]
      have : scope.val = p.scopes.val.length := by scalar_tac
      rw [← this]
      exact h
  · simp [Saturates]

/-- The bound, or none when it is too large for a number: never for another reason. -/
theorem bound_spec (p : Program) (rows : Usize) (hsz : Sized p)
    (hpr : Premises p) (layout : Layout) (hl : IsLayout p layout) :
    planning.bound.bound p rows layout ⦃ r => ∃ n, IsBound p rows.val n ∧ Saturates r n ⦄ := by
  have hc := countable hsz hpr
  refine spec_mono (bound_countable p rows hc hpr layout hl) fun r hr => ?_
  exact ⟨_, ⟨_, _, isCount_countOf p rows.val, isFrames_frameCount hc.bodies _, rfl⟩, hr⟩

/-! ## The plan (6.5, 6.6) -/

@[step]
theorem rejected_spec (premise : Premise) :
    planning.rejected premise ⦃ r => ∃ rs, r = .Rejected rs ∧
      rs.val = [⟨.Program, premise⟩] ⦄ := by
  unfold planning.rejected planning.rejections.with_premise
  step as ⟨v, hv⟩
  simp [hv]

theorem accept_spec (p : Program) (limits : Limits) (layout : Layout) (bound : Usize) :
    planning.accept p limits layout bound ⦃ r =>
      ((bound.val ≤ limits.steps.val ∧ bound.val ≤ 1073741823) ∧
        r = .Accepted ⟨p, limits, layout, bound⟩) ∨
      (¬ (bound.val ≤ limits.steps.val ∧ bound.val ≤ 1073741823) ∧ ∃ rs, r = .Rejected rs ∧
        rs.val = [⟨.Program, .Steps⟩]) ⦄ := by
  unfold planning.accept planning.STEPS
  split_ifs with h h'
  · simp only [spec_ok]
    exact .inl ⟨⟨by scalar_tac, by scalar_tac⟩, trivial⟩
  · step as ⟨r, rs, hr, hrs⟩
    exact .inr ⟨by scalar_tac, rs, hr, hrs⟩
  · step as ⟨r, rs, hr, hrs⟩
    exact .inr ⟨by scalar_tac, rs, hr, hrs⟩

/-- The premises hold with some ranking when they hold with one. -/
theorem premises_of {p : Program} {rk : Ranking} (h : ∀ site, failing p rk site = none) :
    Premises p := by
  have hx : ∃ rk, ∀ site, failing p rk site = none := ⟨rk, h⟩
  unfold Premises rankingOf
  rw [dite_eq_left hx]
  exact hx.choose_spec

/-- What `plan` gives a program under limits (6.5, 6.6). -/
def Answered (p : Program) (rk : Ranking) (limits : Limits) (r : Planned) : Prop :=
  (Accepts p rk limits ∧ ∃ plan, r = .Accepted plan ∧ plan.program = p ∧ plan.limits = limits ∧
    IsLayout p plan.layout ∧ IsBound p limits.rows.val plan.bound.val) ∨
  (¬ Accepts p rk limits ∧ ∃ rs, r = .Rejected rs ∧ rs.val.Nodup ∧
    ∀ r, r ∈ rs.val ↔ Reported p rk limits r)

theorem answered_steps {p : Program} {rk : Ranking} {limits : Limits} (hsz : Sized p)
    (hpr : ∀ site, failing p rk site = none) (hn : ¬ Accepts p rk limits)
    {rs : alloc.vec.Vec Rejection} (hrs : rs.val = [⟨.Program, .Steps⟩]) :
    Answered p rk limits (.Rejected rs) := by
  refine .inr ⟨hn, rs, rfl, by simp [hrs], fun r => ?_⟩
  have hf : ¬ ∃ site, failing p rk site ≠ none := fun ⟨site, h⟩ => h (hpr site)
  simp [hrs, Reported, hsz, hf, hn]

theorem plan_checked_spec (p : Program) (rk : Ranking) (limits : Limits) (hsz : Sized p)
    (hf : ∀ site, failing p rk site = none) :
    planning.plan_checked p limits ⦃ r => Answered p rk limits r ⦄ := by
  have hpr := premises_of hf
  unfold planning.plan_checked
  have h1 := lay_out_spec p hsz hpr
  step with h1 as ⟨layout, hl⟩
  have h2 := bound_spec p limits.rows hsz hpr layout hl
  step with h2 as ⟨o, n, hb, ho⟩
  have hna : ¬ (n ≤ limits.steps.val ∧ n ≤ 1073741823) → ¬ Accepts p rk limits := by
    rintro hlt ⟨-, -, m, hm, hle⟩
    exact hlt (isBound_unique hpr hb hm ▸ hle)
  cases o with
  | none =>
    simp only [Saturates] at ho ⊢
    step as ⟨r, rs, hr, hrs⟩
    rw [hr]
    exact answered_steps hsz hf (hna (by scalar_tac)) hrs
  | some bound =>
    simp only [Saturates] at ho ⊢
    subst ho
    refine spec_mono (accept_spec p limits layout bound) fun r hr => ?_
    rcases hr with ⟨hle, rfl⟩ | ⟨hlt, rs, rfl, hrs⟩
    · exact .inl ⟨⟨hsz, hf, _, hb, hle⟩, _, rfl, rfl, rfl, hl, hb⟩
    · exact answered_steps hsz hf (hna hlt) hrs

/-- That `check` gives the first premise that fails at every site. -/
def Checks : Prop := ∀ p rk, Sized p → planning.check p rk ⦃ rs => rs.val.Nodup ∧
  ∀ r, r ∈ rs.val ↔ failing p rk r.site = some r.premise ⦄

theorem plan_sized_spec (hcheck : Checks) (p : Program) (rk : Ranking) (limits : Limits) (hsz : Sized p) :
    planning.plan_sized p rk limits ⦃ r => Answered p rk limits r ⦄ := by
  unfold planning.plan_sized
  have h1 := hcheck p rk hsz
  step with h1 as ⟨rs, hnd, hmem⟩
  step as ⟨b, hb⟩
  have hsome : ∀ site premise, failing p rk site = some premise → ⟨site, premise⟩ ∈ rs.val :=
    fun site premise h => (hmem ⟨site, premise⟩).mpr h
  split_ifs with he
  · have hnil : rs.val = [] := by simp_all
    apply plan_checked_spec p rk limits hsz
    intro site
    cases hf : failing p rk site with
    | none => rfl
    | some premise => have := hsome site premise hf; simp [hnil] at this
  · simp only [spec_ok]
    have hne : rs.val ≠ [] := by
      intro h
      apply he
      rw [hb]
      simp [h]
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hne
    have hfr := (hmem r).mp hr
    refine .inr ⟨fun ha => ?_, rs, rfl, hnd, fun r' => ?_⟩
    · rw [ha.premises] at hfr
      cases hfr
    · have hf : ∃ site, failing p rk site ≠ none := ⟨r.site, by simp [hfr]⟩
      simp only [Reported, hsz, hf, hmem]
      simp

theorem plan_spec (hcheck : Checks) (p : Program) (rk : Ranking) (limits : Limits) :
    planning.plan p rk limits ⦃ r => Answered p rk limits r ⦄ := by
  unfold planning.plan
  step as ⟨b, hb⟩
  split_ifs with h
  · exact plan_sized_spec hcheck p rk limits (hb.mp h)
  · have hn : ¬ Sized p := fun hs => h (hb.mpr hs)
    step as ⟨r, rs, hr, hrs⟩
    rw [hr]
    refine .inr ⟨fun ha => hn ha.size, rs, rfl, by simp [hrs], fun r => ?_⟩
    simp [hrs, Reported, hn]

/-- `PlanLaw` holds when `check` gives the first premise that fails at every site. -/
theorem plan_law_of_check (hcheck : ∀ p rk, Sized p → planning.check p rk ⦃ rs => rs.val.Nodup ∧
    ∀ r, r ∈ rs.val ↔ failing p rk r.site = some r.premise ⦄) : PlanLaw := by
  intro p rk limits
  obtain ⟨r, hr, ⟨ha, plan, rfl, h⟩ | ⟨ha, rs, rfl, h⟩⟩ :=
    spec_imp_exists (plan_spec hcheck p rk limits)
  · exact .inl ⟨ha, plan, hr, h⟩
  · exact .inr ⟨ha, rs, hr, h⟩

end Lemma.Proofs
