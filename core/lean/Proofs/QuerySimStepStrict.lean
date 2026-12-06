module
public import Proofs.QuerySimStepStrict3

/-! The strict rules of a place, followed from a source world into a target world (P3 of the
simulation, RFC-violations §7): `prim`, `range`, `lower`, `upper`, `member`, `violate`, `unit`,
`append`, `top` and `lookup`.

A rule over operands of its own frame reads the same expressions in the related target frame
(`strict_case`). A target place has only rigid values out of nothing, so a `range` of the source
that holds a list that only the source request supplies is a range of the target with a rigid value
in its place (`range_cov`, `VHole`), and `lower` and `upper` of it give what the source's end
needs (`end_cov`). `unit` also reads the sizes of the instances of its factors, which may be one place
of the target for two source instances; one target outcome is chosen for all the source outcomes of
such a place (`unit_case`, `USpec`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QuerySimStepStrict

open QuerySimStepBasic

theorem inst?_none {v : Value} (h : ∀ j, v ≠ .inst j) : (Outcome.val v).inst? = none := by
  cases v with
  | inst j => exact absurd rfl (h j)
  | _ => rfl

theorem inst?_none_of {o : Outcome} (h : ∀ j, o ≠ .val (.inst j)) : o.inst? = none := by
  cases o with
  | val v => exact inst?_none (fun j hj => h j (by rw [hj]))
  | violation _ _ => rfl

theorem inst?_some {v : Value} {j : Instance} (h : (Outcome.val v).inst? = some j) :
    v = .inst j := by
  cases v <;> simp_all [Outcome.inst?]

theorem instRel_of_orel {w : World} {a b : Outcome} (h : ORel w a b) : InstRel w a b := by
  cases h with
  | @val v v' hvv =>
    by_cases hv : ∃ j, v = .inst j
    · obtain ⟨j, rfl⟩ := hv
      obtain ⟨j', rfl, hI⟩ := VRel.inst_left hvv
      exact Or.inr ⟨j, j', rfl, rfl, hI⟩
    · refine Or.inl ⟨inst?_none (fun j hj => hv ⟨j, hj⟩), inst?_none fun j hj => ?_⟩
      subst hj
      obtain ⟨j₀, rfl⟩ := vrel_inst_right hvv
      exact hv ⟨j₀, rfl⟩
  | violation _ => exact Or.inl ⟨rfl, rfl⟩

theorem map_prel {w : World} {Φ Ψ : Frame} (hΦ : FRel w Φ Ψ) :
    ∀ es : List Expr, List.Forall₂ (PRel w) (es.map fun e => (⟨Φ, e⟩ : Place))
      (es.map fun e => ⟨Ψ, e⟩)
  | [] => .nil
  | _ :: es => .cons ⟨rfl, hΦ⟩ (map_prel hΦ es)

/-- `unit`, followed into a related target frame: one target outcome for all the source outcomes
that relate to a target place. -/
theorem unit_case {w₁ w₂ : World} {M : Memo} {Φ Ψ : Frame} {x : Expr} {es : List Expr}
    {names : List (Nat × Nat)} {os osS : List Outcome} {o : Outcome}
    {F F' : List Value → Option Outcome} (hlen : names.length = es.length)
    (hg : Gets M (es.map fun e => ⟨Φ, e⟩) os) (hs : Gets M (sizePlaces names os) osS)
    (ho : strict (os ++ osS) F = some o)
    (hF : ∀ vs, F vs = some o →
      ∃ qs, (vs.drop es.length).mapM numOf = some qs ∧ qs.length = names.length)
    (hFs : ∀ vs v, F vs = some (.val v) → v.Rigid)
    (hf : ∀ vs vs', List.Forall₂ (VRel w₂) vs vs' → F vs = some o →
      ∃ o', F' vs' = some o' ∧ ORel w₂ o o')
    (hA : ∀ {os' osS' : List Outcome} {o' : Outcome} {M' : Memo},
      Gets M' (es.map fun e => ⟨Ψ, e⟩) os' → Gets M' (sizePlaces names os') osS' →
      strict (os' ++ osS') F' = some o' → (ORel w₂ o o' ∨ o'.HasPresent) →
      AStep w₂ M' ⟨Ψ, x⟩ ((es.map fun e => ⟨Ψ, e⟩) ++ sizePlaces names os') o')
    (ih : ReadsCov w₁ w₂ M ((es.map fun e => ⟨Φ, e⟩) ++ sizePlaces names os))
    (hΦ : FRel w₂ Φ Ψ) :
    StepCov w₂ ⟨Ψ, x⟩ ((es.map fun e => ⟨Φ, e⟩) ++ sizePlaces names os) o := by
  let rs : List Place := (es.map fun e => ⟨Φ, e⟩) ++ sizePlaces names os
  let S : Place → Outcome → Prop := SrcAt w₂ M rs
  let g : Place → Outcome := fun ρ => uch w₂ (S ρ) ρ
  have hS : ∀ ρ o, S ρ o → Covered w₂ ρ o := by
    rintro ρ o ⟨r, hr, hP, hM⟩
    exact (ih r hr o hM).2 ρ hP
  have hsrc : ∀ ρ o, S ρ o → o ∈ os ++ osS := by
    rintro ρ o ⟨r, hr, -, hM⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_append_left _ (gets_out hg hr hM)
    · exact List.mem_append_right _ (gets_out hs hr hM)
  have hinst : ∀ ρ j o, S ρ (.val (.inst j)) → S ρ o → o = .val (.inst j) := by
    rintro ρ j o ⟨r₁, hr₁, hP₁, hM₁⟩ ⟨r₂, hr₂, hP₂, hM₂⟩
    have hmo := (ih r₁ hr₁ _ hM₁).1
    have hnB : ∀ r : Place, r.expr = r₁.expr → r ∉ sizePlaces names os := by
      intro r he hrB
      obtain ⟨j₀, m, u, rfl⟩ := sizePlaces_mem hrB
      obtain ⟨Φ₁, e₁⟩ := r₁
      simp only at he
      subst he
      exact sizeOf_not_inst hmo
    have hA₁ : r₁ ∈ es.map (fun e => (⟨Φ, e⟩ : Place)) := by
      rcases List.mem_append.mp hr₁ with h | h
      · exact h
      · exact absurd h (hnB r₁ rfl)
    have hA₂ : r₂ ∈ es.map (fun e => (⟨Φ, e⟩ : Place)) := by
      rcases List.mem_append.mp hr₂ with h | h
      · exact h
      · exact absurd h (hnB r₂ (hP₂.1.trans hP₁.1.symm))
    obtain ⟨e₁, -, rfl⟩ := List.mem_map.mp hA₁
    obtain ⟨e₂, -, rfl⟩ := List.mem_map.mp hA₂
    have he : e₂ = e₁ := hP₂.1.trans hP₁.1.symm
    subst he
    rw [hM₁] at hM₂
    exact (Option.some.inj hM₂).symm
  have hspec : ∀ ρ, (∃ o, S ρ o) → USpec w₂ (S ρ) ρ (g ρ) := fun ρ hne =>
    uch_spec (uspec_exists (hS ρ) hne (hinst ρ))
  have hpair : ∀ a b, (∃ ρ, S ρ a ∧ b = g ρ) → ∃ ρ, S ρ a ∧ USpec w₂ (S ρ) ρ b := by
    rintro a b ⟨ρ, hρ, rfl⟩
    exact ⟨ρ, hρ, hspec ρ ⟨a, hρ⟩⟩
  have hIR : ∀ a b, (∃ ρ, S ρ a ∧ USpec w₂ (S ρ) ρ b) → InstRel w₂ a b := by
    rintro a b ⟨ρ, hρ, -, hsp⟩
    rcases hsp a hρ with hor | ⟨⟨v, rfl, hvn⟩, hbn, -⟩
    · exact instRel_of_orel hor
    · exact Or.inl ⟨inst?_none hvn, inst?_none_of hbn⟩
  have hAA := map_prel hΦ es
  have hU1 := (gets_pairs (g := g) (rs := rs) hg hAA
    (fun p hp => List.mem_append_left _ hp)).imp hpair
  generalize hos' : (es.map fun e => (⟨Ψ, e⟩ : Place)).map g = os' at hU1
  have hBB : List.Forall₂ (PRel w₂) (sizePlaces names os) (sizePlaces names os') :=
    sizePlaces_rel (hU1.imp hIR)
  have hU2 := (gets_pairs (g := g) (rs := rs) hs hBB
    (fun p hp => List.mem_append_right _ hp)).imp hpair
  have hU := forall₂_append hU1 hU2
  have hgA : Gets (fun r => some (g r)) (es.map fun e => ⟨Ψ, e⟩) os' := by
    rw [← hos']; exact gets_total g _
  have hgB := gets_total g (sizePlaces names os')
  have hne' : ∀ r ∈ (es.map fun e => (⟨Ψ, e⟩ : Place)) ++ sizePlaces names os', ∃ o, S r o := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨p, hp, hP⟩ := forall₂_mem_right hAA hr
      obtain ⟨o, hM⟩ := gets_some hg p hp
      exact ⟨o, p, List.mem_append_left _ hp, hP, hM⟩
    · obtain ⟨p, hp, hP⟩ := forall₂_mem_right hBB hr
      obtain ⟨o, hM⟩ := gets_some hs p hp
      exact ⟨o, p, List.mem_append_right _ hp, hP, hM⟩
  have hr' : ∀ r ∈ (es.map fun e => (⟨Ψ, e⟩ : Place)) ++ sizePlaces names os', ∀ y,
      (fun r => some (g r)) r = some y → MayOut w₂ r y := by
    intro r hr y hy
    simp only [Option.some.injEq] at hy
    subst hy
    exact (hspec r (hne' r hr)).1
  have hviol : List.Forall₂ (fun a b => a.IsVal = false → ORel w₂ a b) (os ++ osS)
      (os' ++ (sizePlaces names os').map g) := by
    refine hU.imp fun a b hab hv => ?_
    obtain ⟨ρ, hρ, -, hsp⟩ := hab
    rcases hsp a hρ with h | ⟨⟨v, rfl, -⟩, -⟩
    · exact h
    · simp [Outcome.IsVal] at hv
  have hmain : ∃ o'', strict (os' ++ (sizePlaces names os').map g) F' = some o'' ∧
      (ORel w₂ o o'' ∨ (o''.HasPresent ∧ ∀ v, o = .val v → v.Rigid)) := by
    by_cases hG : (os ++ osS).all Outcome.IsVal = true
    · obtain ⟨vs, hvs⟩ := all_val_mapM hG
      have hFo : F vs = some o := by
        unfold strict at ho
        simpa [hG, hvs] using ho
      have heq := mapM_value hvs
      obtain ⟨qs, hqs, hql⟩ := hF vs hFo
      have hos_len : os.length = es.length := by rw [ListKeysProof.gets_length hg]; simp
      have hosS : osS = (vs.drop es.length).map Outcome.val := by
        have h := congrArg (List.drop os.length) heq
        simp at h
        rw [h, hos_len, List.map_drop]
      have hrigid : ∀ v, Outcome.val v ∈ osS → v.Rigid := by
        intro v hv
        rw [hosS] at hv
        obtain ⟨u, hu, he⟩ := List.mem_map.mp hv
        cases he
        exact numOf_rigid (mapM_isSome (f := numOf) (by rw [hqs]; rfl) _ hu)
      have hBlen : (sizePlaces names os).length = names.length := by
        rw [← ListKeysProof.gets_length hs, hosS, List.length_map, ← mapM_length hqs, hql]
      have hinsts := sizePlaces_all (by rw [hlen, hos_len]) hBlen
      have hp2 : List.Forall₂ (fun a b => ORel w₂ a b ∨ b.HasPresent) (os ++ osS)
          (os' ++ (sizePlaces names os').map g) := by
        refine hU.imp fun a b hab => ?_
        obtain ⟨ρ, hρ, -, hsp⟩ := hab
        rcases hsp a hρ with h | ⟨⟨v, rfl, -⟩, -, h3⟩
        · exact Or.inl h
        · rcases h3 with hp | ⟨S', h', hv⟩ | ⟨v₀, hv₀, hnr, hni⟩
          · exact Or.inr hp
          · exfalso
            have := List.all_eq_true.mp hG _ (hsrc ρ _ hv)
            simp [Outcome.IsVal] at this
          · exfalso
            rcases List.mem_append.mp (hsrc ρ _ hv₀) with hm | hm
            · obtain ⟨j, hj⟩ := hinsts _ hm
              exact hni j (inst?_some hj)
            · exact hnr (hrigid v₀ hm)
      rcases forall₂_or hp2 with hO | ⟨a, -, b, hb, hp⟩
      · obtain ⟨o'', h1, h2⟩ := strict_exact hO ho hf
        exact ⟨o'', h1, Or.inl h2⟩
      · obtain ⟨o'', h1, h2⟩ := strict_present (f' := F') hb hp
        exact ⟨o'', h1, Or.inr ⟨h2, fun v hv => hFs vs v (by rw [← hv]; exact hFo)⟩⟩
    · obtain ⟨o'', h1, h2⟩ := strict_viol hviol hG ho
      exact ⟨o'', h1, Or.inl h2⟩
  obtain ⟨o'', hst, hrel⟩ := hmain
  have hAst := hA hgA hgB hst (hrel.imp id (·.1))
  have hm := MayOut.step hAst hr'
  refine ⟨?_, ?_⟩
  · rcases hrel with h | ⟨hp, hv⟩
    · exact Or.inl ⟨o'', hm, h⟩
    · exact Covered.free ⟨o'', hm, hp⟩ hv
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨r', hrm, hP⟩ := forall₂_mem_left hAA hr
      exact ⟨r', hP, MayRead'.step hAst hr' (List.mem_append_left _ hrm)⟩
    · obtain ⟨r', hrm, hP⟩ := forall₂_mem_left hBB hr
      exact ⟨r', hP, MayRead'.step hAst hr' (List.mem_append_right _ hrm)⟩

/-- A target outcome related to a source outcome, or with a `present` source, nests no deeper than
the target allows. -/
theorem p4_or_depth {w₁ w₂ : World} (hW : SimWorlds w₁ w₂) {o o' : Outcome}
    (hd : o.DepthLE w₁.depthLimit) (h : ORel w₂ o o' ∨ o'.HasPresent) :
    o'.DepthLE w₂.depthLimit := by
  rcases h with h | h
  · exact hW.depth_out h hd
  · cases o' with
    | val v =>
      obtain ⟨s, hs, -⟩ := h
      simp [Outcome.sources] at hs
    | violation => trivial

end QuerySimStepStrict

open QuerySimStepBasic QuerySimStepStrict

theorem step_sim_strict {w₁ w₂ : World} {M : Memo} {π₁ π₂ : Place} {rs : List Place}
    {o : Outcome} (hW : SimWorlds w₁ w₂) (h : Step w₁.ctx M π₁ rs o)
    (he : ¬ π₁.IsElement) (hg : π₁.expr.simGroup = .strict) (hag : LocalAgree w₁ w₂ π₁)
    (ih : ReadsCov w₁ w₂ M rs) (hπ : PRel w₂ π₁ π₂) (hd : o.DepthLE w₁.depthLimit) :
    StepCov w₂ π₂ rs o := by
  obtain ⟨Φ, e₁⟩ := π₁
  obtain ⟨Ψ, e₂⟩ := π₂
  obtain ⟨he₂, hΦ⟩ := hπ
  simp only at he₂ hΦ
  subst he₂
  have hcovΦ : ∀ x o', (⟨Φ, x⟩ : Place) ∈ rs → M ⟨Φ, x⟩ = some o' → Covered w₂ ⟨Ψ, x⟩ o' :=
    fun x o' hm hM => (ih _ hm o' hM).2 _ ⟨rfl, hΦ⟩
  cases h with
  | @prim _ op es os o hgets ho =>
    refine strict_case (x := .prim op es) (xs := es)
      (fun y o' hy hM => hcovΦ y o' (List.mem_map_of_mem hy) hM) hgets ho
      (fun vs vs' hr h => primOut_sim hW.δ hr h)
      (fun hg' hs hor => AStep.step (Step.prim hg' hs) (by rintro ⟨k, hk, -⟩; cases hk)
        (p3_noChange rfl) (p4_or_depth hW hd hor)) ?_ hΦ
    rintro v rfl - - ⟨y, hy, u, o₁, hM, hu, -⟩
    obtain ⟨vs, rfl, hf⟩ := strict_val ho
    have hne : Op.apply w₁.ctx.δ op vs ≠ none := by
      intro hn
      simp [primOut, hn] at hf
    obtain ⟨u', hu', he'⟩ := List.mem_map.mp (gets_out hgets (List.mem_map_of_mem hy) hM)
    have hue : u' = u := by cases he'; rfl
    subst hue
    exact absurd (.scalar (apply_views hne u' hu')) hu.1
  | @range _ lo hi os o hgets ho =>
    refine strict_case (x := .range lo hi) (xs := [lo, hi])
      (fun y o' hy hM => hcovΦ y o' (List.mem_map_of_mem hy) hM) hgets ho
      (fun vs vs' hr h => rangeOut_sim hr h)
      (fun hg' hs hor => AStep.step (Step.range hg' hs) (by rintro ⟨k, hk, -⟩; cases hk)
        (p3_noChange rfl) (p4_or_depth hW hd hor)) ?_ hΦ
    rintro v rfl hp - -
    obtain ⟨vs, hvs, hf⟩ := strict_val ho
    rcases vs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [rangeOut] at hf
    subst hf
    have hv2 := gets_vals (Φ := Φ) (xs := [lo, hi]) (by rw [← hvs]; exact hgets)
    cases hv2 with
    | cons hMa hr =>
      cases hr with
      | cons hMb _ =>
        refine range_cov (hcovΦ lo _ (by simp) hMa) (hcovΦ hi _ (by simp) hMb) (fun h => ?_) hp
        subst h
        rw [hMa] at hMb
        cases hMb
        rfl
  | @lower _ e os o hgets ho =>
    refine strict_case (x := .lower e) (xs := [e])
      (fun y o' hy hM => hcovΦ y o' (List.mem_map_of_mem hy) hM) hgets ho
      (fun vs vs' hr h => endOut_sim hr h)
      (fun hg' hs hor => AStep.step (Step.lower hg' hs) (by rintro ⟨k, hk, -⟩; cases hk)
        (p3_noChange rfl) (p4_or_depth hW hd hor)) ?_ hΦ
    rintro v rfl hp - -
    obtain ⟨vs, hvs, hf⟩ := strict_val ho
    rcases vs with _ | ⟨u, _ | _⟩
    · simp [endOut] at hf
    · cases u with
      | range lo hi =>
        have hv1 := gets_vals (Φ := Φ) (xs := [e]) (by rw [← hvs]; exact hgets)
        cases hv1 with
        | cons hMe _ =>
          have hres := end_cov (upper := false) (hcovΦ e _ (by simp) hMe)
            (fun hg' hs hd' => AStep.step (Step.lower hg' hs) (by rintro ⟨k, hk, -⟩; cases hk)
              (p3_noChange rfl) hd') hp rfl
          simp only [endOut, Option.some.injEq, Outcome.val.injEq] at hf
          rw [← hf]
          exact hres
      | _ => simp [endOut] at hf
    · simp [endOut] at hf
  | @upper _ e os o hgets ho =>
    refine strict_case (x := .upper e) (xs := [e])
      (fun y o' hy hM => hcovΦ y o' (List.mem_map_of_mem hy) hM) hgets ho
      (fun vs vs' hr h => endOut_sim hr h)
      (fun hg' hs hor => AStep.step (Step.upper hg' hs) (by rintro ⟨k, hk, -⟩; cases hk)
        (p3_noChange rfl) (p4_or_depth hW hd hor)) ?_ hΦ
    rintro v rfl hp - -
    obtain ⟨vs, hvs, hf⟩ := strict_val ho
    rcases vs with _ | ⟨u, _ | _⟩
    · simp [endOut] at hf
    · cases u with
      | range lo hi =>
        have hv1 := gets_vals (Φ := Φ) (xs := [e]) (by rw [← hvs]; exact hgets)
        cases hv1 with
        | cons hMe _ =>
          have hres := end_cov (upper := true) (hcovΦ e _ (by simp) hMe)
            (fun hg' hs hd' => AStep.step (Step.upper hg' hs) (by rintro ⟨k, hk, -⟩; cases hk)
              (p3_noChange rfl) hd') hp rfl
          simp only [endOut, Option.some.injEq, Outcome.val.injEq] at hf
          rw [← hf]
          exact hres
      | _ => simp [endOut] at hf
    · simp [endOut] at hf
  | @member _ x r os o hgets ho =>
    refine strict_case (x := .member x r) (xs := [x, r])
      (fun y o' hy hM => hcovΦ y o' (List.mem_map_of_mem hy) hM) hgets ho
      (fun vs vs' hr h => memberOut_sim hr h)
      (fun hg' hs hor => AStep.step (Step.member hg' hs) (by rintro ⟨k, hk, -⟩; cases hk)
        (p3_noChange rfl) (p4_or_depth hW hd hor)) ?_ hΦ
    rintro v rfl hp - -
    obtain ⟨vs, -, hf⟩ := strict_val ho
    exact Covered.free hp (fun v' hv' => by cases hv'; exact memberOut_scalar hf)
  | @violate _ g es ty os o hgets ho =>
    refine strict_case (x := .violate g es ty) (xs := es)
      (f' := fun vs => some (w₂.ctx.raise Ψ (.stated g vs)))
      (fun y o' hy hM => hcovΦ y o' (List.mem_map_of_mem hy) hM) hgets ho
      (fun vs vs' _ h => by
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨_, rfl, .violation fun hp => absurd hp (raise_not_present (by simp))⟩)
      (fun hg' hs hor => AStep.step (Step.violate hg' hs) (by rintro ⟨k, hk, -⟩; cases hk)
        (p3_noChange rfl) (p4_or_depth hW hd hor)) ?_ hΦ
    rintro v rfl
    obtain ⟨vs, -, hf⟩ := strict_val ho
    simp [Ctx.raise] at hf
  | @append _ a b os o hgets ho =>
    refine strict_case (x := .append a b) (xs := [a, b])
      (fun y o' hy hM => hcovΦ y o' (List.mem_map_of_mem hy) hM) hgets ho
      (fun vs vs' hr h => appendOut_sim hr h)
      (fun hg' hs hor => AStep.step (Step.append hg' hs) (by rintro ⟨k, hk, -⟩; cases hk)
        (p3_noChange rfl) (p4_or_depth hW hd hor)) ?_ hΦ
    rintro v rfl hp hrd -
    obtain ⟨vs, hvs, hf⟩ := strict_val ho
    obtain ⟨va, vb, xa, xb, rfl, ha, hb, rfl⟩ := appendOut_inv hf
    have hv2 := gets_vals (Φ := Φ) (xs := [a, b]) (by rw [← hvs]; exact hgets)
    cases hv2 with
    | cons hMa hr =>
      cases hr with
      | cons hMb _ =>
        have hca := hcovΦ a _ (by simp) hMa
        have hcb := hcovΦ b _ (by simp) hMb
        refine Covered.of_present_list hp rfl fun t ht => ?_
        rcases List.mem_append.mp ht with ht | ht
        · exact ElemCov.pass (hrd a (by simp)) (Or.inl rfl) ((Covered.list hca ha).2 t ht)
        · exact ElemCov.pass (hrd b (by simp)) (Or.inr rfl) ((Covered.list hcb hb).2 t ht)
  | @top _ l n os o hgets ho =>
    refine strict_case (x := .top l n) (xs := [l, n]) (f' := topOut w₂.ctx Ψ)
      (fun y o' hy hM => hcovΦ y o' (List.mem_map_of_mem hy) hM) hgets ho
      (fun vs vs' hr h => topOut_sim hr h)
      (fun hg' hs hor => AStep.step (Step.top hg' hs) (by rintro ⟨k, hk, -⟩; cases hk)
        (p3_noChange rfl) (p4_or_depth hW hd hor)) ?_ hΦ
    rintro v rfl hp hrd -
    obtain ⟨vs, hvs, hf⟩ := strict_val ho
    obtain ⟨vl, q, ts, k, rfl, hl, rfl⟩ := topOut_inv hf
    have hv2 := gets_vals (Φ := Φ) (xs := [l, n]) (by rw [← hvs]; exact hgets)
    cases hv2 with
    | cons hMl _ =>
      have hcl := hcovΦ l _ (by simp) hMl
      exact Covered.of_present_list hp rfl fun t ht =>
        ElemCov.pass (hrd l (by simp)) rfl ((Covered.list hcl hl).2 t (List.mem_of_mem_take ht))
  | @lookup _ t ks os o hgets ho =>
    refine strict_case (x := .lookup t ks) (xs := t :: ks) (f' := lookupOut w₂.ctx Ψ)
      (fun y o' hy hM => hcovΦ y o' (List.mem_map_of_mem hy) hM) hgets ho
      (fun vs vs' hr h => lookupOut_sim hr h)
      (fun hg' hs hor => AStep.step (Step.lookup hg' hs) (by rintro ⟨k, hk, -⟩; cases hk)
        (p3_noChange rfl) (p4_or_depth hW hd hor)) ?_ hΦ
    rintro v rfl - - ⟨y, hy, u, o₁, hM, hu, hmo, hp₁⟩
    obtain ⟨vs, hvs, hf⟩ := strict_val ho
    obtain ⟨rows, kvs, r, key, rfl, rfl, hmem, hks⟩ := lookupOut_inv hf
    have hv2 := gets_vals (Φ := Φ) (xs := t :: ks) (by rw [← hvs]; exact hgets)
    cases hv2 with
    | cons hMt hks2 =>
      have hyt : y = t := by
        rcases List.mem_cons.mp hy with h | h
        · exact h
        · exfalso
          obtain ⟨u', hu', hMu⟩ := forall₂_mem_left hks2 h
          rw [hMu] at hM
          cases hM
          exact hu.1 (hks _ hu')
      subst hyt
      have hct := hcovΦ y _ (by simp) hMt
      have hel := (Covered.list hct rfl).2 (.ready (.inst r))
        (List.mem_map.mpr ⟨(r, key), hmem, rfl⟩)
      cases hel with
      | scalar hv => exact absurd rfl (hv.ne_inst r)
      | ready ht hF hor =>
        cases hor with
        | val hvv =>
          obtain ⟨r', rfl, hI⟩ := VRel.inst_left hvv
          exact Or.inl ⟨_, MayOut.pick (x := .lookup y ks) rfl hmo hp₁ ht hF, .val (.inst hI)⟩
  | @unit _ fs os osS o hgets hs ho =>
    have e1 : ∀ Θ : Frame, (fs.map fun f => (⟨Θ, f.1⟩ : Place)) =
        (fs.map (·.1)).map fun e => ⟨Θ, e⟩ := fun Θ => by
      simp [List.map_map, Function.comp_def]
    rw [e1 Φ] at hgets ih ⊢
    refine unit_case (x := .unit fs) (es := fs.map (·.1))
      (F' := fun vs => unitOut w₂.ctx Ψ (fs.map fun f => (f.2.1, f.2.2.1))
        (fs.map fun f => f.2.2.2)
        (w₂.ctx.prog.factorsDim (fs.map fun f => ([], f.2.1, f.2.2.1, f.2.2.2)))
        (vs.drop fs.length))
      (by simp) hgets hs ho ?_ ?_ ?_ ?_ ih hΦ
    · intro vs h
      rw [List.length_map]
      exact unitOut_inv h
    · intro vs v h
      exact unitOut_scalar h
    · intro vs vs' hr h
      rw [← hW.prog]
      exact unitOut_sim hr h
    · intro os' osS' o' M' hga hgb hst hor
      have hA := AStep.step (w := w₂) (Step.unit (Φ := Ψ) (fs := fs) (M := M')
        (by rw [e1 Ψ]; exact hga) hgb hst) (by rintro ⟨k, hk, -⟩; cases hk)
        (p3_noChange rfl) (p4_or_depth hW hd hor)
      rw [e1 Ψ] at hA
      exact hA
  | _ => simp [Expr.simGroup] at hg

end Lemma.Ir
