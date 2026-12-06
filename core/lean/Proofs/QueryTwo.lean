module
public import Proofs.QueryTwoFind
public import Proofs.QueryTwoMerge
public import Proofs.QueryTwoPin

/-! Part F1 of the finite world (`sim_plan.md` section F), two outcomes (`two_outcomes`): a good place
of the widening world that may have two different outcomes may have a `present` source, for every
set `Ch` of places that may change.

By induction on `μ` (part R): the places that a rule at a good place reads are good and below it, so
F1 holds there. A way of the place that is no rule of it gives a `present` source at once
(`classify`). Two rules that read a value through a value they read are compared by the first read
whose outcomes differ (`QueryTwoFam`, `QueryTwoFind`). Two runs of any other rule merge
(`Step.merge`): at a place that both read with different outcomes the merged memo has an outcome
with a `present` source of that place, and `Step.ob` then says that the merged outcome keeps what both
outcomes owe, so it is neither of them unless it has a `present` source. A supplied value merges
because the instances on a path that the request makes are pinned (`instanceAt_pin`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace QueryTwo

open Rank

/-! ## Paths that a supplied value names -/

/-- Two memos whose reads are outcomes of the widening world read a path alike. -/
theorem pathRead_pin {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    (Ch : Place → Prop) {M₁ M₂ : Memo} {q : Key} {o o' : Outcome} {r r' : List Place}
    (h : PathRead c M₁ q o r) (h' : PathRead c M₂ q o' r')
    (hv₁ : ∀ x ∈ r, ∀ y, M₁ x = some y → MayOut (Ctx.wideningCh c A L Ch) x y)
    (hv₂ : ∀ x ∈ r', ∀ y, M₂ x = some y → MayOut (Ctx.wideningCh c A L Ch) x y) :
    o = o' ∧ r = r' ∧ M₁.EqOn M₂ r := by
  cases h with
  | inst hi hm =>
    cases h' with
    | inst hi' _ =>
      obtain ⟨rfl, rfl, hE⟩ := instanceAt_pin hS Ch hi hi' hm hv₁ hv₂
      exact ⟨rfl, rfl, hE⟩
    | missing _ _ _ _ _ _ hr hq _ =>
      obtain ⟨n, hn, -⟩ := hm _ _ _ _ hq
      rw [hr] at hn
      cases hn
  | missing hi hmp hD hmm hg hb hr hq hM =>
    cases h' with
    | inst _ hm' =>
      obtain ⟨n, hn', -⟩ := hm' _ _ _ _ hq
      rw [hr] at hn'
      cases hn'
    | missing hi' hmp' hD' hmm' hg' hb' hr' hq' hM' =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := missing_unique hmp hmp' hr hr' (hq.symm.trans hq')
      obtain ⟨rfl, rfl, hE⟩ := instanceAt_pin hS Ch hi hi' hmp
        (fun x hx => hv₁ x (List.mem_append_left _ hx))
        (fun x hx => hv₂ x (List.mem_append_left _ hx))
      rw [hD] at hD'
      cases hD'
      rw [hmm] at hmm'
      cases hmm'
      refine ⟨rfl, rfl, ?_⟩
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hE x hx
      · rw [List.mem_singleton] at hx
        subst hx
        rw [hM, hM']

/-! ## Two runs of one rule -/

/-- Two runs of one rule of a place with different outcomes, whose reads have F1: the merged run
has an outcome with a `present` source. -/
theorem step_two {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) (Ch : Place → Prop)
    {π : Place} {M₁ M₂ : Memo} {rs₁ rs₂ : List Place} {o₁ o₂ : Outcome}
    (h₁ : Step c M₁ π rs₁ o₁) (he : ¬ π.IsElement)
    (hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ Ch ⟨π.frame, l⟩)
    (hr₁ : ∀ r ∈ rs₁, ∀ o', M₁ r = some o' → MayOut (Ctx.wideningCh c A L Ch) r o')
    (hT₁ : ∀ r ∈ rs₁, Two (Ctx.wideningCh c A L Ch) r)
    (h₂ : Step c M₂ π rs₂ o₂)
    (hr₂ : ∀ r ∈ rs₂, ∀ o', M₂ r = some o' → MayOut (Ctx.wideningCh c A L Ch) r o')
    (hne : o₁ ≠ o₂) : MayBePresent (Ctx.wideningCh c A L Ch) π := by
  let W := Ctx.wideningCh c A L Ch
  let P : Place → Outcome := fun r =>
    if h : MayBePresent W r then Classical.choose h else c.raise r.frame .present
  have hPs : ∀ r ∈ rs₁, r ∈ rs₂ → M₁ r ≠ M₂ r → MayOut W r (P r) ∧ (P r).HasPresent := by
    intro r h1 h2 hd
    obtain ⟨a, ha⟩ := Step.defd h₁ r h1
    obtain ⟨b, hb⟩ := Step.defd h₂ r h2
    have hmp : MayBePresent W r :=
      hT₁ r h1 a b (hr₁ r h1 a ha) (hr₂ r h2 b hb) (fun h => hd (by rw [ha, hb, h]))
    have hPr : P r = Classical.choose hmp := by simp [P, hmp]
    rw [hPr]
    exact Classical.choose_spec hmp
  have hP : ∀ r ∈ rs₁, r ∈ rs₂ → M₁ r ≠ M₂ r → (P r).NoValue :=
    fun r h1 h2 hd => hasPresent_noValue (hPs r h1 h2 hd).2
  obtain ⟨rs₃, o₃, h₃⟩ := Step.merge hP
    (fun q o o' r r' hq hq' hs hs' => pathRead_pin hS Ch hq hq'
      (fun x hx y hy => hr₁ x (hs x hx) y hy) (fun x hx y hy => hr₂ x (hs' x hx) y hy)) h₁ h₂
  have hv₃ : ∀ r ∈ rs₃, ∀ y, mergeMemo M₁ M₂ rs₁ rs₂ P r = some y → MayOut W r y := by
    intro r _ y hy
    unfold mergeMemo at hy
    split_ifs at hy with hd h1 h2
    · cases hy
      exact (hPs r hd.1 hd.2.1 hd.2.2).1
    · exact hr₁ r h1 y hy
    · exact hr₂ r h2 y hy
  let M₁' : Memo := fun r => if r ∈ rs₁ then M₁ r else none
  let M₂' : Memo := fun r => if r ∈ rs₂ then M₂ r else none
  have h₁' : Step c M₁' π rs₁ o₁ := Step.congr h₁ (fun r hr => by simp [M₁', hr])
  have h₂' : Step c M₂' π rs₂ o₂ := Step.congr h₂ (fun r hr => by simp [M₂', hr])
  have hR₁ : (mergeMemo M₁ M₂ rs₁ rs₂ P).Rel M₁' := by
    intro r a b ha hb
    have hr1 : r ∈ rs₁ := by
      by_contra h
      simp [M₁', h] at hb
    simp only [M₁', hr1, ↓reduceIte] at hb
    unfold mergeMemo at ha
    split_ifs at ha with hd
    · cases ha
      have hp := (hPs r hd.1 hd.2.1 hd.2.2).2
      exact Ob.triv (hasPresent_noValue hp) (hasPresent_not_allFinal hp)
    · rw [ha] at hb
      cases hb
      exact Ob.refl _
  have hR₂ : (mergeMemo M₁ M₂ rs₁ rs₂ P).Rel M₂' := by
    intro r a b ha hb
    have hr2 : r ∈ rs₂ := by
      by_contra h
      simp [M₂', h] at hb
    simp only [M₂', hr2, ↓reduceIte] at hb
    unfold mergeMemo at ha
    split_ifs at ha with hd h1
    · cases ha
      have hp := (hPs r hd.1 hd.2.1 hd.2.2).2
      exact Ob.triv (hasPresent_noValue hp) (hasPresent_not_allFinal hp)
    · have heq : M₁ r = M₂ r := by
        by_contra h
        exact hd ⟨h1, hr2, h⟩
      rw [ha, hb] at heq
      cases heq
      exact Ob.refl _
    · rw [ha] at hb
      cases hb
      exact Ob.refl _
  have hext : ∀ k v, c.req k = some v → c.req k = some v := fun _ _ h => h
  have hnew : NewKeysOk c c.req := fun _ h1 h2 => absurd h1 h2
  have ob₁ := Step.ob hR₁ hext hnew (fun _ _ _ _ h => h) h₃ h₁'
  have ob₂ := Step.ob hR₂ hext hnew (fun _ _ _ _ h => h) h₃ h₂'
  by_cases hA : o₃.AllFinal
  · exact absurd ((ob₁.2 hA).trans (ob₂.2 hA).symm) hne
  · have hp := hasPresent_of_not_allFinal hA
    exact ⟨o₃, MayOut.step (AStep.step h₃ he hc (hasPresent_depth hp _)) hv₃, hp⟩

/-! ## Two rules of one place -/

/-- A rule of a place of no expression that reads a value through a value it read is a step of its
rule, or a `given` whose value may still change, which may be `present`. -/
theorem aStep_plain {w : World} {M : Memo} {Φ : Frame} {x : Expr} {rs : List Place} {o : Outcome}
    (hA : AStep w M ⟨Φ, x⟩ rs o) (hp : ¬ ∃ e l ds ty, x = .project e l ds ty)
    (hf : ¬ ∃ l, x = .first l) (hl : ¬ ∃ l, x = .last l) (hd : ¬ ∃ l cond, x = .find l cond)
    (hu : ¬ ∃ l, x = .unique l) (hi : ¬ ∃ l, x = .index l) :
    MayBePresent w ⟨Φ, x⟩ ∨ (Step w.ctx M ⟨Φ, x⟩ rs o ∧ ¬ Place.IsElement ⟨Φ, x⟩ ∧
      ∀ l b, x.bodyOp? = some (l, b) → ¬ w.Changes ⟨Φ, l⟩) := by
  cases hA with
  | step h he hc _ => exact Or.inr ⟨h, he, hc⟩
  | supplied hb hD hm hs _ => exact Or.inl (present_of fun _ hv => MayOut.opened hb hD hm hs hv)
  | openReads hb hD hm hs =>
    exact Or.inl (present_of fun _ hv => MayOut.opened hb hD hm (Or.inl hs) hv)
  | member => exact absurd ⟨_, _, _, _, rfl⟩ hp
  | head => exact absurd ⟨_, rfl⟩ hf
  | tail => exact absurd ⟨_, rfl⟩ hl
  | found => exact absurd ⟨_, _, rfl⟩ hd
  | keys hx =>
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact absurd ⟨_, rfl⟩ hu
    · exact absurd ⟨_, rfl⟩ hi

/-- Two rules of a place with different outcomes, whose reads have F1. -/
theorem pair {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) (Ch : Place → Prop)
    {π : Place} {M₁ M₂ : Memo} {rs₁ rs₂ : List Place} {o₁ o₂ : Outcome}
    (hA₁ : AStep (Ctx.wideningCh c A L Ch) M₁ π rs₁ o₁)
    (hr₁ : ∀ r ∈ rs₁, ∀ o', M₁ r = some o' → MayOut (Ctx.wideningCh c A L Ch) r o')
    (hT₁ : ∀ r ∈ rs₁, Two (Ctx.wideningCh c A L Ch) r)
    (hA₂ : AStep (Ctx.wideningCh c A L Ch) M₂ π rs₂ o₂)
    (hr₂ : ∀ r ∈ rs₂, ∀ o', M₂ r = some o' → MayOut (Ctx.wideningCh c A L Ch) r o')
    (hT₂ : ∀ r ∈ rs₂, Two (Ctx.wideningCh c A L Ch) r)
    (hne : o₁ ≠ o₂) : MayBePresent (Ctx.wideningCh c A L Ch) π := by
  obtain ⟨Φ, x⟩ := π
  by_cases hp : ∃ e l ds ty, x = .project e l ds ty
  · obtain ⟨e, l, ds, ty, rfl⟩ := hp
    exact proj_two (proj_view hA₁ hr₁ hT₁) (proj_view hA₂ hr₂ hT₂) hne
  by_cases hf : ∃ l, x = .first l
  · obtain ⟨l, rfl⟩ := hf
    exact first_two (first_view hA₁ hr₁ hT₁) (first_view hA₂ hr₂ hT₂) hne
  by_cases hl : ∃ l, x = .last l
  · obtain ⟨l, rfl⟩ := hl
    exact last_two (last_view hA₁ hr₁ hT₁) (last_view hA₂ hr₂ hT₂) hne
  by_cases hd : ∃ l cond, x = .find l cond
  · obtain ⟨l, cond, rfl⟩ := hd
    exact find_two (find_view hA₁ hr₁ hT₁) (find_view hA₂ hr₂ hT₂) hne
  by_cases hu : ∃ l, x = .unique l
  · obtain ⟨l, rfl⟩ := hu
    have hx : (Expr.unique l = .unique l ∧ false = false) ∨ (Expr.unique l = .index l ∧ false = true) :=
      Or.inl ⟨rfl, rfl⟩
    exact keys_two hx (keys_view hA₁ hx hr₁ hT₁) (keys_view hA₂ hx hr₂ hT₂) hne
  by_cases hi : ∃ l, x = .index l
  · obtain ⟨l, rfl⟩ := hi
    have hx : (Expr.index l = .unique l ∧ true = false) ∨ (Expr.index l = .index l ∧ true = true) :=
      Or.inr ⟨rfl, rfl⟩
    exact keys_two hx (keys_view hA₁ hx hr₁ hT₁) (keys_view hA₂ hx hr₂ hT₂) hne
  rcases aStep_plain hA₁ hp hf hl hd hu hi with h | ⟨hS₁, he, hc⟩
  · exact h
  rcases aStep_plain hA₂ hp hf hl hd hu hi with h | ⟨hS₂, -, -⟩
  · exact h
  exact step_two hS Ch hS₁ he hc hr₁ hT₁ hS₂ hr₂ hne

/-! ## F1 -/

/-- Every good place of the widening world has F1. -/
theorem two_good {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) (Ch : Place → Prop) :
    ∀ π, GoodP (Ctx.wideningCh c A L Ch) A π → Two (Ctx.wideningCh c A L Ch) π := by
  have hR := ranked_widening hS Ch
  intro π
  induction π using (InvImage.wf (μ (Ctx.wideningCh c A L Ch) A) wellFounded_lt).induction with
  | _ π IH =>
    intro hg a b ha hb hab
    rcases classify ha with hp | ⟨M₁, rs₁, hA₁, hr₁⟩
    · exact hp
    rcases classify hb with hp | ⟨M₂, rs₂, hA₂, hr₂⟩
    · exact hp
    have hT₁ : ∀ r ∈ rs₁, Two (Ctx.wideningCh c A L Ch) r := fun r hm =>
      have h := hR.step hg hA₁ hr₁ r hm
      IH r h.2 h.1
    have hT₂ : ∀ r ∈ rs₂, Two (Ctx.wideningCh c A L Ch) r := fun r hm =>
      have h := hR.step hg hA₂ hr₂ r hm
      IH r h.2 h.1
    exact pair hS Ch hA₁ hr₁ hT₁ hA₂ hr₂ hT₂ hab

/-- **F1, two outcomes**: a good place of the widening world that may have two different outcomes
may have a `present` source, for every set `Ch` of places that may change. -/
theorem two_outcomes {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    (Ch : Place → Prop) {π : Place} {o₁ o₂ : Outcome}
    (hg : GoodP (Ctx.wideningCh c A L Ch) A π) (h₁ : MayOut (Ctx.wideningCh c A L Ch) π o₁)
    (h₂ : MayOut (Ctx.wideningCh c A L Ch) π o₂) (hne : o₁ ≠ o₂) :
    MayBePresent (Ctx.wideningCh c A L Ch) π :=
  two_good hS Ch π hg o₁ o₂ h₁ h₂ hne

end QueryTwo

end QueryDepthW

end Lemma.Ir
