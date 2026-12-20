module
public import Proofs.QueryTwo
public import Proofs.QueryLateRank

/-! A good place that may have no `present` source has at
most one outcome, in the world of the requests that widen an accepted request (`Ctx.widening`) and
in the world of the requests that a plan may accept (`Ctx.accepting`): `pinned_unique`.

The widening world is `QueryTwo.two_outcomes` (F1). F1 is proven there by induction on `μ` (part R)
for the widening world only: the one fact of that world it uses is that the instances at a path the
request makes are pinned (`instanceAt_pin`). Here F1 is proven for every ranked world whose
instances at made paths are pinned (`InstPin`), by the same induction; the accepting world has that
fact, as its request supplies nothing, so a made path passes through no row and only applications,
whose one outcome is the instance their rule makes (`apply_invC`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace QueryTwo

open Rank

/-! ## Worlds whose instances at made paths are pinned -/

/-- Two memos whose reads are outcomes of the world find the same instance at a path that the request
of the world makes, by the same places, with the same outcomes there. -/
def InstPin (w : Late.World) : Prop :=
  ∀ {M₁ M₂ : Memo} {q : Key} {i₁ i₂ : Instance} {r₁ r₂ : List Place},
    InstanceAt w.ctx M₁ q i₁ r₁ → InstanceAt w.ctx M₂ q i₂ r₂ → w.ctx.PathMade q →
    (∀ r ∈ r₁, ∀ x, M₁ r = some x → Late.MayOut w r x) →
    (∀ r ∈ r₂, ∀ x, M₂ r = some x → Late.MayOut w r x) →
    i₁ = i₂ ∧ r₁ = r₂ ∧ M₁.EqOn M₂ r₁

theorem instPin_widening {c : Ctx} {A : Annotations} (hS : Setup c A)
    (Ch : Place → Prop) : InstPin (Ctx.wideningCh c Ch).whole :=
  fun h₁ h₂ hq hv₁ hv₂ => instanceAt_pin hS Ch h₁ h₂ hq
    (fun r hr x hx => (Late.mayOut_whole _).mp (hv₁ r hr x hx))
    (fun r hr x hx => (Late.mayOut_whole _).mp (hv₂ r hr x hx))

/-- In a world whose request supplies nothing, a made path passes through no row, so the instances
at it are found by applications only, each of one outcome. -/
theorem instPin_noReq {w : Late.World} (hw : w.Sound) (hreq : ∀ k, w.ctx.req k = none) {M₁ : Memo} {q : Key}
    {i₁ : Instance} {r₁ : List Place} (h₁ : InstanceAt w.ctx M₁ q i₁ r₁) :
    ∀ {M₂ : Memo} {i₂ : Instance} {r₂ : List Place}, InstanceAt w.ctx M₂ q i₂ r₂ →
      w.ctx.PathMade q →
      (∀ r ∈ r₁, ∀ x, M₁ r = some x → Late.MayOut w r x) →
      (∀ r ∈ r₂, ∀ x, M₂ r = some x → Late.MayOut w r x) →
      i₁ = i₂ ∧ r₁ = r₂ ∧ M₁.EqOn M₂ r₁ := by
  induction h₁ with
  | root hq =>
    intro M₂ i₂ r₂ h₂ _ _ _
    subst hq
    cases h₂ with
    | root _ => exact ⟨rfl, rfl, Memo.EqOn.nil⟩
    | app _ _ _ _ hq' => simp at hq'
    | row _ _ _ _ _ _ _ hq' => simp at hq'
  | @app q p i j n l e rs hi he hj hp hq ihi =>
    intro M₂ i₂ r₂ h₂ hmade hv₁ hv₂
    subst hq
    cases h₂ with
    | root hq' => simp at hq'
    | row _ _ _ _ _ _ _ hq' =>
      have := congrArg List.reverse hq'
      simp at this
    | @app q' p₂ i₂' j₂ n₂ l₂ e₂ rs₂ hi₂ he₂ hj₂ hp₂ hq₂ =>
      obtain ⟨hpp, hnn⟩ := List.append_inj' hq₂ (by simp)
      simp only [List.cons.injEq, Segment.application.injEq, and_true] at hnn
      subst hpp hnn
      obtain ⟨hii, hrs, heq⟩ := ihi hi₂ (QuerySimGiven.pathMade_prefix hmade rfl)
        (fun r hr => hv₁ r (List.mem_append_left _ hr))
        (fun r hr => hv₂ r (List.mem_append_left _ hr))
      subst hii hrs
      rw [he] at he₂
      simp only [Option.some.injEq, Prod.mk.injEq] at he₂
      obtain ⟨rfl, rfl⟩ := he₂
      obtain ⟨f, args, rfl⟩ := QuerySimGiven.application_apply he
      have hjeq := apply_invC ((hv₁ _ (by simp) _ hj).sound hw)
      have hjeq₂ := apply_invC ((hv₂ _ (by simp) _ hj₂).sound hw)
      have hjj : j = i₂ := hjeq.trans hjeq₂.symm
      subst hjj
      refine ⟨rfl, rfl, ?_⟩
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact heq r hr
      · simp only [List.mem_singleton] at hr
        subst hr
        rw [hj, hj₂]
  | @row q p i r l k D m ts t rs rt hi hD hmm hm ht hf hp hq ihi =>
    intro M₂ i₂ r₂ _ hmade _ _
    subst hq
    obtain ⟨n, hn, -⟩ := hmade p l (k + 1) [] (by simp)
    rw [hreq] at hn
    cases hn

theorem instPin_accepting {w : Late.World} (hw : w.Sound) (hreq : ∀ k, w.ctx.req k = none) :
    InstPin w :=
  fun h₁ h₂ hq hv₁ hv₂ => instPin_noReq hw hreq h₁ h₂ hq hv₁ hv₂

/-! ## F1 in such a world -/

section General

variable {w : Late.World} {A : Annotations}

/-- Two memos whose reads are outcomes of the world read a path alike. -/
theorem pathRead_pinW (hP : InstPin w) {M₁ M₂ : Memo} {q : Key} {o o' : Outcome}
    {r r' : List Place} (h : PathRead w.ctx M₁ q o r) (h' : PathRead w.ctx M₂ q o' r')
    (hv₁ : ∀ x ∈ r, ∀ y, M₁ x = some y → Late.MayOut w x y)
    (hv₂ : ∀ x ∈ r', ∀ y, M₂ x = some y → Late.MayOut w x y) :
    o = o' ∧ r = r' ∧ M₁.EqOn M₂ r := by
  cases h with
  | inst hi hm =>
    cases h' with
    | inst hi' _ =>
      obtain ⟨rfl, rfl, hE⟩ := hP hi hi' hm hv₁ hv₂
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
      obtain ⟨rfl, rfl, hE⟩ := hP hi hi' hmp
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

/-- Two runs of one rule of a place with different outcomes, whose reads have F1: the merged run
has an outcome with a `present` source (`step_two`, for a world with `InstPin`). -/
theorem step_twoW (hP : InstPin w) {π : Place} (hth : ∀ x, π.expr.through? = some x →
    ∃ t ks, π.expr = .lookup t ks) {M₁ M₂ : Memo} {rs₁ rs₂ : List Place}
    {o₁ o₂ : Outcome} (h₁ : Step w.ctx M₁ π rs₁ o₁) (he : ¬ π.IsElement)
    (hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩)
    (hr₁ : ∀ r ∈ rs₁, ∀ o', M₁ r = some o' → Late.MayOut w r o')
    (hT₁ : ∀ r ∈ rs₁, Two w r)
    (h₂ : Step w.ctx M₂ π rs₂ o₂)
    (hr₂ : ∀ r ∈ rs₂, ∀ o', M₂ r = some o' → Late.MayOut w r o')
    (hne : o₁ ≠ o₂) : Late.MayBePresent w π := by
  let P : Place → Outcome := fun r =>
    if h : Late.MayBePresent w r then Classical.choose h else w.ctx.raise r.frame .present
  have hPs : ∀ r ∈ rs₁, r ∈ rs₂ → M₁ r ≠ M₂ r → Late.MayOut w r (P r) ∧ (P r).HasPresent := by
    intro r h1 h2 hd
    obtain ⟨a, ha⟩ := Step.defd h₁ r h1
    obtain ⟨b, hb⟩ := Step.defd h₂ r h2
    have hmp : Late.MayBePresent w r :=
      hT₁ r h1 a b (hr₁ r h1 a ha) (hr₂ r h2 b hb) (fun h => hd (by rw [ha, hb, h]))
    have hPr : P r = Classical.choose hmp := by simp [P, hmp]
    rw [hPr]
    exact Classical.choose_spec hmp
  have hPn : ∀ r ∈ rs₁, r ∈ rs₂ → M₁ r ≠ M₂ r → (P r).NoValue :=
    fun r h1 h2 hd => Lemma.Ir.QuerySimStepBasic.hasPresent_noValue (hPs r h1 h2 hd).2
  obtain ⟨rs₃, o₃, h₃⟩ := Step.merge hPn
    (fun q o o' r r' hq hq' hs hs' => pathRead_pinW hP hq hq'
      (fun x hx y hy => hr₁ x (hs x hx) y hy) (fun x hx y hy => hr₂ x (hs' x hx) y hy)) h₁ h₂
  have hv₃ : ∀ r ∈ rs₃, ∀ y, mergeMemo M₁ M₂ rs₁ rs₂ P r = some y → Late.MayOut w r y := by
    intro r _ y hy
    unfold mergeMemo at hy
    split_ifs at hy with hd h1 h2
    · cases hy
      exact (hPs r hd.1 hd.2.1 hd.2.2).1
    · exact hr₁ r h1 y hy
    · exact hr₂ r h2 y hy
  let M₁' : Memo := fun r => if r ∈ rs₁ then M₁ r else none
  let M₂' : Memo := fun r => if r ∈ rs₂ then M₂ r else none
  have h₁' : Step w.ctx M₁' π rs₁ o₁ := Step.congr h₁ (fun r hr => by simp [M₁', hr])
  have h₂' : Step w.ctx M₂' π rs₂ o₂ := Step.congr h₂ (fun r hr => by simp [M₂', hr])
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
      exact Ob.triv (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp) (hasPresent_not_allFinal hp)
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
      exact Ob.triv (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp) (hasPresent_not_allFinal hp)
    · have heq : M₁ r = M₂ r := by
        by_contra h
        exact hd ⟨h1, hr2, h⟩
      rw [ha, hb] at heq
      cases heq
      exact Ob.refl _
    · rw [ha] at hb
      cases hb
      exact Ob.refl _
  have hext : ∀ k v, w.ctx.req k = some v → w.ctx.req k = some v := fun _ _ h => h
  have hnew : NewKeysOk w.ctx w.ctx.req := fun _ h1 h2 => absurd h1 h2
  have ob₁ := Step.ob hR₁ hext hnew (fun _ _ _ _ h => h) h₃ h₁'
  have ob₂ := Step.ob hR₂ hext hnew (fun _ _ _ _ h => h) h₃ h₂'
  by_cases hA : o₃.AllFinal
  · exact absurd ((ob₁.2 hA).trans (ob₂.2 hA).symm) hne
  · have hp := hasPresent_of_not_allFinal hA
    exact ⟨o₃, Late.MayOut.step (Late.AStep.step h₃ he hc fun x hx _ =>
      Late.Short.none (Or.inr (hth x hx)) (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp)) hv₃, hp⟩

/-- Two rules of a place with different outcomes, whose reads have F1 (`pair`, for a world with
`InstPin`). -/
theorem pairW (T : w.Tops) (hP : InstPin w) {π : Place} {M₁ M₂ : Memo} {rs₁ rs₂ : List Place}
    {o₁ o₂ : Outcome} (hA₁ : Late.AStep w M₁ π rs₁ o₁)
    (hr₁ : ∀ r ∈ rs₁, ∀ o', M₁ r = some o' → Late.MayOut w r o') (hT₁ : ∀ r ∈ rs₁, Two w r)
    (hA₂ : Late.AStep w M₂ π rs₂ o₂)
    (hr₂ : ∀ r ∈ rs₂, ∀ o', M₂ r = some o' → Late.MayOut w r o') (hT₂ : ∀ r ∈ rs₂, Two w r)
    (hne : o₁ ≠ o₂) : Late.MayBePresent w π := by
  obtain ⟨Φ, x⟩ := π
  by_cases hp : ∃ e l ds ty, x = .project e l ds ty
  · obtain ⟨e, l, ds, ty, rfl⟩ := hp
    exact proj_two T (proj_view hA₁ hr₁ hT₁) (proj_view hA₂ hr₂ hT₂) hne
  by_cases hf : ∃ l, x = .first l
  · obtain ⟨l, rfl⟩ := hf
    exact first_two T (first_view hA₁ hr₁ hT₁) (first_view hA₂ hr₂ hT₂) hne
  by_cases hl : ∃ l, x = .last l
  · obtain ⟨l, rfl⟩ := hl
    exact last_two T (last_view hA₁ hr₁ hT₁) (last_view hA₂ hr₂ hT₂) hne
  by_cases hd : ∃ l cond, x = .find l cond
  · obtain ⟨l, cond, rfl⟩ := hd
    exact find_two (find_view hA₁ hr₁ hT₁) (find_view hA₂ hr₂ hT₂) hne
  by_cases hu : ∃ l, x = .unique l
  · obtain ⟨l, rfl⟩ := hu
    have hx : (Expr.unique l = .unique l ∧ false = false) ∨
        (Expr.unique l = .index l ∧ false = true) := Or.inl ⟨rfl, rfl⟩
    exact keys_two T hx (keys_view hA₁ hx hr₁ hT₁) (keys_view hA₂ hx hr₂ hT₂) hne
  by_cases hi : ∃ l, x = .index l
  · obtain ⟨l, rfl⟩ := hi
    have hx : (Expr.index l = .unique l ∧ true = false) ∨
        (Expr.index l = .index l ∧ true = true) := Or.inr ⟨rfl, rfl⟩
    exact keys_two T hx (keys_view hA₁ hx hr₁ hT₁) (keys_view hA₂ hx hr₂ hT₂) hne
  rcases aStep_plain hA₁ hp hf hl hd hu hi with h | ⟨hS₁, he, hc⟩
  · exact h
  rcases aStep_plain hA₂ hp hf hl hd hu hi with h | ⟨hS₂, -, -⟩
  · exact h
  have hth : ∀ y, x.through? = some y → ∃ t ks, x = .lookup t ks := by
    cases x <;> simp_all [Expr.through?]
  exact step_twoW hP hth hS₁ he hc hr₁ hT₁ hS₂ hr₂ hne

/-- F1 for every good place of a ranked world with `InstPin`, by induction on `μ`. -/
theorem two_goodW (T : w.Tops) (hR : Late.RankedWorld w A) (hP : InstPin w) :
    ∀ π, Late.GoodP w A π → Two w π := by
  intro π
  induction π using (InvImage.wf (μ w A) wellFounded_lt).induction with
  | _ π IH =>
    intro hg a b ha hb hab
    rcases classify T ha with hp | ⟨M₁, rs₁, hA₁, hr₁⟩
    · exact hp
    rcases classify T hb with hp | ⟨M₂, rs₂, hA₂, hr₂⟩
    · exact hp
    have hT₁ : ∀ r ∈ rs₁, Two w r := fun r hm =>
      have h := hR.step hg hA₁ hr₁ r hm
      IH r h.2 h.1
    have hT₂ : ∀ r ∈ rs₂, Two w r := fun r hm =>
      have h := hR.step hg hA₂ hr₂ r hm
      IH r h.2 h.1
    exact pairW T hP hA₁ hr₁ hT₁ hA₂ hr₂ hT₂ hab

end General

end QueryTwo

end QueryDepthW

/-! ## `pinned_unique` -/

open QueryDepthW QueryTwo Rank in
/-- Every good place of the widening world has F1. -/
theorem QueryDepthW.QueryTwo.two_good {c : Ctx} {A : Annotations} (hS : Setup c A)
    (Ch : Place → Prop) : ∀ π, Late.GoodP (Ctx.wideningCh c Ch).whole A π → Two (Ctx.wideningCh c Ch).whole π :=
  two_goodW (w := (Ctx.wideningCh c Ch).whole) (fun h => h.elim)
    (Late.ranked_whole (ranked_widening hS Ch)) (instPin_widening hS Ch)

open QueryDepthW QueryTwo in
/-- **L.1, `pinned_unique`**, in the world of the requests that widen an accepted request: a good
place that may have no `present` source has at most one outcome. -/
theorem pinned_unique {c : Ctx} {A : Annotations} (hS : Setup c A) {π : Place}
    (hg : GoodP (c.widening A) A π) (hnp : ¬ MayBePresent (c.widening A) π) {o o' : Outcome}
    (h : MayOut (c.widening A) π o) (h' : MayOut (c.widening A) π o') : o = o' := by
  by_contra hne
  exact hnp ((Late.mayBePresent_whole _).mp (two_good hS (chOf c A) π (Late.goodP_whole.mpr hg) o o'
    ((Late.mayOut_whole _).mpr h) ((Late.mayOut_whole _).mpr h') hne))

end Lemma.Ir
