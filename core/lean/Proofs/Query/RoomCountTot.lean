module
public import Proofs.Query.RoomCountMemo
public import Proofs.Steps.PinnedTyped
public import Proofs.BoundTotalsGen
public import Proofs.QueryFamilyBase

/-! Layer 9 of the room (route B), G14 for `query`, lc-run-10's item 2: **the memos of the totals
and the per-expression length rules of the places with one outcome** (the local fields of
`BoundProof.TotG`).

The bound counts the frames of a body from the elements of its list in a memo (`bodyFrames`), and
adds up the lengths of the values of an occurrence in a memo (`TotG`). In a world, both are read at
the lifted frames (`liftF`):

- `gMemo`: the memo of the frames, `liftMemo` at the good places (a place that changes is good,
  `chg`): the one thunk `.pending l Φ` of a list that changes, the one outcome of a list that does
  not.
- `tMemo`: the memo of the lengths, `gMemo` at the places that do not change and nothing at those
  that do. A body over a list that changes has one frame in `gMemo` and length `0` in `tMemo`, which
  the `+ S.card` of `TotG.body` holds (`body_gt`).

A good place that does not change may have no `present` source (`FamWorld.changes`) and has one
outcome (`FamWorld.pinned`), so `tMemo` holds that outcome (`tMemo_pinned`). Its value comes from a
run of its rule (`QueryTwo.classify`) that reads only values of good places that do not change
(`kept_run`, the construction of `TS.step_kept`: a read that may be `present` is given a `present`
outcome, the run still gives the value, or the place is `present`). So the length rule of each
expression holds in `tMemo` as in an answer (`BoundTotalsLocal`, `loc_*`), with the run's memo in
place of the answer's. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold Lemma.Ir.Ren
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.TS Lemma.Ir.QueryDepthW.QueryTwo
  Lemma.Ir.QueryDepthW.Family

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The memos -/

/-- **The memo of the frames**: `liftMemo` at the lift of a good place in a frame of `LiftSrc`. -/
noncomputable def gMemo (w : World) (A : Annotations) : Memo := fun π =>
  if h : ∃ Φ, LiftSrc w Φ ∧ liftF Φ = π.frame then
    if GoodP w A ⟨h.choose, π.expr⟩ then liftMemo w π else none
  else none

/-- **The memo of the lengths**: `gMemo` at the places that do not change. -/
noncomputable def tMemo (w : World) (A : Annotations) : Memo := fun π =>
  if h : ∃ Φ, LiftSrc w Φ ∧ liftF Φ = π.frame then
    if w.Changes ⟨h.choose, π.expr⟩ then none else gMemo w A π
  else none

theorem liftSrc_choose {Φ : Frame} (hΦ : LiftSrc w Φ) (h : ∃ Φ', LiftSrc w Φ' ∧ liftF Φ' = liftF Φ) :
    h.choose = Φ :=
  liftF_inj h.choose_spec.1.1 hΦ.1 h.choose_spec.1.2 hΦ.2 h.choose_spec.2

theorem gMemo_eq {Φ : Frame} (hΦ : LiftSrc w Φ) (x : Expr) :
    gMemo w A ⟨liftF Φ, x⟩ = if GoodP w A ⟨Φ, x⟩ then liftMemo w ⟨liftF Φ, x⟩ else none := by
  have h : ∃ Φ', LiftSrc w Φ' ∧ liftF Φ' = liftF Φ := ⟨Φ, hΦ, rfl⟩
  unfold gMemo
  rw [dite_eq_left_of_eq_true (eq_true h)]
  simp only [liftSrc_choose hΦ h]

theorem tMemo_eq {Φ : Frame} (hΦ : LiftSrc w Φ) (x : Expr) :
    tMemo w A ⟨liftF Φ, x⟩ = if w.Changes ⟨Φ, x⟩ then none else gMemo w A ⟨liftF Φ, x⟩ := by
  have h : ∃ Φ', LiftSrc w Φ' ∧ liftF Φ' = liftF Φ := ⟨Φ, hΦ, rfl⟩
  unfold tMemo
  rw [dite_eq_left_of_eq_true (eq_true h)]
  simp only [liftSrc_choose hΦ h]

theorem gMemo_none {π : Place} (h : ¬ ∃ Φ, LiftSrc w Φ ∧ liftF Φ = π.frame) : gMemo w A π = none := by
  unfold gMemo
  rw [dite_eq_right_of_eq_false (eq_false h)]

theorem tMemo_none {π : Place} (h : ¬ ∃ Φ, LiftSrc w Φ ∧ liftF Φ = π.frame) : tMemo w A π = none := by
  unfold tMemo
  rw [dite_eq_right_of_eq_false (eq_false h)]

/-- `tMemo` holds only what `gMemo` holds. -/
theorem tMemo_some {π : Place} {o : Outcome} (h : tMemo w A π = some o) : gMemo w A π = some o := by
  by_cases hs : ∃ Φ, LiftSrc w Φ ∧ liftF Φ = π.frame
  · obtain ⟨Φ, hΦ, hf⟩ := hs
    obtain ⟨π1, x⟩ := π
    simp only at hf
    subst hf
    rw [tMemo_eq hΦ] at h
    split at h
    · cases h
    · exact h
  · rw [tMemo_none hs] at h
    cases h

/-- What the worlds of a plan give of the places that may change: a good place that may be
`present` changes, and a place that changes is good and may be `present`. -/
structure ChWorld (w : World) (A : Annotations) (L : Limits) : Prop where
  fam : FamWorld w A L
  good : ∀ π, w.Changes π → GoodP w A π

theorem chWorld_widening {c : Ctx} (hS : Setup c A L) : ChWorld (c.widening A L) A L where
  fam := famW_widening hS
  good π hc := Fix.good_with (Fix.good_of_with
    (w := Ctx.wideningCh c A L (fun _ => False)) (((Fix.fix_exists hS) π).mp hc).1)

theorem chWorld_accepting {c : Ctx} (hS : Setup c A L) : ChWorld (c.accepting A L) A L where
  fam := famW_accepting hS
  good π hc := Fix.good_with (Fix.good_of_with
    (w := Ctx.acceptingCh c A L (fun _ => False)) (((Fix.fix_existsA hS) π).mp hc).1)

theorem ChWorld.fix (W : ChWorld w A L) : ∀ π, GoodP w A π → MayBePresent w π → w.Changes π :=
  fun _ hg hm => top_changes W.fam hg hm

theorem ChWorld.pinnedMemo (W : ChWorld w A L) : PinnedMemo w A :=
  pinnedMemo_of (fun _ hg hnp _ _ h h' => pinned W.fam hg hnp h h') W.fix

/-- **`tMemo` holds the one outcome of a good place that may be no `present`.** -/
theorem tMemo_pinned (W : ChWorld w A L) {Φ : Frame} (hΦ : LiftSrc w Φ) {x : Expr} {o : Outcome}
    (hg : GoodP w A ⟨Φ, x⟩) (hnp : ¬ MayBePresent w ⟨Φ, x⟩) (ho : MayOut w ⟨Φ, x⟩ o) :
    tMemo w A ⟨liftF Φ, x⟩ = some o := by
  have hnc : ¬ w.Changes ⟨Φ, x⟩ := fun hc => hnp (W.fam.changes _ hc)
  rw [tMemo_eq hΦ, ite_eq_right_of_eq_false _ _ (eq_false hnc), gMemo_eq hΦ,
    ite_eq_left_of_eq_true _ _ (eq_true hg)]
  exact W.pinnedMemo hΦ hg hnc ho

/-- **The frames of a body in `gMemo`**: at most the elements of its list in `tMemo`, and one more
per frame (the one thunk of a list that changes). -/
theorem body_gt (W : ChWorld w A L) (e l : Expr) (S : Finset Frame) :
    (bodyFrames (gMemo w A) e l S).card ≤ vsum (tMemo w A) S l + S.card := by
  refine (card_bodyFrames_le _ e l S).trans ?_
  unfold vsum
  rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun Φ' _ => ?_
  by_cases hs : ∃ Φ, LiftSrc w Φ ∧ liftF Φ = Φ'
  · obtain ⟨Φ, hΦ, rfl⟩ := hs
    rw [tMemo_eq hΦ]
    by_cases hc : w.Changes ⟨Φ, l⟩
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), gMemo_eq hΦ,
        ite_eq_left_of_eq_true _ _ (eq_true (W.good _ hc)), liftMemo_changes hΦ hc]
      simp [lenOf, Value.asList?]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      omega
  · rw [gMemo_none hs]
    simp [lenOf]

/-! ## A run of the rule of a place with one outcome -/

/-- **A run of the rule of a good place with no `present` source that gives a value reads only
values of good places with no `present` source** (the memo of `TS.step_kept`): the reads that may be
`present` are given a `present` outcome, and the run still gives the value, else the place would be
`present`. -/
theorem kept_run (W : ChWorld w A L) {π : Place} {v : Value} (hg : GoodP w A π)
    (hnp : ¬ MayBePresent w π) {M : Memo} {rs : List Place} (hs : Step w.ctx M π rs (.val v))
    (he : ¬ π.IsElement) (hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩)
    (hd : (Outcome.val v).DepthLE w.depthLimit)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') (hsp : ¬ Special w.ctx M π) :
    ∃ M' rs', Step w.ctx M' π rs' (.val v) ∧
      (∀ r y, M' r = some y → GoodP w A r ∧ MayOut w r y ∧ μ w A r < μ w A π) ∧
      (∀ r x, M' r = some (.val x) → ¬ MayBePresent w r) := by
  have hR := W.fam.ranked
  have hgr : ∀ r ∈ rs, GoodP w A r ∧ μ w A r < μ w A π :=
    hR.step hg (AStep.step hs he hc hd) hr
  let Q : Place → Value → Prop := fun r _ => ¬ MayBePresent w r
  let P : Place → Outcome := fun r =>
    if h : MayBePresent w r then Classical.choose h else w.ctx.raise r.frame .present
  have hPs : ∀ r, MayBePresent w r → MayOut w r (P r) ∧ (P r).HasPresent := by
    intro r hmp
    have hPr : P r = Classical.choose hmp := by simp [P, hmp]
    rw [hPr]
    exact Classical.choose_spec hmp
  let M' := keptMemo Q M rs P
  have hk : QueryTwo.Keeps M M' rs := by
    intro r hm
    by_cases h1 : ∃ v', M r = some (.val v') ∧ ¬ Q r v'
    · obtain ⟨v', hM, hn⟩ := h1
      have hmp : MayBePresent w r := not_not.mp hn
      have hval : M' r = some (P r) := by
        show keptMemo Q M rs P r = some (P r)
        unfold keptMemo
        split_ifs with h2
        · rfl
        · exact absurd ⟨hm, v', hM, hn⟩ h2
      exact Or.inr ⟨P r, hval, hasPresent_noValue (hPs r hmp).2⟩
    · left
      show keptMemo Q M rs P r = M r
      unfold keptMemo
      split_ifs with h2
      · exact absurd h2.2 h1
      · rfl
  obtain ⟨rs', o', h'⟩ := Step.keep hk hsp hs
  have hv' : ∀ r y, M' r = some y → GoodP w A r ∧ MayOut w r y ∧ μ w A r < μ w A π := by
    intro r y hy
    obtain ⟨hm, (⟨rfl, v', hM, hn⟩ | ⟨hM, -⟩)⟩ := keptMemo_cases hy
    · exact ⟨(hgr r hm).1, (hPs r (not_not.mp hn)).1, (hgr r hm).2⟩
    · exact ⟨(hgr r hm).1, hr r hm y hM, (hgr r hm).2⟩
  have hq : ∀ r x, M' r = some (.val x) → ¬ MayBePresent w r := by
    intro r x hx
    obtain ⟨hm, (⟨hP, v', hM, hn⟩ | ⟨hM, hall⟩)⟩ := keptMemo_cases hx
    · exact absurd hP.symm (fun h => hasPresent_noValue (hPs r (not_not.mp hn)).2 x h)
    · exact hall x hM
  let Mr : Memo := fun r => if r ∈ rs then M r else none
  have hsr : Step w.ctx Mr π rs (.val v) := Step.congr hs (fun r hr' => by simp [Mr, hr'])
  have hRel : M'.Rel Mr := by
    intro r a b ha hb
    obtain ⟨hm, (⟨rfl, v', hM, hn⟩ | ⟨hM, -⟩)⟩ := keptMemo_cases ha
    · have hp := (hPs r (not_not.mp hn)).2
      exact Ob.triv (hasPresent_noValue hp) (hasPresent_not_allFinal hp)
    · simp only [Mr, hm, ↓reduceIte] at hb
      rw [hM] at hb
      cases hb
      exact Ob.refl _
  have hext : ∀ k x, w.ctx.req k = some x → w.ctx.req k = some x := fun _ _ h => h
  have hnew : NewKeysOk w.ctx w.ctx.req := fun _ h1 h2 => absurd h1 h2
  have ob := Step.ob hRel hext hnew (fun _ _ _ _ h => h) h' hsr
  by_cases hAF : o'.AllFinal
  · have ho' : o' = .val v := (ob.2 hAF).symm
    subst ho'
    exact ⟨M', rs', h', hv', hq⟩
  · have hp := hasPresent_of_not_allFinal hAF
    exact absurd ⟨o', MayOut.step (AStep.step h' he hc (hasPresent_depth hp _))
      (fun r _ y hy => (hv' r y hy).2.1), hp⟩ hnp

/-! ## The values of the memo of the lengths -/

/-- **What `tMemo` holds**: the one outcome of a good place with no `present` source, at its lift. -/
theorem tMemo_cases (W : ChWorld w A L) {π : Place} {o : Outcome} (h : tMemo w A π = some o) :
    ∃ Φ, LiftSrc w Φ ∧ π.frame = liftF Φ ∧ GoodP w A ⟨Φ, π.expr⟩ ∧
      ¬ MayBePresent w ⟨Φ, π.expr⟩ ∧ MayOut w ⟨Φ, π.expr⟩ o := by
  by_cases hs : ∃ Φ, LiftSrc w Φ ∧ liftF Φ = π.frame
  · obtain ⟨Φ, hΦ, hf⟩ := hs
    obtain ⟨π1, x⟩ := π
    simp only at hf
    subst hf
    rw [tMemo_eq hΦ] at h
    by_cases hc : w.Changes ⟨Φ, x⟩
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
      cases h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), gMemo_eq hΦ] at h
      by_cases hg : GoodP w A ⟨Φ, x⟩
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hg), liftMemo_eq hΦ,
          ite_eq_right_of_eq_false _ _ (eq_false hc)] at h
        split at h
        · rename_i hex
          cases h
          exact ⟨Φ, hΦ, rfl, hg, fun hm => hc (W.fix _ hg hm), hex.choose_spec⟩
        · cases h
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hg)] at h
        cases h
  · rw [tMemo_none hs] at h
    cases h

/-- A run of a rule whose reads are good places, with their outcomes, and whose values are of
places with no `present` source (`kept_run`). -/
def RunOK (w : World) (A : Annotations) (M : Memo) : Prop :=
  (∀ r y, M r = some y → GoodP w A r ∧ MayOut w r y) ∧
    (∀ r x, M r = some (.val x) → ¬ MayBePresent w r)

/-- **A read of such a run has at most the length `tMemo` holds at its lift.** -/
theorem lenOf_run (W : ChWorld w A L) {M : Memo} (hR : RunOK w A M) {Φ : Frame} (hΦ : LiftSrc w Φ)
    (x : Expr) : lenOf (M ⟨Φ, x⟩) ≤ lenOf (tMemo w A ⟨liftF Φ, x⟩) := by
  rcases hM : M ⟨Φ, x⟩ with _ | o
  · simp [lenOf]
  · cases o with
    | violation S hS => simp [lenOf]
    | val y =>
      have h1 := hR.1 _ _ hM
      rw [tMemo_pinned W hΦ h1.1 (hR.2 _ _ hM) h1.2]

theorem len_run (W : ChWorld w A L) {M : Memo} (hR : RunOK w A M) {Φ : Frame} (hΦ : LiftSrc w Φ)
    {x : Expr} {y : Value} {ys : List Thunk} (hM : M ⟨Φ, x⟩ = some (.val y))
    (hy : y.asList? = some ys) : ys.length ≤ lenOf (tMemo w A ⟨liftF Φ, x⟩) := by
  have := lenOf_run W hR hΦ x
  rwa [hM, lenOf_asList hy] at this

theorem not_special {c : Ctx} {M : Memo} {π : Place} (h1 : ∀ es, π.expr ≠ .and es)
    (h2 : ∀ es, π.expr ≠ .or es) (h3 : ∀ l b, π.expr ≠ .any l b) (h4 : ∀ l b, π.expr ≠ .all l b)
    (h5 : ∀ l fb, π.expr ≠ .given l fb) : ¬ Special c M π := by
  rintro (⟨es, h | h⟩ | ⟨l, b, v, h | h, -⟩ | ⟨l, fb, rv, h, -⟩)
  · exact h1 es h
  · exact h2 es h
  · exact h3 l b h
  · exact h4 l b h
  · exact h5 l fb h

/-- **A value that `tMemo` holds** at the lift of a place is one a rule of the world gives the place
from outcomes of its reads. -/
theorem tMemo_val (W : ChWorld w A L) {Φ' : Frame} {x : Expr} {v : Value}
    (h : tMemo w A ⟨Φ', x⟩ = some (.val v)) :
    ∃ Φ, LiftSrc w Φ ∧ Φ' = liftF Φ ∧ GoodP w A ⟨Φ, x⟩ ∧ ¬ MayBePresent w ⟨Φ, x⟩ ∧
      ∃ M rs, AStep w M ⟨Φ, x⟩ rs (.val v) ∧ ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o' := by
  obtain ⟨Φ, hΦ, hf, hg, hnp, ho⟩ := tMemo_cases W h
  refine ⟨Φ, hΦ, hf, hg, hnp, ?_⟩
  rcases classify ho with hp | hA
  · exact absurd hp hnp
  · exact hA

/-- **A run of the rule of a good place with no `present` source that gives a value**, from one
whose reads are `RunOK` (`kept_run`). -/
theorem step_run (W : ChWorld w A L) {π : Place} {v : Value} (hg : GoodP w A π)
    (hnp : ¬ MayBePresent w π) {M : Memo} {rs : List Place} (hs : Step w.ctx M π rs (.val v))
    (he : ¬ π.IsElement) (hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩)
    (hd : (Outcome.val v).DepthLE w.depthLimit)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') (hsp : ¬ Special w.ctx M π) :
    ∃ M' rs', Step w.ctx M' π rs' (.val v) ∧ RunOK w A M' := by
  obtain ⟨M', rs', h', hv', hq⟩ := kept_run W hg hnp hs he hc hd hr hsp
  exact ⟨M', rs', h', fun r y hy => ⟨(hv' r y hy).1, (hv' r y hy).2.1⟩, hq⟩

/-! ## The length rules of the expressions -/

/-- The frame of a member of the instance of a frame of `LiftSrc` is of `LiftSrc`. -/
theorem liftSrc_frame {Φ : Frame} (hΦ : LiftSrc w Φ) (l : Nat) : LiftSrc w (Φ.instance.frame l) :=
  ⟨hΦ.1.instance'.frame l, fun k t op h => by simp [Instance.frame, Frame.bound] at h⟩

theorem tot_append (W : ChWorld w A L) (Φ' : Frame) (x y : Expr) :
    lenOf (tMemo w A ⟨Φ', .append x y⟩) ≤
      lenOf (tMemo w A ⟨Φ', x⟩) + lenOf (tMemo w A ⟨Φ', y⟩) := by
  rcases hm : tMemo w A ⟨Φ', .append x y⟩ with _ | o
  · simp [lenOf]
  cases o with
  | violation S hS => simp [lenOf]
  | val v =>
  obtain ⟨Φ, hΦ, rfl, hg, hnp, M, rs, hA, hr⟩ := tMemo_val W hm
  cases hA with
  | step hs he hc hd =>
    obtain ⟨M', rs', h', hR⟩ := step_run W hg hnp hs he hc hd hr
      (not_special (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h))
    cases h' with
    | append h ho =>
      obtain ⟨o₁, o₂, rfl, h1, h2⟩ := gets_two h
      obtain ⟨vs, hvs, hf⟩ := strict_val ho
      match vs, hvs with
      | [v₁, v₂], hvs =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        simp only [appendOut, Option.bind_eq_some_iff, Option.map_eq_some_iff,
          Outcome.val.injEq] at hf
        obtain ⟨xs, hxs, ys, hys, rfl⟩ := hf
        have a1 := len_run W hR hΦ h1 hxs
        have a2 := len_run W hR hΦ h2 hys
        simp only [lenOf_asList (v := .list (xs ++ ys)) (ts := xs ++ ys) rfl, List.length_append]
        omega
      | [], hvs => simp at hvs
      | [_], hvs => simp at hvs
      | _ :: _ :: _ :: _, hvs => simp at hvs
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

theorem tot_map (W : ChWorld w A L) (Φ' : Frame) (l b : Expr) :
    lenOf (tMemo w A ⟨Φ', .map l b⟩) ≤ lenOf (tMemo w A ⟨Φ', l⟩) := by
  rcases hm : tMemo w A ⟨Φ', .map l b⟩ with _ | o
  · simp [lenOf]
  cases o with
  | violation S hS => simp [lenOf]
  | val v =>
  obtain ⟨Φ, hΦ, rfl, hg, hnp, M, rs, hA, hr⟩ := tMemo_val W hm
  cases hA with
  | step hs he hc hd =>
    obtain ⟨M', rs', h', hR⟩ := step_run W hg hnp hs he hc hd hr
      (not_special (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h))
    cases h' with
    | map hl hv =>
      have := len_run W hR hΦ hl hv
      simpa [lenOf_asList (v := .list _) (ts := _) rfl] using this
    | mapNone hl hn => exact absurd rfl (hn v)
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

theorem tot_filter (W : ChWorld w A L) (Φ' : Frame) (l b : Expr) :
    lenOf (tMemo w A ⟨Φ', .filter l b⟩) ≤ lenOf (tMemo w A ⟨Φ', l⟩) := by
  rcases hm : tMemo w A ⟨Φ', .filter l b⟩ with _ | o
  · simp [lenOf]
  cases o with
  | violation S hS => simp [lenOf]
  | val v =>
  obtain ⟨Φ, hΦ, rfl, hg, hnp, M, rs, hA, hr⟩ := tMemo_val W hm
  cases hA with
  | step hs he hc hd =>
    obtain ⟨M', rs', h', hR⟩ := step_run W hg hnp hs he hc hd hr
      (not_special (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h))
    cases h' with
    | @filter _ _ _ ts os _ v0 hl hv h ho =>
      obtain ⟨vs, -, hf⟩ := strict_val ho
      simp only [Option.some.injEq, Outcome.val.injEq] at hf
      subst hf
      have := len_run W hR hΦ hl hv
      have h2 := keep_length_le ts vs
      simp only [lenOf_asList (v := .list _) (ts := _) rfl]
      omega
    | filterNone hl hn => exact absurd rfl (hn v)
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

theorem tot_sort (W : ChWorld w A L) (Φ' : Frame) (l b : Expr) (dir : Direction) :
    lenOf (tMemo w A ⟨Φ', .sort l b dir⟩) ≤ lenOf (tMemo w A ⟨Φ', l⟩) := by
  rcases hm : tMemo w A ⟨Φ', .sort l b dir⟩ with _ | o
  · simp [lenOf]
  cases o with
  | violation S hS => simp [lenOf]
  | val v =>
  obtain ⟨Φ, hΦ, rfl, hg, hnp, M, rs, hA, hr⟩ := tMemo_val W hm
  cases hA with
  | step hs he hc hd =>
    obtain ⟨M', rs', h', hR⟩ := step_run W hg hnp hs he hc hd hr
      (not_special (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h))
    cases h' with
    | @sort _ _ _ _ ts os _ v0 hl hv h ho =>
      obtain ⟨vs, -, hf⟩ := strict_val ho
      simp only [Option.some.injEq, Outcome.val.injEq] at hf
      subst hf
      have := len_run W hR hΦ hl hv
      have h2 := sortThunks_length_le (dir == .desc) ts vs
      simp only [lenOf_asList (v := .list _) (ts := _) rfl]
      omega
    | sortNone hl hn => exact absurd rfl (hn v)
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

theorem tot_top (W : ChWorld w A L) (Φ' : Frame) (l n : Expr) :
    lenOf (tMemo w A ⟨Φ', .top l n⟩) ≤ lenOf (tMemo w A ⟨Φ', l⟩) := by
  rcases hm : tMemo w A ⟨Φ', .top l n⟩ with _ | o
  · simp [lenOf]
  cases o with
  | violation S hS => simp [lenOf]
  | val v =>
  obtain ⟨Φ, hΦ, rfl, hg, hnp, M, rs, hA, hr⟩ := tMemo_val W hm
  cases hA with
  | step hs he hc hd =>
    obtain ⟨M', rs', h', hR⟩ := step_run W hg hnp hs he hc hd hr
      (not_special (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h))
    cases h' with
    | top h ho =>
      obtain ⟨o₁, o₂, rfl, h1, h2⟩ := gets_two h
      obtain ⟨vs, hvs, hf⟩ := strict_val ho
      match vs, hvs with
      | [v₁, v₂], hvs =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        cases v₂ <;> simp only [topOut, reduceCtorEq] at hf
        rename_i q
        simp only [Option.map_eq_some_iff] at hf
        obtain ⟨ts, hts, hw⟩ := hf
        split at hw
        · simp only [Outcome.val.injEq] at hw
          subst hw
          have := len_run W hR hΦ h1 hts
          simp only [lenOf_asList (v := .list _) (ts := _) rfl, List.length_take]
          omega
        · simp [Ctx.raise] at hw
      | [], hvs => simp at hvs
      | [_], hvs => simp at hvs
      | _ :: _ :: _ :: _, hvs => simp at hvs
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

/-- `keys_parse` for the keys of the world: the rows of a list of instances with their keys are as
many as the elements. -/
theorem keysW_parse : ∀ (ts : List Thunk) {rs : List Place} {os : List Outcome}, KeysW w ts rs os →
    ∀ vs : List Value, os = vs.map Outcome.val → ∀ fuel, vs.length ≤ fuel →
      ∃ rows, w.ctx.prog.parseRows fuel vs = some rows ∧ rows.length = ts.length
  | [], _, _, h, vs, hvs, fuel, _ => by
    cases h
    have : vs = [] := by
      cases vs with
      | nil => rfl
      | cons _ _ => simp at hvs
    subst this
    cases fuel <;> exact ⟨[], rfl, rfl⟩
  | t :: rest, _, _, h, vs, hvs, fuel, hfuel => by
    cases h with
    | @cons _ _ j ps _ oks os hf hp hl hk hr =>
      cases vs with
      | nil => simp at hvs
      | cons v0 vs0 =>
        simp only [List.map_cons, List.cons.injEq] at hvs
        obtain ⟨h0, h1⟩ := hvs
        have hv0 : v0 = .inst j := by cases h0; rfl
        subst hv0
        obtain ⟨a, b, rfl, ha, hb⟩ := List.map_eq_append_iff.mp h1.symm
        have hlen : w.ctx.prog.keyLen j.definition = some a.length := by
          rw [keyPlaces_length hp, ← hl, ← ha]
          simp
        obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
        have hfb : b.length ≤ f' := by simp at hfuel; omega
        obtain ⟨rows, hrows, hlr⟩ := keysW_parse rest hr b hb.symm f' hfb
        refine ⟨(j, (a ++ b).take a.length) :: rows, ?_, by simp [hlr]⟩
        have hnlt : ¬ ((a ++ b).length < a.length) := by
          simp only [List.length_append]; omega
        simp only [Program.parseRows, hlen, Option.bind_some, hnlt, ↓reduceIte]
        rw [List.drop_left' rfl, hrows]
        rfl
    | none hf hn hr =>
      cases vs with
      | nil => simp at hvs
      | cons v0 vs0 =>
        simp only [List.map_cons, List.cons.injEq] at hvs
        exact absurd hvs.1 (hn v0)

/-- The length of a value of `keyedOut` over parsed rows: at most the rows. -/
theorem keyed_len {c : Ctx} {Φ : Frame} {b : Bool} {vs : List Value} {v : Value} {n : Nat}
    (hf : keyedOut c Φ b vs = some (.val v))
    (hrows : ∃ rows, c.prog.parseRows vs.length vs = some rows ∧ rows.length = n) :
    lenOf (some (.val v)) ≤ n := by
  obtain ⟨rows, hrows, hlr⟩ := hrows
  unfold keyedOut at hf
  rw [hrows] at hf
  simp only [Option.bind_some] at hf
  split at hf
  · unfold Ctx.raiseAll violationOf at hf
    split at hf <;> simp at hf
  · split at hf
    · split at hf <;>
        (simp only [Option.some.injEq, Outcome.val.injEq] at hf; subst hf
         simp [lenOf, Value.asList?, hlr])
    · simp only [Option.some.injEq, Outcome.val.injEq] at hf
      subst hf
      cases b <;> simp [lenOf, Value.asList?]

theorem tot_index (W : ChWorld w A L) (Φ' : Frame) (l : Expr) :
    lenOf (tMemo w A ⟨Φ', .index l⟩) ≤ lenOf (tMemo w A ⟨Φ', l⟩) := by
  rcases hm : tMemo w A ⟨Φ', .index l⟩ with _ | o
  · simp [lenOf]
  cases o with
  | violation S hS => simp [lenOf]
  | val v =>
  obtain ⟨Φ, hΦ, rfl, hg, hnp, M, rs, hA, hr⟩ := tMemo_val W hm
  have hA0 := hA
  cases hA with
  | step hs he hc hd =>
    obtain ⟨M', rs', h', hR⟩ := step_run W hg hnp hs he hc hd hr
      (not_special (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h))
    cases h' with
    | @index _ _ ts _ os _ v0 hl hv h ho =>
      obtain ⟨vs, hvs, hf⟩ := strict_val ho
      have hlen := len_run W hR hΦ hl hv
      have := keyed_len hf (keys_parse h vs hvs vs.length (le_refl _))
      omega
    | indexNone hl hn => exact absurd rfl (hn v)
  | keys hx hl hv h ho =>
    rcases hx with ⟨h1, -⟩ | ⟨h1, hb⟩
    · cases h1
    cases h1
    subst hb
    have hgl := (W.fam.ranked.operand hg (Or.inr (Or.inr (Or.inr rfl)))).1
    have hnl : ¬ MayBePresent w ⟨Φ, l⟩ := fun hp =>
      hnp ((family_unobserved W.fam).keys Φ _ l (Or.inr rfl) hp _ _ _ hA0 hr).1
    rw [tMemo_pinned W hΦ hgl hnl hl, lenOf_asList hv]
    obtain ⟨vs, hvs, hf⟩ := strict_val ho
    exact keyed_len hf (keysW_parse _ h vs hvs vs.length (le_refl _))

theorem tot_choose (W : ChWorld w A L) (Φ' : Frame) (d : Expr) (bs : List (Expr × Expr)) (ty : Ty) :
    lenOf (tMemo w A ⟨Φ', .choose d bs ty⟩) ≤
      lenOf (tMemo w A ⟨Φ', d⟩) + (bs.map fun b => lenOf (tMemo w A ⟨Φ', b.2⟩)).sum := by
  rcases hm : tMemo w A ⟨Φ', .choose d bs ty⟩ with _ | o
  · simp [lenOf]
  cases o with
  | violation S hS => simp [lenOf]
  | val v =>
  obtain ⟨Φ, hΦ, rfl, hg, hnp, M, rs, hA, hr⟩ := tMemo_val W hm
  cases hA with
  | step hs he hc hd =>
    obtain ⟨M', rs', h', hR⟩ := step_run W hg hnp hs he hc hd hr
      (not_special (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h))
    cases h' with
    | choose h =>
      have h1 := chooses_len h
      rw [List.map_reverse, List.sum_reverse] at h1
      refine h1.trans (Nat.add_le_add (lenOf_run W hR hΦ _) ?_)
      exact list_sum_le _ _ _ fun b _ => lenOf_run W hR hΦ _
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

theorem tot_member (W : ChWorld w A L) (Φ' : Frame) (l : Nat) (D : Definition) (m : MemberDecl)
    (hD : w.ctx.prog.definitions[Φ'.instance.definition]? = some D) (hml : D.member l = some m) :
    lenOf (tMemo w A ⟨Φ', .name l⟩) ≤ lenOf (tMemo w A ⟨Φ'.instance.frame l, m.expr⟩) := by
  rcases hm : tMemo w A ⟨Φ', .name l⟩ with _ | o
  · simp [lenOf]
  cases o with
  | violation S hS => simp [lenOf]
  | val v =>
  obtain ⟨Φ, hΦ, rfl, hg, hnp, M, rs, hA, hr⟩ := tMemo_val W hm
  cases hA with
  | step hs he hc hd =>
    obtain ⟨M', rs', h', hR⟩ := step_run W hg hnp hs he hc hd hr
      (not_special (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h))
    cases h' with
    | «name» hD' hm' h =>
      rw [liftF_instance] at hD
      rw [hD] at hD'
      cases hD'
      rw [hml] at hm'
      cases hm'
      have := lenOf_run W hR (liftSrc_frame hΦ l) m.expr
      rw [h, liftF_frame] at this
      rwa [liftF_instance]
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

theorem tot_memberNone (W : ChWorld w A L) (Φ' : Frame) (l : Nat) (D : Definition)
    (hD : w.ctx.prog.definitions[Φ'.instance.definition]? = some D) (hml : D.member l = none) :
    lenOf (tMemo w A ⟨Φ', .name l⟩) = 0 := by
  rcases hm : tMemo w A ⟨Φ', .name l⟩ with _ | o
  · rfl
  cases o with
  | violation S hS => rfl
  | val v =>
  obtain ⟨Φ, hΦ, rfl, hg, hnp, M, rs, hA, hr⟩ := tMemo_val W hm
  cases hA with
  | step hs he hc hd =>
    cases hs with
    | «name» hD' hm' h =>
      rw [liftF_instance] at hD
      rw [hD] at hD'
      cases hD'
      rw [hml] at hm'
      cases hm'
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

/-- The elements of the value of a thunk, its place read at its lift in `tMemo`. -/
noncomputable def lenThunkW (w : World) (A : Annotations) : Thunk → Nat
  | .ready v => lenOf (some (.val v))
  | .pending e Ψ => lenOf (tMemo w A ⟨liftF Ψ, e⟩)

/-- **The lengths of the arguments** (`aLen` of `TotG`): the elements of the argument that binds a
member of an instance, none if no argument does. -/
noncomputable def aLenW (w : World) (A : Annotations) (i : Instance) (l : Nat) : Nat :=
  match i.argument l with
  | some t => lenThunkW w A t
  | none => 0

theorem raise_ne_val {c : Ctx} {Φ : Frame} {r : Requirement} {v : Value} :
    Outcome.val v ≠ c.raise Φ r := by
  simp [Ctx.raise]

theorem tot_given (W : ChWorld w A L) (Φ' : Frame) (l : Nat) (fb : Option Expr) (T : Ty)
    (hT : w.ctx.prog.memberTy Φ'.instance.definition l = some T) (hseq : T.IsSeq) :
    lenOf (tMemo w A ⟨Φ', .given l fb⟩) ≤
      aLenW w A Φ'.instance l + fbLen (tMemo w A) Φ' fb + suppLen w.ctx Φ'.instance l := by
  rcases hm : tMemo w A ⟨Φ', .given l fb⟩ with _ | o
  · simp [lenOf]
  cases o with
  | violation S hS => simp [lenOf]
  | val v =>
  obtain ⟨Φ, hΦ, rfl, hg, hnp, M, rs, hA, hr⟩ := tMemo_val W hm
  rw [liftF_instance] at hT ⊢
  have hsupp : ∀ {D : Definition} {m : MemberDecl} {rv : ReqVal} {rr : List Place} {M0 : Memo},
      w.ctx.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m →
      w.ctx.req (Φ.instance.path ++ [.label l]) = some rv →
      ReadsSup w.ctx M0 Φ Φ.instance l m.ty m.ty rv rr (.val v) →
      lenOf (some (.val v)) ≤ suppLen w.ctx Φ.instance l := by
    intro D m rv rr M0 hD hm' hr' h
    have hTm : T = m.ty := by
      unfold Program.memberTy at hT
      rw [hD] at hT
      simp only [Option.bind_some, hm', Option.map_some, Option.some.injEq] at hT
      exact hT.symm
    have := readsSup_len h (hTm ▸ hseq)
    have h2 : suppLen w.ctx Φ.instance l = rv.weight := by
      unfold suppLen; rw [hr']; rfl
    omega
  cases hA with
  | step hs he hc hd =>
    by_cases hsp : Special w.ctx M ⟨Φ, .given l fb⟩
    · obtain (⟨es, h | h⟩ | ⟨l', b', v', h | h, -⟩ | ⟨l', fb', rv, h, hb, hreq⟩) := hsp <;>
        cases h
      generalize hov : Outcome.val v = o at hs
      cases hs with
      | givenBound hb' _ => simp only at hb; rw [hb] at hb'; cases hb'
      | givenSupplied _ hD hm' hr' h =>
        subst hov
        have := hsupp hD hm' hr' h
        omega
      | givenFallback _ hr' _ => simp only at hreq; rw [hreq] at hr'; cases hr'
      | givenPresent _ hr' => simp only at hreq; rw [hreq] at hr'; cases hr'
    · obtain ⟨M', rs', h', hR⟩ := step_run W hg hnp hs he hc hd hr hsp
      generalize hov : Outcome.val v = o at h'
      cases h' with
      | givenBound hb h =>
        have h1 : lenOf (some o) ≤ aLenW w A Φ.instance l := by
          unfold aLenW
          rw [hb]
          cases h with
          | ready => simp [lenThunkW]
          | @pending e Ψ _ h =>
            simp only [lenThunkW]
            have hLt := HoldI.argument hΦ.1.instance' hb
            cases hLt with
            | pending hL =>
              have hz := zeroCh_of_legit W.fix (OutcomeChain.goodP_frame (hR.1 _ _ h).1) hL
              have := lenOf_run W hR ⟨hL, hz⟩ e
              rwa [h] at this
        subst hov
        omega
      | givenSupplied _ hD hm' hr' h =>
        subst hov
        have := hsupp hD hm' hr' h
        omega
      | @givenFallback _ _ e _ hb hr' h =>
        subst hov
        have := lenOf_run W hR hΦ e
        rw [h] at this
        simp only [fbLen]
        omega
      | givenPresent _ _ => exact absurd hov raise_ne_val
  | supplied hb hD hm hs _ =>
    exact absurd (present_of fun _ hv => MayOut.opened hb hD hm hs hv) hnp
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

/-! ## The binders and the cover with `gMemo`

The places of the binder lists of a frame of the world are good: a list that changes is good
(`ChWorld.good`), and a binder at a position other than `0` is over a good list (`Pin`). So
`gMemo` binds them as `liftMemo` does (`bindsIn_lift`), and the cover holds with the memo of the
totals. -/

/-- At a good place, `gMemo` is `liftMemo`. -/
theorem gMemo_good {Φ : Frame} (hΦ : LiftSrc w Φ) {x : Expr} (hg : GoodP w A ⟨Φ, x⟩) :
    gMemo w A ⟨liftF Φ, x⟩ = liftMemo w ⟨liftF Φ, x⟩ := by
  rw [gMemo_eq hΦ, ite_eq_left_of_eq_true _ _ (eq_true hg)]

theorem bindsIn_g (W : ChWorld w A L) (i : Instance) (ow : Option Nat) :
    ∀ bs : List ((Thunk × Nat) × Expr), HoldF (Legit w) (.mk i bs ow) → ZeroCh w (.mk i bs ow) →
      (∀ (k : Nat) (b : (Thunk × Nat) × Expr), bs[k]? = some b →
        (Pin w A).bind (outside i bs ow k) b.2 b.1.1 b.1.2) →
      BindsIn (gMemo w A) i ow bs
  | [], _, _, _ => trivial
  | ((t, j), op) :: bs, hL, hz, hP => by
    have hLt := holdF_tail hL
    have hzt := zeroCh_tail hz
    refine ⟨bindsIn_g W i ow bs hLt hzt fun k b hk => hP (k + 1) b hk, ?_⟩
    have hsrc : LiftSrc w (.mk i bs ow) := ⟨hLt, hzt⟩
    obtain ⟨l, b, hb, h⟩ := holdF_head hL
    rcases h with ⟨rfl, rfl, -⟩ | ⟨j', rfl, hnc, v, ts, hm, hv, ht⟩
    · obtain ⟨l', b', hb', hch⟩ := hz 0 _ op rfl
      rw [hb] at hb'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      exact ⟨l, b, .list [.pending l (.mk i bs ow)], [.pending l (.mk i bs ow)], hb,
        (gMemo_good hsrc (W.good _ hch)).trans (liftMemo_changes hsrc hch), rfl, by simp⟩
    · rcases hP 0 _ rfl with h0 | ⟨l', b', hb', hg⟩
      · simp at h0
      · rw [hb] at hb'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        exact ⟨l, b, v, ts, hb, (gMemo_good hsrc hg).trans (W.pinnedMemo hsrc hg hnc hm), hv,
          by simpa using ht⟩

/-- **The cover with `gMemo`** (`lift_cover` with the memo of the totals). -/
theorem lift_cover_g (hsh : Shaped w.ctx.prog A) (W : ChWorld w A L) (N : Nat)
    (I : Nat → Finset Instance) {π : Place} (hg : GoodP w A π) (hL : HoldF (Legit w) π.frame)
    (hz : ZeroCh w π.frame) (hP : HoldF (Pin w A) π.frame)
    (hI : π.frame.instance ∈ I π.frame.instance.definition) :
    liftP π ∈ BoundProof.rootPlaces w.ctx.prog A N (gMemo w A) I ∨
      liftP π ∈ sizeOfPlaces w.ctx.prog I := by
  obtain ⟨⟨i, bs, ow⟩, x⟩ := π
  cases hg with
  | mk ht _ =>
    obtain ⟨r, l, d, Γ, ns, ops, a, hd, hocc, -, -⟩ := ht
    have hid : i.definition = d := hd.symm
    have hi : i ∈ I d := hid ▸ hI
    exact cover_occR (I := I) (N := N) (M := gMemo w A) hsh hocc i bs hi hid rfl
      (bindsIn_g W i ow bs hL hz hP.binds)

/-- **`canon_widening_rep` with the memo of the totals**: as `canon_widening_rep`, with the nodes
of `gMemo` (the memo `TotG` bounds) at most their frames. -/
theorem canon_widening_g {c : Ctx} {es : List Entry} {e : Entry} {rec : Place → ARec → Prop}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hch : ClassChoice (c.widening A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a) (I : Nat → Finset Instance)
    (hI : ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      (I d).card ≤ c.prog.framesOf A L.rows d)
    (hn : ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      ∀ ro ∈ D.rootsOf A d, ∀ n ∈ rootNodes (gMemo (c.widening A L) A) (I d)
        (c.prog.framesOf A L.rows d) ro, n.2.2.2.2.card ≤ n.2.1)
    (hIX : ∀ π ∈ KCanon .query (c.widening A L) ch e.place rec,
      π.frame.instance ∈ I π.frame.instance.definition) :
    FinLe (KCanon .query (c.widening A L) ch e.place rec) (Dc c.prog A L.rows) := by
  have E := env_widening hS
  have hg0 := answer_good_widening hS (chOf c A L) hT e he
  have hrecL : ∀ σ a, GoodP (c.widening A L) A σ → HoldF (Legit (c.widening A L)) σ.frame →
      rec σ a → ∀ π ∈ a.reads ++ a.families, GoodP (c.widening A L) A π ∧
        HoldF (Legit (c.widening A L)) π.frame :=
    fun σ a hg hF ha => rep_hold worldCheck_legit E.ranked hg hF (hrep σ a ha)
  have hrecP : ∀ σ a, GoodP (c.widening A L) A σ → HoldF (Pin (c.widening A L) A) σ.frame →
      rec σ a → ∀ π ∈ a.reads ++ a.families, GoodP (c.widening A L) A π ∧
        HoldF (Pin (c.widening A L) A) π.frame :=
    fun σ a hg hF ha => rep_hold worldCheck_pin E.ranked hg hF (hrep σ a ha)
  refine canon_widening hS hT he hch hrecL (gMemo (c.widening A L) A) I hI hn ?_
  intro π hπ
  have hL := ids_legit E hch hrecL hg0 (entry_legit_widening hS hT he) hπ.1
  have hP := ids_hold E (keeps_pin E) hch hrecP hg0 (entry_pin_widening hS hT he) hπ.1
  exact lift_cover_g hS.planned.haccepted.hshaped (chWorld_widening hS) L.rows I hL.1 hL.2
    (zeroCh_of_legit (changes_widening hS) (OutcomeChain.goodP_frame hL.1) hL.2) hP.2
    (hIX π hπ)

/-! ## `TotG` for a world, the fields of the instances given

Every local field of `TotG` holds for `gMemo` and `tMemo` of a world with `ChWorld` (above). What
is left depends on the instances `I`: they are of their definitions (`defn`), the request supplies at
most `rows` of a member over them (`supp`), the arguments over the applications (`args`), and type
soundness at the nodes (`within`). -/

theorem totG_world (W : ChWorld w A L) (hS : Setup w.ctx A L) (I : Nat → Finset Instance)
    (hdefn : ∀ d, ∀ i ∈ I d, i.definition = d)
    (hsupp : ∀ (d : Nat) (D : Definition), w.ctx.prog.definitions[d]? = some D →
      ∀ (l : Nat) (Ty : Ty), w.ctx.prog.memberTy d l = some Ty →
        ∑ i ∈ I d, suppLen w.ctx i l ≤ if Ty.Suppliable then L.rows else 0)
    (hargs : ∀ d l, ∑ i ∈ I d, aLenW w A i l ≤
      appSumG w.ctx.prog A L.rows (gMemo w A) (tMemo w A) I d l)
    (hwithin : ∀ (d : Nat) (D : Definition), w.ctx.prog.definitions[d]? = some D →
      ∀ ro ∈ D.rootsOf A d, ∀ n ∈ rootNodes (gMemo w A) (I d) (w.ctx.prog.framesOf A L.rows d) ro,
      ∀ Φ ∈ n.2.2.2.2, lenOf (tMemo w A ⟨Φ, n.1⟩) ≤ n.2.2.2.1.length) :
    TotG w.ctx A L (gMemo w A) (tMemo w A) I (aLenW w A) where
  setup := hS
  defn := hdefn
  supp := hsupp
  args := hargs
  within := hwithin
  body := body_gt W
  append := tot_append W
  map := tot_map W
  filter := tot_filter W
  sort := tot_sort W
  top := tot_top W
  index := tot_index W
  choose := tot_choose W
  member := tot_member W
  memberNone := tot_memberNone W
  given := tot_given W

/-- **The nodes of `gMemo` are at most their frames** (`totals_hnG`), for the instances `I` with
the fields of `totG_world` and at most `framesOf` instances per definition from depth `k` on. -/
theorem hn_world (W : ChWorld w A L) (hS : Setup w.ctx A L) (I : Nat → Finset Instance)
    (hdefn : ∀ d, ∀ i ∈ I d, i.definition = d)
    (hsupp : ∀ (d : Nat) (D : Definition), w.ctx.prog.definitions[d]? = some D →
      ∀ (l : Nat) (Ty : Ty), w.ctx.prog.memberTy d l = some Ty →
        ∑ i ∈ I d, suppLen w.ctx i l ≤ if Ty.Suppliable then L.rows else 0)
    (hargs : ∀ d l, ∑ i ∈ I d, aLenW w A i l ≤
      appSumG w.ctx.prog A L.rows (gMemo w A) (tMemo w A) I d l)
    (hwithin : ∀ (d : Nat) (D : Definition), w.ctx.prog.definitions[d]? = some D →
      ∀ ro ∈ D.rootsOf A d, ∀ n ∈ rootNodes (gMemo w A) (I d) (w.ctx.prog.framesOf A L.rows d) ro,
      ∀ Φ ∈ n.2.2.2.2, lenOf (tMemo w A ⟨Φ, n.1⟩) ≤ n.2.2.2.1.length) (k : Nat)
    (hc : ∀ (d : Nat) (D : Definition), w.ctx.prog.definitions[d]? = some D →
      k ≤ w.ctx.prog.dnum A d → (I d).card ≤ w.ctx.prog.framesOf A L.rows d) :
    ∀ (d : Nat) (D : Definition), w.ctx.prog.definitions[d]? = some D →
      k ≤ w.ctx.prog.dnum A d → ∀ ro ∈ D.rootsOf A d,
      ∀ n ∈ rootNodes (gMemo w A) (I d) (w.ctx.prog.framesOf A L.rows d) ro,
        n.2.2.2.2.card ≤ n.2.1 :=
  totals_hnG (totG_world W hS I hdefn hsupp hargs hwithin) k hc

end Lemma.Link.RoomCount
