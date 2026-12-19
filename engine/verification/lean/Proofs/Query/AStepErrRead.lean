module

public import Proofs.Query.WorldDemand
public import Proofs.Query.RuleTry
public import Proofs.Query.RustOutcome
public import Proofs.QueryRankLate

/-! **The place that a rule of `abstract_step` needs first** (`Err (Need q)`), and the others that
go to `more`.

- `AStepErrRead w ps π σ`: a step of the rule of `π` (`Step`) reads `σ` at the position `k`, and
  every place it reads before `k` is one of the places given (`ps`) whose outcome in the memo is
  an outcome of the place in the world; through the value of a place whose late reads it would need it
  reads nothing (`ThroughOk`).
- `below_of_step`: a place read by a step after outcomes of the world is below the place.
- `below_element_place`, `below_pick`: the place of an element with an expression, and an element
  itself, are below the list operator.
- `Asks`, `AskErr`: every place asked for has no set given and is below the place stepped, and each
  is asked for once. -/

@[expose] public section

namespace Lemma.Ir

/-- A read `σ` of the rule of `π` is not one through the value of an operand that the world reads
through late (`Late.World.CutAt`): it is that operand, or the rule is that of a `lookup`, whose other
reads are its keys. And it is no element of a list that may change. -/
def ThroughOk (w : Late.World) (π σ : Place) : Prop :=
  (∀ x, (π.expr.through? = some x ∨ ∃ b, π.expr.bodyOp? = some (x, b)) → w.CutAt π.frame x →
    σ = ⟨π.frame, x⟩ ∨ ∃ t ks, π.expr = .lookup t ks) ∧
  ∀ x b, π.expr.bodyOp? = some (x, b) → w.Changes ⟨π.frame, x⟩ → σ = ⟨π.frame, x⟩

/-- A rule that reads nothing through the value of an operand. -/
theorem throughOk_none {w : Late.World} {π σ : Place} (h1 : π.expr.through? = none)
    (h2 : π.expr.bodyOp? = none) : ThroughOk w π σ := by
  refine ⟨?_, fun x b h => by rw [h2] at h; cases h⟩
  rintro x (h | ⟨b, h⟩)
  · rw [h1] at h; cases h
  · rw [h2] at h; cases h

/-- No late read through an operand of the rule: every read is one that it may have. -/
theorem throughOk_of_not_cut {w : Late.World} {π : Place}
    (h : ∀ x, (π.expr.through? = some x ∨ ∃ b, π.expr.bodyOp? = some (x, b)) → ¬ w.CutAt π.frame x)
    (hb : ∀ x b, π.expr.bodyOp? = some (x, b) → ¬ w.Changes ⟨π.frame, x⟩)
    (σ : Place) : ThroughOk w π σ :=
  ⟨fun x hx hc => absurd hc (h x hx), fun x b hx hc => absurd hc (hb x b hx)⟩

/-- **The rule of `π` reads `σ` after places given**: a step of the rule of `π` reads `σ` at the
position `k`, after places of `ps` whose outcomes in the memo are outcomes of the world. What it
reads after `σ`, and the outcome it gives, are any. -/
def AStepErrRead (w : Late.World) (ps : List Place) (π σ : Place) : Prop :=
  ∃ (M : Memo) (rs : List Place) (o : Outcome) (k : Nat), Step w.ctx M π rs o ∧
    rs[k]? = some σ ∧ ThroughOk w π σ ∧
    ∀ j < k, ∀ r, rs[j]? = some r → r ∈ ps ∧ ∀ o', M r = some o' → Late.MayOut w r o'

/-- More places given keep an error read. -/
theorem AStepErrRead.mono {w : Late.World} {ps ps' : List Place} {π σ : Place}
    (h : AStepErrRead w ps π σ) (hps : ∀ ρ ∈ ps, ρ ∈ ps') : AStepErrRead w ps' π σ := by
  obtain ⟨M, rs, o, k, hs, hk, ht, hpre⟩ := h
  exact ⟨M, rs, o, k, hs, hk, ht, fun j hj r hr =>
    ⟨hps r (hpre j hj r hr).1, (hpre j hj r hr).2⟩⟩

end Lemma.Ir

namespace Lemma.Link.WorldEnsure

open Classical Aeneas Aeneas.Std
open Lemma.Ir Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.RankPrefix
open Lemma.Ir.QueryDepthW.Family

variable {w : Late.World} {A : Annotations}

/-- A step of a leaf reads nothing. -/
theorem leaf_step_noRead {π : Place} (hL : LeafW w π) {M : Memo} {rs : List Place} {o : Outcome}
    (hs : Lemma.Ir.Step w.ctx M π rs o) : rs = [] := by
  obtain ⟨Φ, e⟩ := π
  rcases id hL with ⟨f, n, args, he⟩ | ⟨l, fb, D, m, dd, he, -⟩
  · simp only at he
    subst he
    cases hs
    rfl
  · simp only at he
    subst he
    obtain ⟨hb, D, m, dd, hD, hm, hty, hrq⟩ := RKP.leaf_given hL
    cases hs with
    | givenBound hb' _ =>
      rw [hb] at hb'
      cases hb'
    | givenSupplied _ hD' hm' _ hRS =>
      rw [hD] at hD'
      cases hD'
      rw [hm] at hm'
      cases hm'
      exact readsSup_rows hRS (by
        rcases hty with h1 | h1
        · exact ⟨_, h1, fun h => h⟩
        · exact ⟨_, h1, fun h => h⟩)
    | givenFallback _ hr _ =>
      rcases hrq with ⟨n, hn⟩ | hfb
      · rw [show Φ.keyOf l = Φ.instance.path ++ [.label l] from rfl, hr] at hn
        cases hn
      · cases hfb
    | givenPresent => rfl

/-- **A place that a step reads after outcomes of the world is below the place.** -/
theorem below_of_step (F : FamWorld w A) {M : Memo} {π σ : Place} {rs : List Place} {o : Outcome}
    {k : Nat} (hg : Late.GoodP w A π) (hs : Lemma.Ir.Step w.ctx M π rs o) (hk : rs[k]? = some σ)
    (ht : ThroughOk w π σ)
    (hpre : ∀ j < k, ∀ r o', rs[j]? = some r → M r = some o' → Late.MayOut w r o') :
    Below w A π σ := by
  have hW : Late.Within w A π σ := by
    by_cases h : ∃ x, ((π.expr.through? = some x ∧ ∀ t ks, π.expr ≠ .lookup t ks) ∧ w.CutAt π.frame x) ∨
        ((∃ b, π.expr.bodyOp? = some (x, b)) ∧ w.Changes ⟨π.frame, x⟩)
    · obtain ⟨x, ⟨⟨hx, hnl⟩, hc⟩ | ⟨⟨b, hx⟩, hc⟩⟩ := h
      · rcases ht.1 x (Or.inl hx) hc with rfl | ⟨t, ks, h⟩
        · exact .same
        · exact absurd h (hnl t ks)
      · rw [ht.2 x b hx hc]
        exact .same
    · exact Late.step_within F hg hs hk hpre (fun x hx hl hc => h ⟨x, Or.inl ⟨⟨hx, hl⟩, hc⟩⟩)
        fun l b hb hc => h ⟨l, Or.inr ⟨⟨b, hb⟩, hc⟩⟩
  refine below_of_mu (fun hl => by rw [leaf_step_noRead hl hs] at hk; cases hk) ?_ hW
  by_cases h : ∃ x, (π.expr.through? = some x ∨ ∃ b, π.expr.bodyOp? = some (x, b)) ∧
      w.CutAt π.frame x ∧ ∀ t ks, π.expr ≠ .lookup t ks
  · obtain ⟨x, hx, hc, hnl⟩ := h
    rcases ht.1 x hx hc with rfl | ⟨t, ks, h⟩
    · obtain ⟨Φ, e⟩ := π
      rcases hx with hx | ⟨b, hx⟩
      · simp only at hx
        cases e <;> simp only [Expr.through?, Option.some.injEq, reduceCtorEq] at hx
        · subst hx; exact F.ranked.project hg
        · subst hx; exact F.ranked.operand hg (Or.inr (Or.inl rfl))
        · subst hx; exact F.ranked.operand hg (Or.inr (Or.inl rfl))
        · subst hx; exact F.ranked.operand hg (Or.inr (Or.inr (Or.inl rfl)))
        · subst hx; exact F.ranked.operand hg (Or.inr (Or.inr (Or.inr rfl)))
        · exact absurd rfl (hnl _ _)
      · exact F.ranked.operand hg (Or.inl (by simp only at hx; simp [hx]))
    · exact absurd h (hnl t ks)
  · have hn : ∀ x, (π.expr.through? = some x ∨ ∃ b, π.expr.bodyOp? = some (x, b)) →
        (∀ t ks, π.expr ≠ .lookup t ks) → ¬ w.CutAt π.frame x := fun x hx hl hc =>
      h ⟨x, hx, hc, hl⟩
    exact Late.step_rank_prefix F hg hs hk hpre (fun x hx hl => hn x (Or.inl hx) hl)
      fun l b hb => hn l (Or.inr ⟨b, hb⟩) fun t ks he => by rw [he] at hb; cases hb

/-- The place that an error of a rule reports is below the place. -/
theorem below_of_errRead (F : FamWorld w A) {ps : List Place} {π σ : Place} (hg : Late.GoodP w A π)
    (h : AStepErrRead w ps π σ) : Below w A π σ := by
  obtain ⟨M, rs, o, k, hs, hk, ht, hpre⟩ := h
  exact below_of_step F hg hs hk ht fun j hj r o' hr hM => (hpre j hj r hr).2 o' hM

/-- The place of an element with the expression of a list operator, over a list that its operand may
be, is below the operator. -/
theorem below_element_place (F : FamWorld w A) {Φ : Frame} {x l b : Expr} {v : Value} {ts : List Thunk}
    (hg : Late.GoodP w A ⟨Φ, x⟩) (hb : x.bodyOp? = some (l, b)) (hc : ¬ w.Changes ⟨Φ, l⟩) (hl : Late.MayOut w ⟨Φ, l⟩ (.val v))
    (hv : v.asList? = some ts) {ρ : Place} (hρ : ρ ∈ elementPlaces x Φ ts b) :
    Below w A ⟨Φ, x⟩ ρ := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hρ
  have hlt : i < ts.length := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    simpa [elementPlaces] using this
  have hρe : ρ = ⟨Φ.extend x ts[i] (i + 1), b⟩ := by
    have : (elementPlaces x Φ ts b)[i]? = some ⟨Φ.extend x ts[i] (i + 1), b⟩ := by
      simp [elementPlaces, hlt]
    rw [this] at hi
    exact (Option.some.inj hi).symm
  subst hρe
  refine below_of_mu (not_leaf_of ?_ ?_) (Late.via_rank (M := fun _ => some (.val v))
    (pre := [⟨Φ, l⟩]) F hg ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.elem hb List.mem_cons_self rfl hv
      (List.getElem?_eq_getElem hlt)))
    (Late.within_listed F.ranked hg hb hc hl hv (List.getElem?_eq_getElem hlt))
  · rintro f n args (rfl : x = _); simp [Expr.bodyOp?] at hb
  · rintro l fb (rfl : x = _); simp [Expr.bodyOp?] at hb
  · intro r hr o ho
    cases ho
    rw [List.mem_singleton.mp hr]
    exact hl
  · intro x' hx' _
    simp only at hx' hb
    cases x <;> simp [Expr.through?, Expr.bodyOp?] at hx' hb
  · intro l' b' hb'
    simp only at hb'
    rw [hb] at hb'
    cases hb'
    exact fun h => hc h.2
  · rintro h; cases x <;> simp_all [Expr.bodyOp?, Expr.IsGiven]
  · rintro f n args (rfl : x = _); simp [Expr.bodyOp?] at hb
  · rintro m u (rfl : x = _); simp [Expr.bodyOp?] at hb
  · rintro fs (rfl : x = _); simp [Expr.bodyOp?] at hb

/-- The place of an element that a list operator takes on its own, of a list that its operand may
be, is below the operator. -/
theorem below_picked (F : FamWorld w A) {Φ : Frame} {x l : Expr} {v : Value} {ts : List Thunk}
    {t : Thunk} {σ : Place} (hg : Late.GoodP w A ⟨Φ, x⟩)
    (hx : x = .first l ∨ x = .last l ∨ (∃ cnd, x = .find l cnd) ∨ x = .unique l ∨ x = .index l)
    (hc : ¬ w.Changes ⟨Φ, l⟩) (hl : Late.MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) (ht : t ∈ ts)
    (hσ : σ ∈ t.reads) :
    Below w A ⟨Φ, x⟩ σ := by
  have hgl : Late.GoodP w A ⟨Φ, l⟩ := (F.ranked.operand hg (by
    rcases hx with rfl | rfl | ⟨_, rfl⟩ | rfl | rfl <;> simp [Expr.bodyOp?, Expr.picksFrom?])).1
  refine below_of_mu (not_leaf_of ?_ ?_) (Late.via_rank (M := fun _ => some (.val v))
    (pre := [⟨Φ, l⟩]) F hg ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.pick hx List.mem_cons_self rfl hv ht hσ))
    (Late.within_reads F.ranked hgl hl hv ht hσ)
  · rintro f n args (rfl : x = _); simp at hx
  · rintro l fb (rfl : x = _); simp at hx
  · intro r hr o ho
    cases ho
    rw [List.mem_singleton.mp hr]
    exact hl
  · intro x' hx' _
    simp only at hx'
    rcases hx with rfl | rfl | ⟨_, rfl⟩ | rfl | rfl <;>
      simp only [Expr.through?, Option.some.injEq, reduceCtorEq] at hx' <;> subst hx' <;>
      exact fun h => hc h.2
  · intro l' b' hb'
    simp only at hb'
    rcases hx with rfl | rfl | ⟨_, rfl⟩ | rfl | rfl <;>
      simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hb'
    obtain ⟨rfl, -⟩ := hb'
    exact fun h => hc h.2
  · intro h
    rcases hx with rfl | rfl | ⟨_, rfl⟩ | rfl | rfl <;> exact h
  · rintro f n args (rfl : x = _); simp at hx
  · rintro m u (rfl : x = _); simp at hx
  · rintro fs (rfl : x = _); simp at hx

/-! ## The error of a rule -/

/-- A place that the rule of `π` needs: it is below `π`, and one that the rule may ask for (`Wants`). -/
def Wanted (w : Late.World) (A : Annotations) (π ρ : Place) : Prop :=
  Below w A π ρ ∧ Wants w.ctx (GoodOut w A) π ρ

/-- The place that an error of a rule reports, when the places given are good. -/
theorem wanted_of_errRead (F : FamWorld w A) {ps : List Place} {π σ : Place} (hg : Late.GoodP w A π)
    (hp : ∀ ρ ∈ ps, Late.GoodP w A ρ) (h : AStepErrRead w ps π σ) : Wanted w A π σ := by
  refine ⟨below_of_errRead F hg h, ?_⟩
  obtain ⟨M, rs, o, k, hs, hk, -, hpre⟩ := h
  exact .read hs hk fun j hj r x hr hx => ⟨hp r (hpre j hj r hr).1, (hpre j hj r hr).2 x hx⟩

theorem wanted_element (F : FamWorld w A) {Φ : Frame} {x l b : Expr} {v : Value} {ts : List Thunk}
    (hg : Late.GoodP w A ⟨Φ, x⟩) (hb : x.bodyOp? = some (l, b)) (hc : ¬ w.Changes ⟨Φ, l⟩) (hl : Late.MayOut w ⟨Φ, l⟩ (.val v))
    (hv : v.asList? = some ts) {ρ : Place} (hρ : ρ ∈ elementPlaces x Φ ts b) : Wanted w A ⟨Φ, x⟩ ρ :=
  ⟨below_element_place F hg hb hc hl hv hρ,
    .element hb ⟨(F.ranked.operand hg (Or.inl (by simp [hb]))).1, hl⟩ hv hρ⟩

theorem wanted_picked (F : FamWorld w A) {Φ : Frame} {x l : Expr} {v : Value} {ts : List Thunk}
    {t : Thunk} {σ : Place} (hg : Late.GoodP w A ⟨Φ, x⟩)
    (hx : x = .first l ∨ x = .last l ∨ (∃ cnd, x = .find l cnd) ∨ x = .unique l ∨ x = .index l)
    (hc : ¬ w.Changes ⟨Φ, l⟩) (hl : Late.MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) (ht : t ∈ ts)
    (hσ : σ ∈ t.reads) : Wanted w A ⟨Φ, x⟩ σ :=
  ⟨below_picked F hg hx hc hl hv ht hσ, .pick hx ⟨(F.ranked.operand hg (by
    rcases hx with rfl | rfl | ⟨_, rfl⟩ | rfl | rfl <;> simp [Expr.bodyOp?, Expr.picksFrom?])).1, hl⟩ hv ht hσ⟩

/-- A place that a rule of `π` asks for: it has no set given, and the rule needs it. -/
def Asks (w : Late.World) (A : Annotations) (gs : List Place) (π ρ : Place) : Prop :=
  ρ ∉ gs ∧ Wanted w A π ρ

/-- **The error of a rule of `π`**: a stop for want of an index; or a place needed, and others that
went to `more`, each asked for once. -/
def AskErr (nodes : List ir.program.Node) (w : Late.World) (A : Annotations) (gs : List Place)
    (π : Place) (heap : eval.heap.Heap) (more more' : alloc.vec.Vec eval.outcome.Place) :
    eval.query.table.Halt → Prop
  | .Stop s => s = .Index
  | .Need q => ∃ σ σs tl, PlaceRep nodes heap q σ ∧ more'.val = more.val ++ tl ∧
      List.Forall₂ (PlaceRep nodes heap) tl σs ∧ (σ :: σs).Nodup ∧
      ∀ ρ ∈ σ :: σs, Asks w A gs π ρ

/-- The error of a rule that needs one place. -/
theorem askErr_one {nodes : List ir.program.Node} {gs : List Place} {π σ : Place}
    {heap : eval.heap.Heap} {more : alloc.vec.Vec eval.outcome.Place} {q : eval.outcome.Place}
    (hq : PlaceRep nodes heap q σ) (h : Asks w A gs π σ) :
    AskErr nodes w A gs π heap more more (.Need q) :=
  ⟨σ, [], [], hq, by simp, .nil, List.nodup_singleton σ, by simpa using h⟩

end Lemma.Link.WorldEnsure
