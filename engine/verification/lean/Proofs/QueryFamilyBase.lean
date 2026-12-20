module
public import Proofs.QueryPinnedUnique
public import Proofs.QueryWorldTS
public import Proofs.QueryFix
public import Proofs.RankOcc

/-! The facts of the two worlds that
the lemmas of a family use, and the tools they share.

`FamWorld w A` collects them, for a world with late reads (`Late.World`): its late table is within the
specification, the world is ranked (part R) and typed (part TS), its places that may change are its good
places that may have a `present` source (`World.IsFix`), and a good place with two outcomes may have a
`present` source (F1, `QueryPinnedUnique`). `Ctx.widening`, which has no late read, is such a world
(`famW_widening`).

A place that may have a `present` source is called `Top`. The tools: a memo that gives
one read a `present` outcome and keeps the others (`upd`), a strict operator with such an operand
(`strict_present`), and the outcomes of a place that only its rule gives (`stepOnly`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Family

open QueryTwo Rank

/-! ## The worlds -/

/-- What the lemmas of a family use of a world: its late table is within the specification, its
places are ordered, it is typed (part TS), its places that may change are its good places that may have
a `present` source, a good place with two outcomes may have one, and a world with late reads has a
request that supplies nothing, and one with none satisfies the hypotheses of the order. -/
structure FamWorld (w : Late.World) (A : Annotations) : Prop where
  sound : w.Sound
  ranked : Late.RankedWorld w A
  hyp : TS.Hyp w A
  fix : ∀ π, Late.GoodP w A π → (w.Changes π ↔ Late.MayBePresent w π)
  changes : ∀ π, w.Changes π → Late.MayBePresent w π
  two : ∀ π, Late.GoodP w A π → Two w π
  noReq : w.cut → ∀ k, w.ctx.req k = none
  rhyp : ¬ w.cut → Rank.RHyp w A

theorem famW_widening {c : Ctx} {A : Annotations} (hS : Setup c A) :
    FamWorld (c.widening A).whole A where
  sound := Late.whole_sound _
  ranked := Late.ranked_whole (ranked_widening hS _)
  hyp := (rhyp_widening hS _).toHyp
  fix := fun _ hg => (Fix.fix_good (Fix.fix_exists hS)
    (Fix.good_of_with (w := Ctx.wideningCh c (fun _ => False)) (Ch := chOf c A) hg.1)).trans
    (Late.mayBePresent_whole _).symm
  changes := fun _ hc => (Late.mayBePresent_whole _).mpr (Fix.fix_changes (Fix.fix_exists hS) hc)
  two := fun π hg => two_good hS _ π hg
  noReq := fun h => h.elim
  rhyp := fun _ => rhyp_widening hS _

theorem FamWorld.tops {w : Late.World} {A : Annotations} (F : FamWorld w A) : w.Tops :=
  fun _ => F.changes

variable {w : Late.World} {A : Annotations}

/-- A good place that may have a `present` source changes (`World.IsFix`). -/
theorem top_changes (F : FamWorld w A) {π : Place} (hg : Late.GoodP w A π)
    (hm : Late.MayBePresent w π) : w.Changes π :=
  (F.fix π hg).mpr hm

/-- **L.1 in a family world**: a good place that may have no `present` source has at most one
outcome. -/
theorem pinned (F : FamWorld w A) {π : Place} (hg : Late.GoodP w A π) (hnp : ¬ Late.MayBePresent w π)
    {o o' : Outcome} (h : Late.MayOut w π o) (h' : Late.MayOut w π o') : o = o' := by
  by_contra hne
  exact hnp (F.two π hg o o' h h' hne)

/-- The memos of a rule whose reads are outcomes of the world. -/
def Valid (w : Late.World) (M : Memo) (rs : List Place) : Prop :=
  ∀ r ∈ rs, ∀ o', M r = some o' → Late.MayOut w r o'

/-! ## A memo with one read `present` -/

/-- The memo `M` on the reads `rs`, but `p` at `ρ`. -/
noncomputable def upd (M : Memo) (rs : List Place) (ρ : Place) (p : Outcome) : Memo :=
  fun r => if r = ρ then some p else if r ∈ rs then M r else none

theorem upd_at (M : Memo) (rs : List Place) (ρ : Place) (p : Outcome) : upd M rs ρ p ρ = some p := by
  simp [upd]

theorem upd_ne {M : Memo} {rs : List Place} {ρ r : Place} {p : Outcome} (hr : r ∈ rs)
    (hne : r ≠ ρ) : upd M rs ρ p r = M r := by
  simp [upd, hne, hr]

theorem upd_valid {M : Memo} {rs : List Place} {ρ : Place} {p : Outcome} (hv : Valid w M rs)
    (hp : Late.MayOut w ρ p) : ∀ r, ∀ x, upd M rs ρ p r = some x → Late.MayOut w r x := by
  intro r x h
  unfold upd at h
  split_ifs at h with h1 h2
  · subst h1
    cases h
    exact hp
  · exact hv r h2 x h

theorem gets_upd {M : Memo} {rs : List Place} {ρ : Place} {p : Outcome} :
    ∀ {ps : List Place} {os : List Outcome}, Gets M ps os → (∀ r ∈ ps, r ∈ rs) →
      ∃ os', Gets (upd M rs ρ p) ps os' ∧ (ρ ∈ ps → p ∈ os')
  | [], _, _, _ => ⟨[], Gets.nil, by simp⟩
  | q :: ps, _, .cons hq hr, hsub => by
    obtain ⟨os', hg, hm⟩ := gets_upd hr (fun r h => hsub r (List.mem_cons_of_mem _ h))
    by_cases hqr : q = ρ
    · refine ⟨p :: os', Gets.cons ?_ hg, fun _ => List.mem_cons_self⟩
      rw [hqr]
      exact upd_at _ _ _ _
    · refine ⟨_ :: os', Gets.cons ((upd_ne (hsub q List.mem_cons_self) hqr).trans hq) hg, ?_⟩
      intro hρ
      rcases List.mem_cons.mp hρ with h | h
      · exact absurd h.symm hqr
      · exact List.mem_cons_of_mem _ (hm h)

/-- A strict operator with an operand that has a `present` source has an outcome, with a `present`
source. -/
theorem strict_present {os : List Outcome} {x : Outcome} (hx : x ∈ os) (hp : x.HasPresent)
    (f : List Value → Option Outcome) : ∃ o, strict os f = some o ∧ o.HasPresent := by
  obtain ⟨S, hS, rfl⟩ := hasPresent_violation hp
  have hnv : ¬ os.all Outcome.IsVal := by
    intro h
    have := List.all_eq_true.mp h _ hx
    simp [Outcome.IsVal] at this
  have hne : os.flatMap Outcome.sources ≠ [] := by
    intro h
    have : Outcome.sources (.violation S hS) = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun s hs =>
        (List.eq_nil_iff_forall_not_mem.mp h) s (List.mem_flatMap.mpr ⟨_, hx, hs⟩)
    simp [Outcome.sources] at this
    exact hS this
  have hd : Sources.dedup (os.flatMap Outcome.sources) ≠ [] := fun h => hne (Sources.dedup_eq_nil h)
  have ho : strict os f = some (.violation _ hd) := by
    simp only [strict, Outcome.combined, violationOf, hd, ↓reduceDIte]
    simp [hnv]
  obtain ⟨o, ho⟩ : ∃ o, strict os f = some o := ⟨_, ho⟩
  exact ⟨o, ho, strict_hasPresent ho hx hp⟩

/-- A place whose rule gives an outcome with a `present` source, from reads that are outcomes of the
world, may have a `present` source. -/
theorem mbp_of_step {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (hs : Step w.ctx M π rs o) (he : ¬ π.IsElement)
    (hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩)
    (hv : ∀ r, ∀ x, M r = some x → Late.MayOut w r x) (hp : o.HasPresent)
    (hl : ∀ x, π.expr.through? = some x → w.CutAt π.frame x →
      rs = [⟨π.frame, x⟩] ∨ ∃ t ks, π.expr = .lookup t ks := by simp [Expr.through?]) : Late.MayBePresent w π :=
  ⟨o, Late.MayOut.step (Late.AStep.step hs he hc fun x hx hx' =>
    Late.Short.none (hl x hx hx') (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp)) (fun r _ x h => hv r x h), hp⟩

/-! ## Places whose outcomes only their rule gives -/

theorem stepOnly_key {π : Place} (hbind : ∀ k, π.expr ≠ .binder k)
    (hgiv : ∀ l fb, π.expr ≠ .given l fb)
    (hpick : π.expr.picksFrom? = none) (hprod : ∀ l b, π.expr ≠ .product l b)
    (hch : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩)
    (hcut : ∀ x, π.expr.through? = some x → ¬ w.CutAt π.frame x)
    (hsteps : ∀ M M' rs rs' o o', Late.AStep w M π rs o → Valid w M rs → Late.AStep w M' π rs' o' →
      Valid w M' rs' → o = o' ∧ ¬ o.HasPresent) :
    ∀ {π' : Place} {o : Outcome}, Late.MayOut w π' o → π' = π →
      ∃ M rs, Late.AStep w M π rs o ∧ Valid w M rs
  | _, _, .step hA hr, rfl => ⟨_, _, hA, hr⟩
  | _, _, .free h₁ hp _, rfl => by
    obtain ⟨M, rs, hA, hr⟩ := stepOnly_key hbind hgiv hpick hprod hch hcut hsteps h₁ rfl
    exact absurd hp (hsteps _ _ _ _ _ _ hA hr hA hr).2
  | _, _, .split h₁ h₂ hne _, rfl => by
    obtain ⟨M, rs, hA, hr⟩ := stepOnly_key hbind hgiv hpick hprod hch hcut hsteps h₁ rfl
    obtain ⟨M', rs', hA', hr'⟩ := stepOnly_key hbind hgiv hpick hprod hch hcut hsteps h₂ rfl
    exact absurd (hsteps _ _ _ _ _ _ hA hr hA' hr').1 hne.1
  | _, _, .opened .., rfl => absurd rfl (hgiv _ _)
  | _, _, .unknown ⟨k, hk, _⟩ _, rfl => absurd hk (hbind k)
  | _, _, .element .., rfl => absurd rfl (hbind _)
  | _, _, .pick hx .., rfl => by simp_all
  | _, _, .pickFree hx .., rfl => by simp_all
  | _, _, .product .., rfl => absurd rfl (hprod _ _)
  | _, _, .changing hb hc _, rfl => absurd hc (hch _ _ hb)
  | _, _, .lateMember hl .., rfl => absurd hl (hcut _ rfl)

/-- A place that is no binder, no `given`, no pick and no `product`, whose list (if it is a list
operator) does not change, and whose rules all give one outcome with no `present` source, may have
no `present` source: `free` needs one, and `split` two outcomes that are apart. -/
theorem stepOnly {π : Place} (hbind : ∀ k, π.expr ≠ .binder k) (hgiv : ∀ l fb, π.expr ≠ .given l fb)
    (hpick : π.expr.picksFrom? = none) (hprod : ∀ l b, π.expr ≠ .product l b)
    (hch : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩)
    (hcut : ∀ x, π.expr.through? = some x → ¬ w.CutAt π.frame x)
    (hsteps : ∀ M M' rs rs' o o', Late.AStep w M π rs o → Valid w M rs → Late.AStep w M' π rs' o' →
      Valid w M' rs' → o = o' ∧ ¬ o.HasPresent) :
    ¬ Late.MayBePresent w π := by
  rintro ⟨o, ho, hp⟩
  obtain ⟨M, rs, hA, hr⟩ := stepOnly_key hbind hgiv hpick hprod hch hcut hsteps ho rfl
  exact (hsteps _ _ _ _ _ _ hA hr hA hr).2 hp

/-! ## Types: a place of an element type has no list -/

/-- Every binder of a scope of an occurrence is of an element type. -/
theorem occ_scope_elem {P : Program} {d : Nat} {Γ : Scope} {e : Expr} {a : Ann}
    (h : Occ P A d Γ e a) : ∀ T ∈ Γ.binders, ∃ E, T = .elem E := by
  induction h with
  | member => simp
  | size => simp
  | sizeOf => simp
  | part _ _ _ _ ih => exact ih
  | operand _ _ _ ih => exact ih
  | body _ _ _ _ _ ih =>
    intro T hT
    simp only [Scope.push, List.mem_cons] at hT
    rcases hT with rfl | hT
    · exact ⟨_, rfl⟩
    · exact ih T hT
  | fallback _ _ ih => exact ih

/-- A good place is a well-typed place of the world. -/
theorem good_placeTyW {π : Place} (hg : Late.GoodP w A π) :
    ∃ d Γ a, PlaceTyW w.ctx.prog A π d Γ a := by
  obtain ⟨⟨⟨r, l, d, Γ, ops, a, -, hocc, hfr, -⟩, -⟩, -⟩ := hg
  exact ⟨d, Γ, a, hocc.toOcc, hfr⟩

theorem sub_elem {E : Elem} {T : Ty} (h : Ty.Sub (.elem E) T) : ∃ E', T = .elem E' := by
  cases h with
  | refl => exact ⟨E, rfl⟩
  | elem => exact ⟨_, rfl⟩

theorem valTyW_elem_asList {P : Program} {Φ : Frame} {v : Value} {E : Elem}
    (h : ValTyW P A Φ v (.elem E)) : v.asList? = none := by
  cases h with
  | scalar h =>
    cases v <;> cases E <;> simp_all [Value.OfElem, Value.asList?]
  | inst => rfl
  | row => rfl

/-- A good place whose expression has only types of an element has no list or table. -/
theorem noList_of_elem (S : w.Sound) (H : TS.Hyp w A) {π : Place} (hg : Late.GoodP w A π)
    (hne : ¬ π.expr.IsSizeOf)
    (hT : ∀ Γ T, (∀ T ∈ Γ.binders, ∃ E, T = .elem E) → TypedP w.ctx.prog Γ π.expr T →
      ∃ E, T = .elem E)
    {v : Value} (h : Late.MayOut w π (.val v)) : v.asList? = none := by
  by_cases hr : v.Rigid
  · exact hr.asList_none
  obtain ⟨d, Γ, a, hP⟩ := good_placeTyW hg
  obtain ⟨T, hTy⟩ := infra.occTyped w.ctx A d Γ π.expr a H.setup hP.1 hne
  obtain ⟨T', hs, hTP⟩ := Typed.principal hTy
  obtain ⟨E, rfl⟩ := hT Γ T' (occ_scope_elem hP.1) hTP
  obtain ⟨E', rfl⟩ := sub_elem hs
  exact valTyW_elem_asList (TS.mayOut_ok H (h.sound S) v rfl hr d Γ a hP _ hTy)

end Family

end QueryDepthW

end Lemma.Ir
