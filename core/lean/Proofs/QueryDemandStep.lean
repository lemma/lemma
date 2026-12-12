module
public import Proofs.QueryDemandWalk

/-! One step of the demand (part B3a): a leaf reads nothing (`leaf_noRead`); what a good place
demands is finitely many good places (`demands_finite`, `demands_props`); and one step of the
demand from a good place goes to finitely many good places (`step_finite`), each below it in the
order `ν` (`step_props`): leaves first, then, among leaves, the rows of the path of their instance,
then the measure `μ`. A walk to a root demands leaves on the way to it, with fewer rows than the
root, which has at most the rows of the place; every other demand is a read, below in `μ`, or a walk
of a unit from a place that is no leaf. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Demand

open Ren QueryDepthW QueryDepthW.Rank

variable {w : World} {A : Annotations} {L : Limits} {ch : Key → Key}

/-! ## Leaves read nothing -/

/-- A supplied value of a type of a list of rows or instances reads nothing. -/
theorem readsSup_rows {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm T : Ty}
    {rv : ReqVal} {rr : List Place} {o : Outcome} (h : ReadsSup c M Φ i l Tm T rv rr o)
    (hT : ∃ E, T = .list E ∧ ¬ E.NoInstance) : rr = [] := by
  cases h with
  | wrong => rfl
  | bool => rfl
  | num => rfl
  | text => rfl
  | amount => obtain ⟨E, hE, -⟩ := hT; cases hE
  | ratio => rfl
  | range => obtain ⟨E, hE, -⟩ := hT; cases hE
  | list hs =>
    obtain ⟨E, hE, hN⟩ := hT
    cases hE
    cases hs with
    | list he => exact absurd he hN
  | rowsInst => rfl
  | rowsRow => rfl

/-- A value of the shape of a `given` that is a leaf names no unit. -/
theorem leaf_names {Φ : Frame} {l : Nat} {fb : Option Expr} (hL : LeafW w ⟨Φ, .given l fb⟩)
    {D : Definition} {m : MemberDecl} {rv : ReqVal} {f : Key × Nat × Nat × Int}
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hsh : Shape w.ctx Φ.instance.definition l m.ty rv) (hf : rv.Names f) : False := by
  obtain ⟨-, D', m', dd, hD', hm', hty, -⟩ := RKP.leaf_given hL
  rw [hD] at hD'
  cases hD'
  rw [hm] at hm'
  cases hm'
  have h2 := (RKP.shape_names hsh hf).2 dd
  rcases hty with h1 | h1
  · exact h2.1 h1
  · exact h2.2 h1

/-- A `given` that is a leaf reads nothing. -/
theorem leaf_given_noRead {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hL : LeafW w ⟨Φ, .given l fb⟩) {ρ : Place} (h : MayRead' w ⟨Φ, .given l fb⟩ ρ) : False := by
  obtain ⟨hb, D, m, dd, hD, hm, hty, hrq⟩ := RKP.leaf_given hL
  cases h with
  | step hA _ hρ =>
    cases hA with
    | step hs _ _ _ =>
      cases hs with
      | givenBound hb' _ =>
        rw [hb] at hb'
        cases hb'
      | givenSupplied _ hD' hm' _ hRS =>
        rw [hD] at hD'
        cases hD'
        rw [hm] at hm'
        cases hm'
        have := readsSup_rows hRS (by
          rcases hty with h1 | h1
          · exact ⟨_, h1, fun h => h⟩
          · exact ⟨_, h1, fun h => h⟩)
        subst this
        simp at hρ
      | givenFallback _ hr _ =>
        rcases hrq with ⟨n, hn⟩ | hfb
        · rw [show Φ.keyOf l = Φ.instance.path ++ [.label l] from rfl, hr] at hn
          cases hn
        · cases hfb
      | givenPresent => simp at hρ
    | supplied => simp at hρ
    | openReads _ hD' hm' _ hsh hf _ => exact leaf_names hL hD' hm' hsh hf
    | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
  | listOf hb' => simp [Expr.bodyOp?] at hb'
  | body hb' => simp [Expr.bodyOp?] at hb'
  | pick hx => simp [Expr.picksFrom?] at hx
  | keyElem hx => rcases hx with hx | hx <;> cases hx
  | keyPlace hx => rcases hx with hx | hx <;> cases hx
  | supplied _ hD' hm' _ hsh hf _ _ => exact leaf_names hL hD' hm' hsh hf

/-- An application reads nothing. -/
theorem apply_noRead {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)} {ρ : Place}
    (h : MayRead' w ⟨Φ, .apply f n args⟩ ρ) : False := by
  cases h with
  | step hA _ hρ =>
    cases hA with
    | step hs _ _ _ =>
      cases hs with
      | apply => simp at hρ
    | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
  | listOf hb' => simp [Expr.bodyOp?] at hb'
  | body hb' => simp [Expr.bodyOp?] at hb'
  | pick hx => simp [Expr.picksFrom?] at hx
  | keyElem hx => rcases hx with hx | hx <;> cases hx
  | keyPlace hx => rcases hx with hx | hx <;> cases hx

/-- **A leaf reads nothing.** -/
theorem leaf_noRead {π ρ : Place} (hL : LeafW w π) (h : MayRead' w π ρ) : False := by
  obtain ⟨Φ, e⟩ := π
  rcases id hL with ⟨f, n, args, he⟩ | ⟨l, fb, D, m, dd, he, -⟩
  · simp only at he
    subst he
    exact apply_noRead h
  · simp only at he
    subst he
    exact leaf_given_noRead hL h

/-! ## What a place demands -/

/-- The keys of the walks of the units that a place reads. -/
def UnitKeys (w : World) (π : Place) (k : Key) : Prop :=
  ∃ f, UnitKey w π f ∧ ToUnit f.1 k

theorem unitKey_site {π : Place} {f : Key × Nat × Nat × Int} (h : UnitKey w π f) :
    ∃ dd, w.ctx.evidence.site f.1 = some dd := by
  obtain ⟨Φ, l, fb, D, m, rv, -, -, -, -, hsh, hf, -⟩ := h
  obtain ⟨⟨dd, e, hs, -⟩, -⟩ := RKP.shape_names hsh hf
  exact ⟨dd, hs⟩

theorem unitKey_not_leaf {π : Place} {f : Key × Nat × Nat × Int} (h : UnitKey w π f) :
    ¬ LeafW w π := by
  obtain ⟨Φ, l, fb, D, m, rv, rfl, -, hD, hm, hsh, hf, -⟩ := h
  exact fun hL => leaf_names hL hD hm hsh hf

theorem unitKeys_walk {π : Place} : WalkKeys w (UnitKeys w π) := by
  intro k ⟨f, hf, hk⟩ hb
  obtain ⟨dd, hs⟩ := unitKey_site hf
  exact toUnit_keys hs k hk hb

/-- **What a good place demands is finitely many places.** -/
theorem demands_finite (E : Env w A L) {π : Place} (hg : GoodP w A π) :
    {σ | Demands w π σ}.Finite := by
  refine (((E.branch π hg).1).union (walk_finite E (unitKeys_walk (π := π)))).subset ?_
  intro σ hσ
  cases hσ with
  | read h => exact Or.inl h
  | unit hf hw => exact Or.inr (walk_mono (fun k hk => ⟨_, hf, hk⟩) hw)

/-- **What a good place demands is good: a read below it, or a leaf when it is none.** -/
theorem demands_props (E : Env w A L) {π σ : Place} (hg : GoodP w A π) (h : Demands w π σ) :
    GoodP w A σ ∧ ((MayRead' w π σ ∧ μ w A σ < μ w A π) ∨ (LeafW w σ ∧ ¬ LeafW w π)) := by
  cases h with
  | read h =>
    obtain ⟨hg', hlt⟩ := E.ranked.read hg h
    exact ⟨hg', Or.inl ⟨h, hlt⟩⟩
  | unit hf hw =>
    obtain ⟨dd, hs⟩ := unitKey_site hf
    obtain ⟨hg', hl, -⟩ := walk_props E (toUnit_keys hs) hw
    exact ⟨hg', Or.inr ⟨hl, unitKey_not_leaf hf⟩⟩

/-! ## The order of the demand -/

/-- The order of the demand: leaves first; among leaves, fewer rows on the path of the instance;
then the measure `μ`. -/
noncomputable def ν (w : World) (A : Annotations) (π : Place) :
    Nat ×ₗ Nat ×ₗ (Nat ×ₗ Nat ×ₗ Nat ×ₗ Nat ×ₗ Nat) :=
  toLex (if LeafW w π then 0 else 1,
    toLex (if LeafW w π then Key.rows (Place.path π) else 0, μ w A π))

theorem ν_lt_leaf {σ ρ : Place} (hl : LeafW w σ) (hnl : ¬ LeafW w ρ) : ν w A σ < ν w A ρ := by
  unfold ν
  simp [hl, hnl, Prod.Lex.toLex_lt_toLex]

theorem ν_lt_rows {σ ρ : Place} (hl : LeafW w σ) (hl' : LeafW w ρ)
    (hr : Key.rows (Place.path σ) < Key.rows (Place.path ρ)) : ν w A σ < ν w A ρ := by
  unfold ν
  simp [hl, hl', Prod.Lex.toLex_lt_toLex, hr]

theorem ν_lt_μ {σ ρ : Place} (hl : ¬ LeafW w σ) (hl' : ¬ LeafW w ρ) (hr : μ w A σ < μ w A ρ) :
    ν w A σ < ν w A ρ := by
  unfold ν
  simp [hl, hl', Prod.Lex.toLex_lt_toLex, hr]

theorem ν_eq {π π' : Place} (hl : LeafW w π' ↔ LeafW w π) (hμ : μ w A π' = μ w A π)
    (hr : Key.rows (Place.path π') = Key.rows (Place.path π)) : ν w A π' = ν w A π := by
  unfold ν
  by_cases h : LeafW w π
  · simp [h, hl.mpr h, hμ, hr]
  · have h' : ¬ LeafW w π' := fun h' => h (hl.mp h')
    simp [h, h', hμ]

/-- What the canonical place of a good place demands is good and below it in `ν`. -/
theorem demandStep_props (E : Env w A L) (hch : ClassChoice w ch) {ρ π σ : Place}
    (hg : GoodP w A ρ) (hc : Canon w ch 0 ρ π) (hd : Demands w π σ) :
    GoodP w A σ ∧ ν w A σ < ν w A ρ := by
  obtain ⟨c1, c2, c3, -⟩ := canon_props E hch hc
  obtain ⟨hg', hor⟩ := demands_props E (c1.mpr hg) hd
  refine ⟨hg', ?_⟩
  rcases hor with ⟨hr, hlt⟩ | ⟨hl, hnl⟩
  · have hnπ : ¬ LeafW w π := fun hL => leaf_noRead hL hr
    have hnρ : ¬ LeafW w ρ := fun hL => hnπ (c3.mpr hL)
    by_cases hl : LeafW w σ
    · exact ν_lt_leaf hl hnρ
    · exact ν_lt_μ hl hnρ (c2 ▸ hlt)
  · exact ν_lt_leaf hl (fun hL => hnl (c3.mpr hL))

/-- **One step of the demand from a good place goes to a good place below it in `ν`.** -/
theorem step_props (E : Env w A L) (hch : ClassChoice w ch) {ρ σ : Place} (hg : GoodP w A ρ)
    (h : Step w ch ρ σ) : GoodP w A σ ∧ ν w A σ < ν w A ρ := by
  rcases h with ⟨π, hc, hd⟩ | ⟨R, hm, hw⟩ | ⟨π, τ, hc, hq, hc'⟩
  · exact demandStep_props E hch hg hc hd
  · obtain ⟨hs, ⟨q, l, hq⟩, hrows⟩ := meets_props E hch hm
    obtain ⟨hg', hl, hk⟩ := walk_props E (toRoot_keys hs) hw
    refine ⟨hg', ?_⟩
    have hlt : Key.rows (Place.path σ) < Key.rows R := by
      subst hq
      rcases hk with ⟨n, hn⟩ | ⟨l', j, hn⟩
      · exact rows_lt_root_app hn
      · exact rows_lt_root_row hn
    by_cases hlρ : LeafW w ρ
    · exact ν_lt_rows hl hlρ (by omega)
    · exact ν_lt_leaf hl hlρ
  · obtain ⟨hgτ, hlt⟩ := demandStep_props E hch hg hc (.read (Ren.openRead_mayRead hq))
    obtain ⟨c1, c2, c3, c4⟩ := canon_props E hch hc'
    exact ⟨c1.mpr hgτ, (ν_eq c3 c2 c4).trans_lt hlt⟩

/-- **One step of the demand from a good place goes to finitely many places.** -/
theorem step_finite (E : Env w A L) (hch : ClassChoice w ch) {ρ : Place} (hg : GoodP w A ρ) :
    {σ | Step w ch ρ σ}.Finite := by
  have hO : ∀ π, Canon w ch 0 ρ π → {τ | OpenRead w π τ}.Finite := fun π hπ =>
    ((E.branch π ((canon_props E hch hπ).1.mpr hg)).1).subset fun _ hτ => Ren.openRead_mayRead hτ
  have hG : {σ | ∃ π τ, Canon w ch 0 ρ π ∧ OpenRead w π τ ∧ Canon w ch 0 τ σ}.Finite := by
    refine ((canon_finite 0 ρ).biUnion fun π hπ => (hO π hπ).biUnion fun τ _ =>
      canon_finite (w := w) (ch := ch) 0 τ).subset ?_
    rintro σ ⟨π, τ, hc, hq, hc'⟩
    exact Set.mem_biUnion hc (Set.mem_biUnion hq hc')
  refine ((((canon_finite 0 ρ).biUnion fun π hπ =>
      demands_finite E ((canon_props E hch hπ).1.mpr hg)).union
    ((meets_finite (Place.path ρ).length 0 ρ (by omega)).biUnion fun R hR =>
      walk_finite E (toRoot_keys (meets_props E hch hR).1))).union hG).subset ?_
  intro σ hσ
  rcases hσ with ⟨π, hc, hd⟩ | ⟨R, hm, hw⟩ | h3
  · exact Or.inl (Or.inl (Set.mem_biUnion hc hd))
  · exact Or.inl (Or.inr (Set.mem_biUnion hm hw))
  · exact Or.inr h3

end Demand

end Lemma.Ir
