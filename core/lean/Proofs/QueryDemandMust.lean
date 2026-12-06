module
public import Proofs.QueryDemandStep

/-! What `must` needs (part B3a): the places that the rules of `Must` need at a good place are
finitely many good places below it (`mustNeeds_finite`, `mustNeeds_props`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Demand

open Ren QueryDepthW QueryDepthW.Rank

variable {w : World} {A : Annotations} {L : Limits}

/-- A part that `must` needs for every operand: the list of a list operator, or a part of an
operator that is no list operator, no `given`, no size and no application. -/
theorem strict_part {e p : Expr} (hp : p ∈ e.strictParts) :
    (∃ b, e.bodyOp? = some (p, b)) ∨
      (p ∈ e.parts ∧ e.bodyOp? = none ∧ ¬ e.IsGiven ∧ (∀ m u, e ≠ .sizeOf m u) ∧
        ∀ f n args, e ≠ .apply f n args) := by
  cases e <;> simp_all [Expr.strictParts, Expr.parts, Expr.bodyOp?, Expr.IsGiven]

/-- A part of a good place that is no list operator, no `given`, no size and no application is good
and below it. -/
theorem part_props (E : Env w A L) {Φ : Frame} {e p : Expr} (hg : GoodP w A ⟨Φ, e⟩)
    (hp : p ∈ e.parts) (hn : e.bodyOp? = none) (hgv : ¬ e.IsGiven)
    (hse : ∀ m u, e ≠ .sizeOf m u) (hap : ∀ f n args, e ≠ .apply f n args) :
    GoodP w A ⟨Φ, p⟩ ∧ μ w A ⟨Φ, p⟩ < μ w A ⟨Φ, e⟩ := by
  have h := part_lt E.hyp hp hn hgv hse hg.inv.1 (not_leaf hap hgv)
  exact ⟨goodP_same hg h.1, h.2⟩

/-- The member that a name of a good place reads is good and below it (as `RKR.stepR_name`). -/
theorem name_props (E : Env w A L) {Φ : Frame} {l : Nat} {D : Definition} {m : MemberDecl}
    (hg : GoodP w A ⟨Φ, .name l⟩)
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m) :
    GoodP w A ⟨Φ.instance.frame l, m.expr⟩ ∧
      μ w A ⟨Φ.instance.frame l, m.expr⟩ < μ w A ⟨Φ, .name l⟩ := by
  have hR := E.hyp.setup.planned.haccepted.hranked
  obtain ⟨ht, hF⟩ := hg.inv
  obtain ⟨r0, l0, h0⟩ := ht
  obtain ⟨_, _, _, _, _, _, _, hFT, _⟩ := tiedW_inv (by simp) h0
  obtain ⟨-, hiT, -, -⟩ := TS.frameW_inv hFT
  obtain ⟨hgm, htm⟩ := member_good E.hyp (RKR.goodF_inst hF) hiT hD hm
  refine ⟨hgm, mu_lt ⟨r0, l0, h0⟩ (not_leaf (by simp) (by simp [Expr.IsGiven])) fun r l' h => ?_⟩
  obtain ⟨_, _, _, _, a, hd, hocc, _, h1, h2⟩ := tiedW_inv (by simp) h
  have hb := (hocc.ranked hR).name_inv
  rw [hocc.definition, hd] at hb
  refine ⟨_, _, htm, ?_⟩
  subst h1 h2
  rcases hb with hb | ⟨hb1, hb2⟩
  · exact Or.inl hb
  · exact Or.inr (Or.inr (Or.inl ⟨hb1, rfl, hb2⟩))

/-- **What `must` needs at a good place is good and below it.** -/
theorem mustNeeds_props (E : Env w A L) {π σ : Place} (hg : GoodP w A π) (h : MustNeeds w π σ) :
    GoodP w A σ ∧ μ w A σ < μ w A π := by
  cases h with
  | @bound Φ Φ' l fb e hb =>
    obtain ⟨e', Ψ, he, hgA, hrk⟩ := RKP.goodI_arg (RKP.goodF_inst hg.inv.2) hb
    cases he
    have hnl : ¬ LeafW w ⟨Φ, .given l fb⟩ := fun hL => by
      rw [(RKP.leaf_given hL).1] at hb
      cases hb
    exact ⟨hgA, RKP.good_lt_given E.hyp hg hnl hgA hrk⟩
  | «name» hD hm => exact name_props E hg hD hm
  | binder ht _ =>
    obtain ⟨jj, op, hb, -⟩ := TS.binders_getElem ht
    obtain ⟨κ, htt, hlt⟩ := RKR.binder_below E.hyp hg hb
    cases htt with
    | pending hgp hle => exact ⟨hgp, lt_of_le_of_lt hle hlt⟩
  | and hp =>
    exact part_props E hg hp rfl (by simp [Expr.IsGiven]) (by simp) (by simp)
  | or hp =>
    exact part_props E hg hp rfl (by simp [Expr.IsGiven]) (by simp) (by simp)
  | choose hp =>
    refine part_props E hg ?_ rfl (by simp [Expr.IsGiven]) (by simp) (by simp)
    simp only [Expr.parts, List.mem_cons, List.mem_flatMap]
    rcases hp with rfl | ⟨b, hb, h1 | h1⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b, hb, by simp [h1]⟩
    · exact Or.inr ⟨b, hb, by simp [h1]⟩
  | strict hp =>
    rcases strict_part hp with ⟨b, hb⟩ | ⟨hp', hn, hgv, hse, hap⟩
    · exact E.ranked.operand hg (Or.inl (by simp [hb]))
    · exact part_props E hg hp' hn hgv hse hap
  | operand => exact E.ranked.project hg
  | member hj hD hm =>
    have hgo := (E.ranked.project hg).1
    have hjI := RKR.goodI_of (E.ranked.out hgo hj _ rfl)
    exact RKR.project_lt E.hyp hg hj hjI hD hm

/-- The members that a projection may read: of every instance its operand may be. -/
def MemberPlaces (w : World) (Φ : Frame) (e : Expr) (l : Nat) : Set Place :=
  ⋃ j ∈ {j | MayOut w ⟨Φ, e⟩ (.val (.inst j))},
    {σ : Place | ∃ D m, w.ctx.prog.definitions[j.definition]? = some D ∧ D.member l = some m ∧
      σ = ⟨j.frame l, m.expr⟩}

/-- The places that `must` needs at a place without reading an outcome. -/
def NeedSet (π : Place) : Set Place :=
  {σ | ∃ p ∈ π.expr.parts ++ π.expr.strictParts, σ = ⟨π.frame, p⟩}

theorem needSet_finite (π : Place) : (NeedSet π).Finite := by
  refine ((π.expr.parts ++ π.expr.strictParts).finite_toSet.image
    (fun p => (⟨π.frame, p⟩ : Place))).subset ?_
  rintro σ ⟨p, hp, rfl⟩
  exact ⟨p, hp, rfl⟩

/-- **What `must` needs at a good place is finitely many places.** -/
theorem mustNeeds_finite (E : Env w A L) {π : Place} (hg : GoodP w A π) :
    {σ | MustNeeds w π σ}.Finite := by
  obtain ⟨Φ, x⟩ := π
  have hbound : {σ : Place | ∃ l fb e Φ', x = .given l fb ∧
      Φ.instance.argument l = some (.pending e Φ') ∧ σ = ⟨Φ', e⟩}.Finite := by
    refine Set.Subsingleton.finite ?_
    rintro σ ⟨l, fb, e, Φ', rfl, h1, rfl⟩ σ' ⟨l', fb', e', Φ'', h0, h2, rfl⟩
    cases h0
    rw [h1] at h2
    cases h2
    rfl
  have hname : {σ : Place | ∃ l D m, x = .name l ∧
      w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
      σ = ⟨Φ.instance.frame l, m.expr⟩}.Finite := by
    refine Set.Subsingleton.finite ?_
    rintro σ ⟨l, D, m, rfl, h1, h2, rfl⟩ σ' ⟨l', D', m', h0, h3, h4, rfl⟩
    cases h0
    rw [h1] at h3
    cases h3
    rw [h2] at h4
    cases h4
    rfl
  have hbinder : {σ : Place | ∃ i e Φ', x = .binder i ∧ Φ.binders[i]? = some (.pending e Φ') ∧
      σ = ⟨Φ', e⟩}.Finite := by
    refine Set.Subsingleton.finite ?_
    rintro σ ⟨i, e, Φ', rfl, h1, rfl⟩ σ' ⟨i', e', Φ'', h0, h2, rfl⟩
    cases h0
    rw [h1] at h2
    cases h2
    rfl
  have hmember : {σ : Place | ∃ e l ds ty, x = .project e l ds ty ∧ σ ∈ MemberPlaces w Φ e l}.Finite := by
    by_cases hx : ∃ e l ds ty, x = .project e l ds ty
    · obtain ⟨e, l, ds, ty, rfl⟩ := hx
      have hgo := (E.ranked.project hg).1
      refine (Set.Finite.biUnion (t := fun j : Instance => {σ : Place | ∃ D m,
          w.ctx.prog.definitions[j.definition]? = some D ∧ D.member l = some m ∧
          σ = ⟨j.frame l, m.expr⟩}) ((E.branch _ hgo).2.2.1) fun j _ => ?_).subset ?_
      · refine Set.Subsingleton.finite ?_
        rintro σ ⟨D, m, h1, h2, rfl⟩ σ' ⟨D', m', h3, h4, rfl⟩
        rw [h1] at h3
        cases h3
        rw [h2] at h4
        cases h4
        rfl
      · rintro σ ⟨e', l', ds', ty', h0, hσ⟩
        cases h0
        exact hσ
    · refine Set.finite_empty.subset ?_
      rintro σ ⟨e, l, ds, ty, h0, -⟩
      exact hx ⟨e, l, ds, ty, h0⟩
  refine ((((((needSet_finite ⟨Φ, x⟩).union hbound).union hname).union hbinder).union
    hmember)).subset ?_
  intro σ h
  cases h with
  | bound hb => exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, _, _, _, rfl, hb, rfl⟩)))
  | «name» hD hm => exact Or.inl (Or.inl (Or.inr ⟨_, _, _, rfl, hD, hm, rfl⟩))
  | binder ht _ => exact Or.inl (Or.inr ⟨_, _, _, rfl, ht, rfl⟩)
  | and hp => exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, by simp [Expr.parts, hp], rfl⟩)))
  | or hp => exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, by simp [Expr.parts, hp], rfl⟩)))
  | choose hp =>
    refine Or.inl (Or.inl (Or.inl (Or.inl ⟨_, ?_, rfl⟩)))
    simp only [Expr.parts, List.mem_append, List.mem_cons, List.mem_flatMap]
    rcases hp with rfl | ⟨b, hb, h1 | h1⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨b, hb, by simp [h1]⟩)
    · exact Or.inl (Or.inr ⟨b, hb, by simp [h1]⟩)
  | strict hp =>
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, List.mem_append_right _ hp, rfl⟩)))
  | operand =>
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, by simp [Expr.parts], rfl⟩)))
  | member hj hD hm => exact Or.inr ⟨_, _, _, _, rfl, Set.mem_biUnion hj ⟨_, _, hD, hm, rfl⟩⟩

end Demand

end Lemma.Ir
