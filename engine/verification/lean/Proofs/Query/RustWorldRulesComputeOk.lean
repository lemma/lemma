module
public import Proofs.Query.RustWorldRulesComputeR
public import Proofs.Query.RustWorldRulesSame
public import Proofs.Query.RustWorldRulesDemFind

/-! Part C9b of goal 5, run 16: the record that `World::compute` builds, from what each rule gives
at the map of the world it leaves, is that of `aCompute` at the map of the end, but for the order
and repeats of its lists (`compOk_model`). The maps of the rules agree with the map of the end on
the places each rule finishes (`recOf_agree`); the reads given to `elements` are a list with the
members of the reads of the end. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record

variable {w : World}

/-! ## The reads given to `elements` by their members -/

theorem passSrc_rd {π : Place} {rd rd' : List Place} (h : ∀ σ, σ ∈ rd ↔ σ ∈ rd') (σ : Place) :
    σ ∈ passSrc π rd ↔ σ ∈ passSrc π rd' := by
  simp only [passSrc, List.mem_filter, h]

theorem memberSrc_rd {R : Place → ARec} {π : Place} {rd rd' : List Place}
    (h : ∀ σ, σ ∈ rd ↔ σ ∈ rd') (σ : Place) :
    σ ∈ memberSrc w R π rd ↔ σ ∈ memberSrc w R π rd' := by
  unfold memberSrc
  split
  · simp only [List.mem_filter, decide_eq_true_eq, h]
  · exact Iff.rfl

theorem elemsFin_rd {R : Place → ARec} {π : Place} {rd rd' : List Place}
    (h : ∀ σ, σ ∈ rd ↔ σ ∈ rd') (σ : Place) :
    σ ∈ elemsFin w R π rd ↔ σ ∈ elemsFin w R π rd' := by
  unfold elemsFin memberFin
  split
  · simp only [List.mem_append, List.mem_cons, passSrc_rd h, memberSrc_rd h]
  · simp only [List.mem_append, passSrc_rd h]

/-- The places whose records `elements` adds. -/
noncomputable def srcL (w : World) (R : Place → ARec) (π : Place) (rd : List Place) :
    List Place :=
  passSrc π rd ++ memberSrc w R π rd ++ pickedSrc R π ++ endSrc R π ++ foundSrc R π

theorem srcL_rd {R : Place → ARec} {π : Place} {rd rd' : List Place}
    (h : ∀ σ, σ ∈ rd ↔ σ ∈ rd') (σ : Place) :
    σ ∈ srcL w R π rd ↔ σ ∈ srcL w R π rd' := by
  simp only [srcL, List.mem_append, passSrc_rd h, memberSrc_rd h]

theorem srcs_eq (R : Place → ARec) (π : Place) (rd : List Place) :
    srcs w R π rd = fallbackSrc w R π ++ srcL w R π rd := by
  simp only [srcs, srcL, List.append_assoc]

/-! ## The rep of a rule by its argument -/

theorem givenRep_same {π : Place} {A B : ARep} (h : ARep.Same A B) :
    ARep.Same (givenRep w π A) (givenRep w π B) := by
  unfold givenRep
  split
  · exact ARep.Same.join' _ h (ARep.Same.refl _)
  · exact h

theorem elementRep_same (R : Place → ARec) (π : Place) {A B : ARep} (h : ARep.Same A B) :
    ARep.Same (elementRep R π A) (elementRep R π B) := by
  have h1 : ARep.Same (if π.IsElement then ARep.join eqvV A topR else A)
      (if π.IsElement then ARep.join eqvV B topR else B) := by
    split
    · exact ARep.Same.join' _ h (ARep.Same.refl _)
    · exact h
  unfold elementRep
  split
  · exact joinForced_same R _ h1
  · exact h1

theorem pickRep_same (R : Place → ARec) (π : Place) {A B : ARep} (h : ARep.Same A B) :
    ARep.Same (pickRep R π A) (pickRep R π B) := by
  unfold pickRep
  split
  · split
    · exact joinForced_same R _ (ARep.Same.join' _ h (ARep.Same.refl _))
    · exact h
  · exact h

theorem bodyRep_same (R : Place → ARec) (π : Place) {A B : ARep} (h : ARep.Same A B) :
    ARep.Same (bodyRep R π A) (bodyRep R π B) := by
  unfold bodyRep
  split
  · split
    · refine ARep.Same.join' _ ?_ (ARep.Same.refl _)
      split
      · exact ARep.Same.join' _ h (ARep.Same.refl _)
      · exact h
    · exact h
  · exact h

theorem listsOf_same : ∀ {A B : ARep}, ARep.Same A B → ∀ v, v ∈ listsOf A ↔ v ∈ listsOf B
  | .top _, .top _, _, _ => by simp [listsOf]
  | .single _, .single _, _, _ => by simp [listsOf]
  | .plain _ _, .plain _ _, h, v => h.2.1 v
  | .top _, .single _, h, _ | .top _, .plain _ _, h, _ | .single _, .top _, h, _
  | .single _, .plain _ _, h, _ | .plain _ _, .top _, h, _ | .plain _ _, .single _, h, _ => h.elim

theorem elemsOfVals_same {A B : ARep} (h : ARep.Same A B) (t : Thunk) :
    t ∈ elemsOfVals (listsOf A) ↔ t ∈ elemsOfVals (listsOf B) := by
  simp only [mem_elemsOfVals, listsOf_same h]

theorem isTop_eq_true_iff {A : ARep} : A.isTop = true ↔ ∃ P, A = .top P := by
  cases A <;> simp [ARep.isTop]

/-! ## The record -/

/-- The reads of the rules as they come: those of the abstract step, of a supplied value, and of
`element_rules`, `pick_rules`, `body_rules` and `key_rules` at the maps of the worlds they leave. -/
def RdOf (w : World) (rds : List Place) (RE RP RB RK : Place → ARec) (π σ : Place) : Prop :=
  ((((σ ∈ rds ∨ SupRead w π σ) ∨ σ ∈ elemReads RE π) ∨ σ ∈ pickReads RP π) ∨
    σ ∈ bodyReads RB π) ∨ KeyRd w RK π σ

/-- **The reads of the rules are those of `readsOf`** at a later map `R` that agrees with the map
of each rule on the places it finishes. -/
theorem rdOf_iff {π : Place} {rds ps : List Place} {R RE RP RB RK : Place → ARec}
    (hE : ∀ ρ ∈ elemFin RE π, R ρ = RE ρ) (hP : ∀ ρ ∈ pickFin RP π, R ρ = RP ρ)
    (hB : ∀ ρ ∈ bodyFin RB π, R ρ = RB ρ) (hK : ∀ ρ ∈ keyFin π, R ρ = RK ρ)
    (hKz : KeyExact w R π) (hsup : ∀ σ, SupRead w π σ → σ ∈ ps) (σ : Place) :
    RdOf w rds RE RP RB RK π σ ↔ σ ∈ readsOf w rds (urOf w π ps) R π := by
  obtain ⟨-, eER, -⟩ := elem_congr hE
  obtain ⟨-, ePR, -⟩ := pick_congr hP
  obtain ⟨-, eBR, -, -⟩ := body_congr hB
  unfold RdOf readsOf urOf
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, eER, ePR, eBR,
    ← keyRd_iff hKz, keyRd_congr hK]
  constructor
  · rintro (((((h | h) | h) | h) | h) | h)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hsup σ h, h⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rintro (((((h | ⟨-, h⟩) | h) | h) | h) | h)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-- **The record of `compute` from those of its rules.** `R` is the map of the end, `RG`, `RE`,
`RP`, `RB`, `RK` those of `given_rules`, `element_rules`, `pick_rules`, `body_rules`, `key_rules`,
each agreeing with `R` on the places that rule finishes. -/
theorem compOk_model {π : Place} {C : ARep} {rds rd ps : List Place}
    {R RG RE RP RB RK : Place → ARec} {CG CE CP CB : ARep}
    (hG : ∀ ρ ∈ fallbackFin w π, R ρ = RG ρ) (hE : ∀ ρ ∈ elemFin RE π, R ρ = RE ρ)
    (hP : ∀ ρ ∈ pickFin RP π, R ρ = RP ρ) (hB : ∀ ρ ∈ bodyFin RB π, R ρ = RB ρ)
    (hK : ∀ ρ ∈ keyFin π, R ρ = RK ρ) (hKz : KeyExact w R π)
    (hsup : ∀ σ, SupRead w π σ → σ ∈ ps)
    (hrd : ∀ σ, σ ∈ rd ↔ RdOf w rds RE RP RB RK π σ)
    (sG : ARep.Same CG (givenRep w π C)) (sE : ARep.Same CE (elementRep RE π CG))
    (sP : ARep.Same CP (pickRep RP π CE)) (sB : ARep.Same CB (bodyRep RB π CP)) :
    ARep.Same CB (aComputeRep w C R π) ∧
    (∀ σ, σ ∈ rd ↔ σ ∈ readsOf w rds (urOf w π ps) R π) ∧
    (∀ t, ((((False ∨ t ∈ suppliedEls w π ∨ t ∈ givenRowsEls w C π ∨
        ∃ ρ ∈ fallbackSrc w RG π, t ∈ (RG ρ).elems) ∨ t ∈ mapEls RB π) ∨
        t ∈ elemsOfVals (listsOf CB)) ∨ ∃ ρ ∈ srcL w R π rd, t ∈ (R ρ).elems) ↔
      t ∈ (aCompute w C rds (urOf w π ps) R π).elems) ∧
    (∀ σ, (((False ∨ ∃ ρ ∈ fallbackSrc w RG π, σ ∈ (RG ρ).families) ∨
        ∃ ρ ∈ srcL w R π rd, σ ∈ (R ρ).families) ∨
        ((∃ P, CB = .top P) ∧ ¬ QueryDepthW.Family.RowsGiven w π) ∧ σ = π) ↔
      σ ∈ (aCompute w C rds (urOf w π ps) R π).families) := by
  obtain ⟨-, -, eEA⟩ := elem_congr hE
  obtain ⟨-, -, ePA⟩ := pick_congr hP
  obtain ⟨-, -, eBM, eBA⟩ := body_congr hB
  have eF := fallback_congr hG
  -- the rep
  have hrep : ARep.Same CB (aComputeRep w C R π) := by
    unfold aComputeRep
    rw [eBA, ePA, eEA]
    exact ARep.Same.trans' sB (bodyRep_same RB π (ARep.Same.trans' sP (pickRep_same RP π
      (ARep.Same.trans' sE (elementRep_same RE π sG)))))
  have hrd' : ∀ σ, σ ∈ rd ↔ σ ∈ readsOf w rds (urOf w π ps) R π := fun σ =>
    (hrd σ).trans (rdOf_iff hE hP hB hK hKz hsup σ)
  have hfb : ∀ ρ ∈ fallbackSrc w RG π, R ρ = RG ρ := fun ρ hρ => hG ρ (fallbackSrc_sub hρ)
  refine ⟨hrep, hrd', fun t => ?_, fun σ => ?_⟩
  · simp only [aCompute, directEls, List.mem_append, List.mem_flatMap, srcs_eq, eF, eBM]
    rw [← elemsOfVals_same hrep t]
    constructor
    · rintro ((((h | h | h | ⟨ρ, hρ, ht⟩) | h) | h) | ⟨ρ, hρ, ht⟩)
      · exact h.elim
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inr ⟨ρ, Or.inl hρ, (hfb ρ hρ).symm ▸ ht⟩
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨ρ, Or.inr ((srcL_rd hrd' ρ).mp hρ), ht⟩
    · rintro ((((h | h) | h) | h) | ⟨ρ, hρ | hρ, ht⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr ⟨ρ, hρ, hfb ρ hρ ▸ ht⟩)))))
      · exact Or.inr ⟨ρ, (srcL_rd hrd' ρ).mpr hρ, ht⟩
  · have htop : (aComputeRep w C R π).isTop = true ↔ ∃ P, CB = .top P := by
      rw [isTop_eq_true_iff]; exact (ARep.Same.top_iff hrep).symm
    simp only [aCompute, List.mem_append, List.mem_flatMap, srcs_eq, eF]
    constructor
    · rintro (((h | ⟨ρ, hρ, hσ⟩) | ⟨ρ, hρ, hσ⟩) | ⟨⟨ht, hng⟩, rfl⟩)
      · exact h.elim
      · exact Or.inl ⟨ρ, Or.inl hρ, (hfb ρ hρ).symm ▸ hσ⟩
      · exact Or.inl ⟨ρ, Or.inr ((srcL_rd hrd' ρ).mp hρ), hσ⟩
      · right
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨htop.mpr ht, hng⟩)]
        exact List.mem_singleton_self _
    · rintro (⟨ρ, hρ | hρ, hσ⟩ | h)
      · exact Or.inl (Or.inl (Or.inr ⟨ρ, hρ, hfb ρ hρ ▸ hσ⟩))
      · exact Or.inl (Or.inr ⟨ρ, (srcL_rd hrd' ρ).mpr hρ, hσ⟩)
      · split at h
        · next hc =>
          rw [List.mem_singleton] at h
          exact Or.inr ⟨⟨htop.mp hc.1, hc.2⟩, h⟩
        · exact (List.not_mem_nil h).elim

/-! ## The reads of the rules are demanded -/

section Dem

variable {nodes : List ir.program.Node} {wid : Bool} {T : List Key}

open Lemma.Ir.OutcomeReach in
/-- A pending element of the list of an unknown element (`MayRead'.element`). -/
theorem elemReads_demands {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (h : WorldRep nodes heap W w wid ps T) {π σ : Place}
    (hσ : σ ∈ elemReads (recOf nodes W heap ps) π) : Demands w π σ := by
  unfold elemReads at hσ
  split at hσ
  · next lp he =>
    obtain ⟨-, e, Ψ', rfl, ht⟩ := pending_of_recOf h hσ
    obtain ⟨k, l, Ψ, op, hx, hk, rfl⟩ := elemList?_spec he
    obtain ⟨Φ, x⟩ := π
    simp only at hx hk
    subst hx
    exact .read (.element hk ht)
  · simp at hσ

/-- A read of `key_rules` (`KeyRd`): a pending element of a `Top` list of `unique`/`index`
(`MayRead'.keyElem`) or a place of the key of an instance an element forces to
(`MayRead'.keyPlace`). -/
theorem keyRd_demands {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (h : WorldRep nodes heap W w wid ps T) {π σ : Place}
    (hσ : KeyRd w (recOf nodes W heap ps) π σ) : Demands w π σ := by
  obtain ⟨Φ, x⟩ := π
  obtain ⟨l, hk, ht, t, htm, hF⟩ := hσ
  dsimp only at hk ht htm
  have hx : x = .unique l ∨ x = .index l := by
    cases x <;> simp only [keyList?, reduceCtorEq, Option.some.injEq] at hk <;> subst hk <;> simp
  obtain ⟨o₁, h₁, hp⟩ := present_of_recOf h ht
  have hte : ElemFrom w ⟨Φ, l⟩ t := by
    rcases recOf_cases h ⟨Φ, l⟩ with h0 | hA
    · rw [h0] at htm; simp [noRec] at htm
    · exact (hA.elems _).mpr (Or.inl htm)
  rcases hF with hρ | ⟨J, kps, hj, hkp, hσ⟩
  · cases t with
    | ready v => simp [pendingPlace] at hρ
    | pending e Ψ =>
      simp only [pendingPlace, Option.toList_some, List.mem_singleton] at hρ
      subst hρ
      exact .read (.keyElem hx h₁ hp hte)
  · exact .read (.keyPlace hx h₁ hp hte hj hkp hσ)

/-- A read of a unit that a supplied value names (`MayRead'.supplied`). -/
theorem supRead_demands {π σ : Place} (h : SupRead w π σ) : Demands w π σ := by
  obtain ⟨Φ, l, fb, D, m, rv, f, rs, rfl, hb, hD, hm, hr, hsh, hf, hu, hρ⟩ := h
  exact .read (.supplied hb hD hm hr hsh hf hu hρ)

/-- A read of the abstract step (`StepHyp`: an `AStepOwn` read). -/
theorem stepHyp_own {π : Place} {C : ARep} {rds : List Place} (h : StepHyp w π C rds)
    {σ : Place} (hσ : σ ∈ rds) : MayReadOwn w π σ := by
  obtain ⟨-, -, -, -, -, h5⟩ := h
  obtain ⟨M, rs, o, hA, hV, hρ⟩ := h5 σ hσ
  exact .step hA hV hρ

theorem stepHyp_demands {π : Place} {C : ARep} {rds : List Place} (h : StepHyp w π C rds)
    {σ : Place} (hσ : σ ∈ rds) : Demands w π σ :=
  .read (mayReadOwn_mayRead (stepHyp_own h hσ))

open Lemma.Ir.OutcomeReach in
/-- **Every read of the rules is demanded** at a reached place, each rule's reads against the map
of the world it leaves. -/
theorem rdOf_demands {A : Annotations} {π : Place} (hπ : Reached w A π)
    {C : ARep} {rds : List Place} (hS : StepHyp w π C rds)
    {WE WP WB WK : eval.query.world.World} {hE hP hB hK : eval.heap.Heap}
    {psE psP psB psK : List Place} (rE : WorldRep nodes hE WE w wid psE T)
    (rP : WorldRep nodes hP WP w wid psP T) (rB : WorldRep nodes hB WB w wid psB T)
    (rK : WorldRep nodes hK WK w wid psK T) (σ : Place)
    (hσ : RdOf w rds (recOf nodes WE hE psE) (recOf nodes WP hP psP) (recOf nodes WB hB psB)
      (recOf nodes WK hK psK) π σ) : Demands w π σ := by
  rcases hσ with ((((h | h) | h) | h) | h) | h
  · exact stepHyp_demands hS h
  · exact supRead_demands h
  · exact elemReads_demands rE h
  · exact pickErr_demands rP hπ (Or.inr h)
  · refine bodyErr_demands rB hπ ?_
    unfold bodyReads at h
    split at h
    · next l b hb =>
      split at h
      · next ht =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact ⟨l, b, hb, Or.inl rfl⟩
        · exact ⟨l, b, hb, Or.inr ⟨ht, rfl⟩⟩
      · simp at h
    · simp at h
  · exact keyRd_demands rK h

end Dem

end Lemma.Link.QueryWorld
