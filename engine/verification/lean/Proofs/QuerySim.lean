module
public import Proofs.QuerySim2
public import Proofs.QuerySimP8Rows
public import Proofs.QuerySimElem

/-! The simulation of one world in another: what a place of a source world may
be, read and hold is covered at every related place of a target world, when the two worlds agree on
the keys that the source consults (`SimAgree`). One mutual structural recursion over the source
derivations; the cases are in `QuerySim1.lean` and `QuerySim2.lean`. Then the corollaries for
`Pending` and `Reaches`, and the keys on which the pairs of worlds of Covering, Shrinking and
Unavoidable agree. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QuerySim

open QuerySimStepBasic QuerySimStepList

theorem prel_mk {w : World} {Φ : Frame} {e : Expr} {π₂ : Place} (h : PRel w ⟨Φ, e⟩ π₂) :
    ∃ Ψ, π₂ = ⟨Ψ, e⟩ ∧ FRel w Φ Ψ := by
  obtain ⟨Ψ, e₂⟩ := π₂
  obtain ⟨he, hΦ⟩ := h
  simp only at he hΦ
  subst he
  exact ⟨Ψ, rfl, hΦ⟩

/-- `unique` and `index` of a list that may have a `present` source read the list. -/
theorem keyList_read {w : World} {Φ : Frame} {x l : Expr} {o₁ : Outcome}
    (hx : x = .unique l ∨ x = .index l) (h₁ : MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent) :
    MayRead' w ⟨Φ, x⟩ ⟨Φ, l⟩ := by
  have hn := hasPresent_noValue hp
  have hne : ∀ k, x ≠ .binder k := by
    rcases hx with rfl | rfl <;> intro k h <;> cases h
  have hs : Step w.ctx (memo1 ⟨Φ, l⟩ o₁) ⟨Φ, x⟩ [⟨Φ, l⟩] o₁ := by
    rcases hx with rfl | rfl
    · exact Step.uniqueNone (memo1_self _ _) hn
    · exact Step.indexNone (memo1_self _ _) hn
  have hxb : x.bodyOp? = none := by rcases hx with rfl | rfl <;> rfl
  exact MayRead'.step (p5_stepN hs hne hxb) (memo1_hr h₁ _) (by simp)

/-- `MayRead'.supplied`: the target supplies the same value, or may yet supply the key. -/
theorem supplied_read {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) {Φ Ψ : Frame} {l : Nat}
    {fb : Option Expr} {D : Definition} {m : MemberDecl} {rv : ReqVal}
    {f : Key × Nat × Nat × Int} {rs : List Place} {ρ : Place}
    (hag : LocalAgree w₁ w₂ O₁ O₂ ⟨Φ, .given l fb⟩) (hΦ : FRel w₂ Φ Ψ)
    (hb : Φ.instance.argument l = none)
    (hD : w₁.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hr : w₁.ctx.req (Φ.keyOf l) = some rv) (hsh : Shape w₁.ctx Φ.instance.definition l m.ty rv)
    (hf : rv.Names f) (hu : ∃ rs', UnitReads w₂ f rs' ∧ ∀ r ∈ rs, ∃ r' ∈ rs', PRel w₂ r r')
    (hρ : ρ ∈ rs) : ∃ ρ₂, PRel w₂ ρ ρ₂ ∧ MayRead' w₂ ⟨Ψ, .given l fb⟩ ρ₂ := by
  have hb₂ := (IRel.argument_none (FRel.instance hΦ) l) hb
  have hD₂ := def_sim hW (FRel.instance hΦ) hD
  have hsh₂ : Shape w₂.ctx Ψ.instance.definition l m.ty rv := by
    rw [IRel.definition (FRel.instance hΦ)]
    exact Shape.congr hW.prog hW.ann hsh
  have h0 : Segment.position 0 ∉ Φ.keyOf l :=
    QuerySimGiven.no_zero_of_req hW.intake₁ (by rw [hr]; simp)
  obtain ⟨rs', hu₂, hrr⟩ := hu
  obtain ⟨ρ₂, hρ₂, hpr⟩ := hrr ρ hρ
  rcases (hag.keys _ (QuerySimGiven.consults_key (fb := fb) hb h0)).2 with heq | ⟨-, ho⟩
  · have hr₂ : w₂.ctx.req (Φ.keyOf l) = some rv := by rw [← heq, hr]
    have hK2 : Ψ.keyOf l = Φ.keyOf l :=
      Key.Gen.eq_of_req (rest := []) hW.intake₂ (FRel.keyOf hΦ l) (by simp [hr₂])
    exact ⟨ρ₂, hpr, .supplied hb₂ hD₂ hm (by rw [hK2]; exact hr₂) hsh₂ hf hu₂ hρ₂⟩
  · have hs₂ : w₂.Supplies Ψ l := hW.supplies hag hb hΦ (Lemma.Ir.QueryFinitePattern.finP_matches_self h0) ho
    have hA := AStep.openReads (M := fun _ => none) (fb := fb) hb₂ hD₂ hm hs₂ hsh₂ hf hu₂
    exact ⟨ρ₂, hpr, .step hA (fun r _ x hx => by cases hx) hρ₂⟩

theorem ready_fcov {w : World} {v : Value} {t₂ : Thunk} (ht : TRel w (.ready v) t₂) :
    ForceCovered w t₂ (.val v) := by
  cases ht with
  | same => exact Or.inl ⟨_, .ready, ORel.refl w _⟩
  | ready h => exact Or.inl ⟨_, .ready, .val h⟩

theorem pending_fcov {w : World} {e : Expr} {Ψ : Frame} {t₂ : Thunk} {o : Outcome}
    (h : ∀ Ψ₂, FRel w Ψ Ψ₂ → Covered w ⟨Ψ₂, e⟩ o) (ht : TRel w (.pending e Ψ) t₂) :
    ForceCovered w t₂ o := by
  cases ht with
  | same => exact Or.inr ⟨e, Ψ, rfl, h Ψ .same⟩
  | pending hF => exact Or.inr ⟨e, _, rfl, h _ hF⟩

theorem mem_take_eps {op e : Expr} {Φ : Frame} {ts : List Thunk} {k k' : Nat} {t : Thunk}
    (ht : ts[k']? = some t) (hk : k' < k + 1) {pre rt : List Place} :
    (⟨Φ.extend op t (k' + 1), e⟩ : Place) ∈
      (pre ++ elementPlaces op Φ (ts.take (k + 1)) e) ++ rt := by
  have := elementPlaces_mem (op := op) (e := e) (Φ := Φ) (take_get ht hk)
  simp [this]

/-- The rule of a list operator whose list may have no value: its outcome. -/
theorem p8_noneStep {w : World} {Ψ : Frame} {x l b : Expr} (hb : x.bodyOp? = some (l, b)) :
    ¬ w.Changes ⟨Ψ, l⟩ → ∀ o', o'.NoValue → AStep w (memo1 ⟨Ψ, l⟩ o') ⟨Ψ, x⟩ [⟨Ψ, l⟩] o' := by
  intro hch o' hn
  have hne : ∀ k, x ≠ .binder k := by
    intro k h
    subst h
    simp [Expr.bodyOp?] at hb
  cases x <;> simp only [Expr.bodyOp?, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hb
  all_goals obtain ⟨rfl, rfl⟩ := hb
  all_goals first
    | exact p5_step (Step.mapNone (memo1_self _ _) hn) hne rfl hch
    | exact p5_step (Step.filterNone (memo1_self _ _) hn) hne rfl hch
    | exact p5_step (Step.sortNone (memo1_self _ _) hn) hne rfl hch
    | exact p5_step (Step.findNone (memo1_self _ _) hn) hne rfl hch
    | exact p5_step (Step.anyNone (memo1_self _ _) hn) hne rfl hch
    | exact p5_step (Step.allNone (memo1_self _ _) hn) hne rfl hch
    | exact p5_step (Step.sumNone (memo1_self _ _) hn) hne rfl hch
    | exact p5_step (Step.productNone (memo1_self _ _) hn) hne rfl hch

/-- A list operator whose source list may change may have a `present` source at a related target
place, and reads the related list there. -/
theorem p8_changing {w₁ w₂ : World} {Φ Ψ : Frame} {e l b : Expr} (hb : e.bodyOp? = some (l, b))
    (hc : w₁.Changes ⟨Φ, l⟩) (hok : SimOkS w₁ w₂ ⟨Φ, e⟩) (hΦ : FRel w₂ Φ Ψ) :
    MayBePresent w₂ ⟨Ψ, e⟩ ∧ MayRead' w₂ ⟨Ψ, e⟩ ⟨Ψ, l⟩ :=
  pres_setupC (hok.2 Φ e l b .here hb hc Ψ hΦ) hb (p8_noneStep hb)

/-- A projection reads its operand whenever it reads. -/
theorem project_reads_operand {w : World} {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat}
    {ty : Ty} {ρ : Place} (h : MayRead' w ⟨Φ, .project e l ds ty⟩ ρ) :
    MayRead' w ⟨Φ, .project e l ds ty⟩ ⟨Φ, e⟩ := by
  cases h with
  | step hA hr hρ =>
    cases hA with
    | step hs hne hc =>
      cases hs with
      | project hje hD hm hM =>
        exact MayRead'.step (AStep.step (Step.project hje hD hm hM) hne hc) hr
          List.mem_cons_self
      | projectNone hje hn =>
        exact MayRead'.step (AStep.step (Step.projectNone hje hn) hne hc) hr
          List.mem_cons_self
    | member hj hD hm hM => exact MayRead'.step (AStep.member hj hD hm hM) hr List.mem_cons_self
    | keys hx => rcases hx with ⟨h0, -⟩ | ⟨h0, -⟩ <;> cases h0
  | listOf hb => simp [Expr.bodyOp?] at hb
  | body hb => simp [Expr.bodyOp?] at hb
  | pick hx => simp [Expr.picksFrom?] at hx
  | keyElem hx => rcases hx with h0 | h0 <;> cases h0
  | keyPlace hx => rcases hx with h0 | h0 <;> cases h0

/-- What the rule of a projection reads is covered at every target place it becomes, when the
operand is and the places it reads with an outcome are. -/
theorem project_read_cov {w₁ w₂ : World} {M : Memo} {π : Place} {e : Expr} {l : Nat}
    {ds : Finset Nat} {ty : Ty} {rs : List Place} {o : Outcome} {ρ : Place}
    (hx : π.expr = .project e l ds ty) (hA : AStep w₁ M π rs o) (hc : HCov w₂ M rs) (hρ : ρ ∈ rs)
    (hop : ∀ ρ₂, PRel w₂ ⟨π.frame, e⟩ ρ₂ → ∃ o, Covered w₂ ρ₂ o) :
    ∀ ρ₂, PRel w₂ ρ ρ₂ → ∃ o, Covered w₂ ρ₂ o := by
  intro ρ₂ hp
  obtain ⟨Φ, x⟩ := π
  simp only at hx hop
  subst hx
  cases hA with
  | step hs _ _ =>
    cases hs with
    | project hje hD hm hM =>
      rcases List.mem_cons.mp hρ with rfl | hρ
      · exact hop ρ₂ hp
      · rw [List.mem_singleton.mp hρ] at hp
        exact ⟨_, hc _ (List.mem_cons_of_mem _ List.mem_cons_self) _ hM ρ₂ hp⟩
    | projectNone hje hn =>
      rw [List.mem_singleton.mp hρ] at hp
      exact hop ρ₂ hp
  | member hj hD hm hM =>
    rcases List.mem_cons.mp hρ with rfl | hρ
    · exact hop ρ₂ hp
    · rw [List.mem_singleton.mp hρ] at hp
      exact ⟨_, hc _ (List.mem_cons_of_mem _ List.mem_cons_self) _ hM ρ₂ hp⟩
  | keys hx => rcases hx with ⟨h0, -⟩ | ⟨h0, -⟩ <;> cases h0

end QuerySim

open QuerySim QuerySimStepBasic QuerySimStepList

/-! ## The simulation -/

mutual

theorem sim_mayOut {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) (hnf : SimNoFallback w₂ O₂) {π₁ : Place}
    {o : Outcome} (h : MayOut w₁ π₁ o) (hag : SimAgree w₁ w₂ O₁ O₂ π₁) (hok : SimOkS w₁ w₂ π₁)
    {π₂ : Place} (hπ : PRel w₂ π₁ π₂) : Covered w₂ π₂ o :=
  match h with
  | .step hA hr =>
    (sim_aStepC hW hnf hA hr (fun r hr' o' hm r' hp =>
      sim_mayOut hW hnf (hr r hr' o' hm) (hag.read (.step hA hr hr')) (hok.read (.step hA hr hr'))
        hp) hag hok hπ).1
  | .free h₁ hp hv =>
    Covered.free (Covered.mayBePresent (sim_mayOut hW hnf h₁ hag hok hπ) hp) hv
  | .split h₁ h₂ hne hv =>
    split_cov (sim_mayOut hW hnf h₁ hag hok hπ) (sim_mayOut hW hnf h₂ hag hok hπ) hne hv
  | .opened hb hD hm hs hv => by
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    exact opened_cov hW hag.local hΦ hb hD hm hs hv
  | .unknown he hv => Covered.of_mayOut (.unknown (FRel.isElement hπ he) hv)
  | .element hk ht ho => by
    have hagL := hag.dep (.bound .here hk)
    have hokL := hok.dep (.bound .here hk)
    have hF : ForceCov w₂ _ _ := fun t₂ htr => sim_forceOut hW hnf ho
      (fun e Φ' heq => by subst heq; exact hag.dep (.elem (.bound .here hk) ht))
      (fun e Φ' heq => by subst heq; exact hok.dep (.elem (.bound .here hk) ht)) htr
    have hel := fun Ψl' (hFl : FRel w₂ _ Ψl') =>
      sim_elemFrom hW hnf ht hagL hokL (π₂ := ⟨Ψl', _⟩) ⟨rfl, hFl⟩
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    obtain ⟨Ψl', hk₂, hFl⟩ := bound_zero hΦ hk
    exact element_cov hW hk₂ (hel Ψl' hFl) ho hF
  | .pick hx h₁ hp ht ho => by
    have hagL := hag.dep (.pick .here hx)
    have hokL := hok.dep (.pick .here hx)
    have hF : ForceCov w₂ _ _ := fun t₂ htr => sim_forceOut hW hnf ho
      (fun e Φ' heq => by subst heq; exact hag.dep (.elem (.pick .here hx) ht))
      (fun e Φ' heq => by subst heq; exact hok.dep (.elem (.pick .here hx) ht)) htr
    have hc₁ := fun Ψ (hΦ : FRel w₂ _ Ψ) =>
      sim_mayOut hW hnf h₁ hagL hokL (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    have hel := fun Ψ (hΦ : FRel w₂ _ Ψ) =>
      sim_elemFrom hW hnf ht hagL hokL (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    obtain ⟨o₁', h₁', hp'⟩ := Covered.mayBePresent (hc₁ Ψ hΦ) hp
    exact pick_cov hW hx h₁' hp' (hel Ψ hΦ) ho hF
  | .pickFree hx h₁ hp hv => by
    have hc₁ := fun Ψ (hΦ : FRel w₂ _ Ψ) => sim_mayOut hW hnf h₁ (hag.dep (.pick .here hx))
      (hok.dep (.pick .here hx)) (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    obtain ⟨o₁', h₁', hp'⟩ := Covered.mayBePresent (hc₁ Ψ hΦ) hp
    exact Covered.of_mayOut (.pickFree hx h₁' hp' hv)
  | .product h₁ hp ho => by
    have hc₁ := fun Ψ (hΦ : FRel w₂ _ Ψ) => sim_mayOut hW hnf h₁ (hag.dep (.list .here rfl))
      (hok.dep (.list .here rfl)) (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    have hcb := fun Ψ (hΦ : FRel w₂ _ Ψ) => sim_mayOut hW hnf ho (hag.read (.body rfl h₁ hp))
      (hok.read (.body rfl h₁ hp))
      (π₂ := ⟨Ψ.extend _ (.pending _ Ψ) 0, _⟩) ⟨rfl, .keep hΦ (.pending hΦ)⟩
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    obtain ⟨o₁', h₁', hp'⟩ := Covered.mayBePresent (hc₁ Ψ hΦ) hp
    exact product_cov h₁' hp' (hcb Ψ hΦ)
  | .changing hb hc hv => by
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    exact Covered.free (p8_changing hb hc hok hΦ).1 hv
termination_by structural h

theorem sim_mayRead {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) (hnf : SimNoFallback w₂ O₂)
    {π₁ ρ₁ : Place} (h : MayRead' w₁ π₁ ρ₁) (hag : SimAgree w₁ w₂ O₁ O₂ π₁) (hok : SimOkS w₁ w₂ π₁)
    {π₂ : Place} (hπ : PRel w₂ π₁ π₂) : ∃ ρ₂, PRel w₂ ρ₁ ρ₂ ∧ MayRead' w₂ π₂ ρ₂ :=
  match h with
  | .step hA hr hρ =>
    (sim_aStepC hW hnf hA hr (fun r hr' o' hm r' hp =>
      sim_mayOut hW hnf (hr r hr' o' hm) (hag.read (.step hA hr hr')) (hok.read (.step hA hr hr'))
        hp) hag hok hπ).2 _ hρ
  | .listOf (l := l) hb hc => by
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    exact ⟨⟨Ψ, l⟩, ⟨rfl, hΦ⟩, (p8_changing hb hc hok hΦ).2⟩
  | .body (e := e) (l := l) (b := b) hb h₁ hp => by
    have hc₁ := fun Ψ (hΦ : FRel w₂ _ Ψ) => sim_mayOut hW hnf h₁ (hag.dep (.list .here hb))
      (hok.dep (.list .here hb)) (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    obtain ⟨o₁', h₁', hp'⟩ := Covered.mayBePresent (hc₁ Ψ hΦ) hp
    exact ⟨⟨Ψ.extend e (.pending l Ψ) 0, b⟩, ⟨rfl, .keep hΦ (.pending hΦ)⟩, .body hb h₁' hp'⟩
  | .element (e := e) hk ht => by
    have hel := fun Ψl' (hFl : FRel w₂ _ Ψl') => sim_elemFrom hW hnf ht
      (hag.dep (.bound .here hk)) (hok.dep (.bound .here hk)) (π₂ := ⟨Ψl', _⟩) ⟨rfl, hFl⟩
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    obtain ⟨Ψl', hk₂, hFl⟩ := bound_zero hΦ hk
    cases hel Ψl' hFl with
    | ordinary hw _ _ => exact absurd hw hnf.1
    | @pending _ _ Φt Ψt hEF hF => exact ⟨⟨Ψt, e⟩, ⟨rfl, hF⟩, .element hk₂ hEF⟩
  | .pick (e := e) hx h₁ hp ht => by
    have hagL := hag.dep (.pick .here hx)
    have hokL := hok.dep (.pick .here hx)
    have hc₁ := fun Ψ (hΦ : FRel w₂ _ Ψ) =>
      sim_mayOut hW hnf h₁ hagL hokL (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    have hel := fun Ψ (hΦ : FRel w₂ _ Ψ) =>
      sim_elemFrom hW hnf ht hagL hokL (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    obtain ⟨o₁', h₁', hp'⟩ := Covered.mayBePresent (hc₁ Ψ hΦ) hp
    cases hel Ψ hΦ with
    | ordinary hw _ _ => exact absurd hw hnf.1
    | @pending _ _ Φt Ψt hEF hF => exact ⟨⟨Ψt, e⟩, ⟨rfl, hF⟩, .pick hx h₁' hp' hEF⟩
  | .keyElem (e := e) hx h₁ hp ht => by
    have hagL := hag.read (keyList_read hx h₁ hp)
    have hokL := hok.read (keyList_read hx h₁ hp)
    have hc₁ := fun Ψ (hΦ : FRel w₂ _ Ψ) =>
      sim_mayOut hW hnf h₁ hagL hokL (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    have hel := fun Ψ (hΦ : FRel w₂ _ Ψ) =>
      sim_elemFrom hW hnf ht hagL hokL (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    obtain ⟨o₁', h₁', hp'⟩ := Covered.mayBePresent (hc₁ Ψ hΦ) hp
    cases hel Ψ hΦ with
    | ordinary hw _ _ => exact absurd hw hnf.1
    | @pending _ _ Φt Ψt hEF hF => exact ⟨⟨Ψt, e⟩, ⟨rfl, hF⟩, .keyElem hx h₁' hp' hEF⟩
  | .keyPlace hx h₁ hp ht hj hk hρ => by
    have hagL := hag.read (keyList_read hx h₁ hp)
    have hokL := hok.read (keyList_read hx h₁ hp)
    have hc₁ := fun Ψ (hΦ : FRel w₂ _ Ψ) =>
      sim_mayOut hW hnf h₁ hagL hokL (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    have hel := fun Ψ (hΦ : FRel w₂ _ Ψ) =>
      sim_elemFrom hW hnf ht hagL hokL (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    have hF : ForceCov w₂ _ _ := fun t₂ htr => sim_forceOut hW hnf hj
      (fun e Φ' heq => by subst heq; exact hagL.dep (.elem .here ht))
      (fun e Φ' heq => by subst heq; exact hokL.dep (.elem .here ht)) htr
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    obtain ⟨o₁', h₁', hp'⟩ := Covered.mayBePresent (hc₁ Ψ hΦ) hp
    obtain ⟨t'', j', hEF, hFo, hIj, -⟩ := elem_inst hW (hel Ψ hΦ) hj hF
    obtain ⟨ps', hk', hf⟩ := keyPlaces_rel hIj hk
    rw [hW.prog] at hk'
    obtain ⟨r', hr'', hpr⟩ := Lemma.Link.QuerySearch.forall₂_mem_left hf hρ
    exact ⟨r', hpr, .keyPlace hx h₁' hp' hEF hFo hk' hr''⟩
  | .supplied hb hD hm hr hsh hf hu hρ => by
    have hu₂ := sim_unitReads hW hnf hu
      (fun ρ hρ' => hag.read (.supplied hb hD hm hr hsh hf hu hρ'))
      (fun ρ hρ' => hok.read (.supplied hb hD hm hr hsh hf hu hρ'))
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    exact supplied_read hW hag.local hΦ hb hD hm hr hsh hf hu₂ hρ
termination_by structural h

theorem sim_elemFrom {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) (hnf : SimNoFallback w₂ O₂)
    {π₁ : Place} {t : Thunk} (h : ElemFrom w₁ π₁ t) (hag : SimAgree w₁ w₂ O₁ O₂ π₁)
    (hok : SimOkS w₁ w₂ π₁) {π₂ : Place} (hπ : PRel w₂ π₁ π₂) : ElemCov w₂ π₂ t :=
  match h with
  | .list hm hv ht => (Covered.list (sim_mayOut hW hnf hm hag hok hπ) hv).2 _ ht
  | .map h₁ hp => by
    have hc₁ := fun Ψ (hΦ : FRel w₂ _ Ψ) => sim_mayOut hW hnf h₁ (hag.dep (.list .here rfl))
      (hok.dep (.list .here rfl)) (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    obtain ⟨o₁', h₁', hp'⟩ := Covered.mayBePresent (hc₁ Ψ hΦ) hp
    exact .pending (.map h₁' hp') (.keep hΦ (.pending hΦ))
  | .pass hr hf ht => by
    obtain ⟨ρ₂, hpr, hrd⟩ := sim_mayRead hW hnf hr hag hok hπ
    obtain ⟨ρ₂', hpr', hrd', hf'⟩ := (hok.at hπ).pass _ ρ₂ (fun h => absurd h hnf.1) hr hf hpr hrd
    exact ElemCov.pass hrd' hf' (sim_elemFrom hW hnf ht (hag.read hr) (hok.read hr) hpr')
  | .member (Φ := Φ) (e := e) (l := l) (ds := ds) (ty := ty) (j := j) (m := m) hj hD hm hr ht => by
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    have hre := project_reads_operand hr
    have hop : ∀ ρ₂, PRel w₂ ⟨Φ, e⟩ ρ₂ → ∃ o, Covered w₂ ρ₂ o :=
      fun ρ₂ hp => ⟨_, sim_mayOut hW hnf hj (hag.read hre) (hok.read hre) hp⟩
    obtain ⟨j', hj', hI⟩ := Covered.inst
      (sim_mayOut hW hnf hj (hag.read hre) (hok.read hre) (π₂ := ⟨Ψ, e⟩) ⟨rfl, hΦ⟩)
    have hD₂ := def_sim hW hI hD
    have hpr : PRel w₂ ⟨j.frame l, m.expr⟩ ⟨j'.frame l, m.expr⟩ :=
      ⟨rfl, FRel.ofInstance hI (some l)⟩
    obtain ⟨o, hco⟩ := sim_memberRead hW hnf hr rfl hag hok hop _ hpr
    obtain ⟨o₂, ho₂⟩ := Covered.exists_mayOut hco
    have hrd : MayRead' w₂ ⟨Ψ, .project e l ds ty⟩ ⟨j'.frame l, m.expr⟩ :=
      MayRead'.step (AStep.member hj' hD₂ hm (memo1_self _ o₂)) (memo1_hr ho₂ _) (by simp)
    exact ElemCov.lift (fun t' h' => ElemFrom.member hj' hD₂ hm hrd h')
      (sim_elemFrom hW hnf ht (hag.read hr) (hok.read hr) hpr)
  | .picked (e := e) hx h₁ hp hl ht => by
    have hagL := hag.dep (.pick .here hx)
    have hokL := hok.dep (.pick .here hx)
    have ihO := fun Φ₂ (hΦ : FRel w₂ _ Φ₂) =>
      sim_mayOut hW hnf h₁ hagL hokL (π₂ := ⟨Φ₂, _⟩) ⟨rfl, hΦ⟩
    have ihL := fun Φ₂ (hΦ : FRel w₂ _ Φ₂) =>
      sim_elemFrom hW hnf hl hagL hokL (π₂ := ⟨Φ₂, _⟩) ⟨rfl, hΦ⟩
    have ihT := fun Ψ₂ (hΨ : FRel w₂ _ Ψ₂) =>
      sim_elemFrom hW hnf ht (hag.dep (.elem (.pick .here hx) hl))
        (hok.dep (.elem (.pick .here hx) hl)) (π₂ := ⟨Ψ₂, e⟩) ⟨rfl, hΨ⟩
    obtain ⟨Φ₂, rfl, hΦ⟩ := prel_mk hπ
    exact QuerySimElem.sim_picked hx hp (ihO Φ₂ hΦ) (ihL Φ₂ hΦ) (fun h => absurd h hnf.1) ihT
  | .head (l := l) (e := e) hl hv ho ht => by
    have hdE : World.Dep w₁ _ ⟨_, e⟩ := .elem (.pick (x := .first l) .here rfl) (.list hl hv List.mem_cons_self)
    have ihO := fun Φ₂ (hΦ : FRel w₂ _ Φ₂) => sim_mayOut hW hnf hl (hag.dep (.pick (x := .first l) .here rfl))
      (hok.dep (.pick (x := .first l) .here rfl)) (π₂ := ⟨Φ₂, _⟩) ⟨rfl, hΦ⟩
    have ihE := fun Ψ₂ (hΨ : FRel w₂ _ Ψ₂) => Covered.exists_mayOut
      (sim_mayOut hW hnf ho (hag.dep hdE) (hok.dep hdE) (π₂ := ⟨Ψ₂, e⟩) ⟨rfl, hΨ⟩)
    have ihT := fun Ψ₂ (hΨ : FRel w₂ _ Ψ₂) =>
      sim_elemFrom hW hnf ht (hag.dep hdE) (hok.dep hdE) (π₂ := ⟨Ψ₂, e⟩) ⟨rfl, hΨ⟩
    obtain ⟨Φ₂, rfl, hΦ⟩ := prel_mk hπ
    exact QuerySimElem.sim_head hv (ihO Φ₂ hΦ) ihE (fun h => absurd h hnf.1) ihT
  | .tail (l := l) (e := e) hl hv hlt ho ht => by
    have hdE : World.Dep w₁ _ ⟨_, e⟩ :=
      .elem (.pick (x := .last l) .here rfl) (.list hl hv (List.mem_of_getLast? hlt))
    have ihO := fun Φ₂ (hΦ : FRel w₂ _ Φ₂) => sim_mayOut hW hnf hl (hag.dep (.pick (x := .last l) .here rfl))
      (hok.dep (.pick (x := .last l) .here rfl)) (π₂ := ⟨Φ₂, _⟩) ⟨rfl, hΦ⟩
    have ihE := fun Ψ₂ (hΨ : FRel w₂ _ Ψ₂) => Covered.exists_mayOut
      (sim_mayOut hW hnf ho (hag.dep hdE) (hok.dep hdE) (π₂ := ⟨Ψ₂, e⟩) ⟨rfl, hΨ⟩)
    have ihT := fun Ψ₂ (hΨ : FRel w₂ _ Ψ₂) =>
      sim_elemFrom hW hnf ht (hag.dep hdE) (hok.dep hdE) (π₂ := ⟨Ψ₂, e⟩) ⟨rfl, hΨ⟩
    obtain ⟨Φ₂, rfl, hΦ⟩ := prel_mk hπ
    exact QuerySimElem.sim_tail hv hlt (ihO Φ₂ hΦ) ihE (fun h => absurd h hnf.1) ihT
  | .found (l := l) (cond := cond) (e := e) (k := k) (o := o) hl hv hk hf hc hch ho ht => by
    have hA := ElemReads.found_aStep hl hv hk hf hc hch (o := o)
    have hrs := ElemReads.single_reads ho
    have hdE : World.Dep w₁ _ ⟨_, e⟩ :=
      .elem (.pick (x := .find l cond) .here rfl) (.list hl hv (List.mem_of_getElem? hk))
    have ihO := fun Φ₂ (hΦ : FRel w₂ _ Φ₂) => sim_mayOut hW hnf hl (hag.dep (.pick (x := .find l cond) .here rfl))
      (hok.dep (.pick (x := .find l cond) .here rfl)) (π₂ := ⟨Φ₂, _⟩) ⟨rfl, hΦ⟩
    have ihF := fun Φ₂ (hΦ : FRel w₂ _ Φ₂) k' t' t₂ (hk' : k' < k) (ht' : _ = some t')
        (htr : TRel w₂ t' t₂) => sim_mayOut hW hnf (hf k' t' hk' ht')
      (hag.read (.step hA (hrs _) (mem_take_eps (pre := [_]) ht' (by omega))))
      (hok.read (.step hA (hrs _) (mem_take_eps (pre := [_]) ht' (by omega))))
      (π₂ := ⟨Φ₂.extend _ t₂ (k' + 1), _⟩) ⟨rfl, .keep hΦ htr⟩
    have ihC := fun Φ₂ (hΦ : FRel w₂ _ Φ₂) Ψ₂ (hΨ : FRel w₂ _ Ψ₂) => sim_mayOut hW hnf hc
      (hag.read (.step hA (hrs _) (mem_take_eps (pre := [_]) hk (by omega))))
      (hok.read (.step hA (hrs _) (mem_take_eps (pre := [_]) hk (by omega))))
      (π₂ := ⟨Φ₂.extend _ (.pending e Ψ₂) (k + 1), _⟩) ⟨rfl, .keep hΦ (.pending hΨ)⟩
    have ihE := fun Ψ₂ (hΨ : FRel w₂ _ Ψ₂) => Covered.exists_mayOut
      (sim_mayOut hW hnf ho (hag.dep hdE) (hok.dep hdE) (π₂ := ⟨Ψ₂, e⟩) ⟨rfl, hΨ⟩)
    have ihT := fun Ψ₂ (hΨ : FRel w₂ _ Ψ₂) =>
      sim_elemFrom hW hnf ht (hag.dep hdE) (hok.dep hdE) (π₂ := ⟨Ψ₂, e⟩) ⟨rfl, hΨ⟩
    obtain ⟨Φ₂, rfl, hΦ⟩ := prel_mk hπ
    exact QuerySimElem.sim_found hv hk (ihO Φ₂ hΦ) (ihF Φ₂ hΦ) (ihC Φ₂ hΦ) (hW.fix₂ _) ihE (fun h => absurd h hnf.1) ihT
  | .fallback hb hr ho ht => by
    have hd := ElemReads.fallback_read hb hr ho
    have ihE := fun Φ₂ (hΦ : FRel w₂ _ Φ₂) => Covered.exists_mayOut
      (sim_mayOut hW hnf ho (hag.read hd) (hok.read hd) (π₂ := ⟨Φ₂, _⟩) ⟨rfl, hΦ⟩)
    have ihT := fun Φ₂ (hΦ : FRel w₂ _ Φ₂) =>
      sim_elemFrom hW hnf ht (hag.read hd) (hok.read hd) (π₂ := ⟨Φ₂, _⟩) ⟨rfl, hΦ⟩
    obtain ⟨Φ₂, rfl, hΦ⟩ := prel_mk hπ
    exact QuerySimElem.sim_fallback hb (FRel.instance hΦ)
      (QuerySimGiven.req_target_none hW hag.local hb hΦ hr) (ihE Φ₂ hΦ) (ihT Φ₂ hΦ)
termination_by structural h

/-- A place that a projection reads may have an outcome at every target place it becomes, when its
operand may. -/
theorem sim_memberRead {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) (hnf : SimNoFallback w₂ O₂)
    {π : Place} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {ρ : Place}
    (h : MayRead' w₁ π ρ) (hx : π.expr = .project e l ds ty) (hag : SimAgree w₁ w₂ O₁ O₂ π)
    (hok : SimOkS w₁ w₂ π) (hop : ∀ ρ₂, PRel w₂ ⟨π.frame, e⟩ ρ₂ → ∃ o, Covered w₂ ρ₂ o) :
    ∀ ρ₂, PRel w₂ ρ ρ₂ → ∃ o, Covered w₂ ρ₂ o :=
  match h with
  | .step hA hr hρ =>
    project_read_cov hx hA (fun r hr' o' hm r' hp => sim_mayOut hW hnf (hr r hr' o' hm)
      (hag.read (.step hA hr hr')) (hok.read (.step hA hr hr')) hp) hρ hop
  | .listOf hb _ => by
    simp only at hx
    subst hx
    simp [Expr.bodyOp?] at hb
  | .body hb _ _ => by
    simp only at hx
    subst hx
    simp [Expr.bodyOp?] at hb
  | .element _ _ => by simp at hx
  | .pick hx' _ _ _ => by
    simp only at hx
    subst hx
    simp [Expr.picksFrom?] at hx'
  | .keyElem hx' _ _ _ => by
    simp only at hx
    subst hx
    rcases hx' with h0 | h0 <;> cases h0
  | .keyPlace hx' _ _ _ _ _ _ => by
    simp only at hx
    subst hx
    rcases hx' with h0 | h0 <;> cases h0
  | .supplied .. => by simp at hx
termination_by structural h

theorem sim_forceOut {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) (hnf : SimNoFallback w₂ O₂) {t : Thunk}
    {o : Outcome} (h : ForceOut w₁ t o) (hag : ∀ e Φ, t = .pending e Φ → SimAgree w₁ w₂ O₁ O₂ ⟨Φ, e⟩)
    (hok : ∀ e Φ, t = .pending e Φ → SimOkS w₁ w₂ ⟨Φ, e⟩)
    {t₂ : Thunk} (ht : TRel w₂ t t₂) : ForceCovered w₂ t₂ o :=
  match h with
  | .ready => ready_fcov ht
  | .pending hm =>
    pending_fcov (fun Ψ₂ hF => sim_mayOut hW hnf hm (hag _ _ rfl) (hok _ _ rfl)
      (π₂ := ⟨Ψ₂, _⟩) ⟨rfl, hF⟩) ht
termination_by structural h

/-- The rule of a world (`AStep`), with the coverage of what it reads from its memo. -/
theorem sim_aStepC {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) (hnf : SimNoFallback w₂ O₂) {M : Memo}
    {π₁ : Place} {rs : List Place} {o : Outcome} (h : AStep w₁ M π₁ rs o)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w₁ r o') (hc : HCov w₂ M rs)
    (hag : SimAgree w₁ w₂ O₁ O₂ π₁) (hok : SimOkS w₁ w₂ π₁) {π₂ : Place} (hπ : PRel w₂ π₁ π₂) :
    StepCov w₂ π₂ rs o :=
  match h with
  | .step hs he _ => step_sim hW hnf hs he hag.local (fun r hr' o' hm =>
      ⟨hr r hr' o' hm, fun r' hp => hc r hr' o' hm r' hp⟩) hπ
  | .supplied hb hD hm hs ho => by
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    exact supplied_cov hW hag.local hΦ hb hD hm hs ho
  | .openReads hb hD hm hs hsh hf hu => by
    have hu₂ := sim_unitReads hW hnf hu
      (fun ρ hρ => hag.read (.step (.openReads hb hD hm hs hsh hf hu) hr hρ))
      (fun ρ hρ => hok.read (.step (.openReads hb hD hm hs hsh hf hu) hr hρ))
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    exact openReads_cov hW hag.local hΦ hb hD hm hs hsh hf hu₂
  | .member hj hD hm hM => by
    have hcj := fun Ψ (hΦ : FRel w₂ _ Ψ) => sim_mayOut hW hnf hj
      (hag.read (.step (.member hj hD hm hM) hr (by simp)))
      (hok.read (.step (.member hj hD hm hM) hr (by simp))) (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    exact member_cov hW hΦ (hcj Ψ hΦ) hD hm hM hc
  | .head hl hv hF => by
    have hcl := fun Ψ (hΦ : FRel w₂ _ Ψ) => sim_mayOut hW hnf hl
      (hag.read (.step (.head hl hv hF) hr (by simp)))
      (hok.read (.step (.head hl hv hF) hr (by simp))) (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    exact (head_cov hΦ (hcl Ψ hΦ) hv hF (hc.sub fun r hr' => List.mem_cons_of_mem _ hr')
      ((hW.dataMemo hr).sub fun r hr' => List.mem_cons_of_mem _ hr')).all hnf.1
  | .tail hl hv ht hF => by
    have hcl := fun Ψ (hΦ : FRel w₂ _ Ψ) => sim_mayOut hW hnf hl
      (hag.read (.step (.tail hl hv ht hF) hr (by simp)))
      (hok.read (.step (.tail hl hv ht hF) hr (by simp))) (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    exact (tail_cov hΦ (hcl Ψ hΦ) hv ht hF (hc.sub fun r hr' => List.mem_cons_of_mem _ hr')
      ((hW.dataMemo hr).sub fun r hr' => List.mem_cons_of_mem _ hr')).all hnf.1
  | .found hl hv ht hf hcd hF hch => by
    have hA := AStep.found hl hv ht hf hcd hF hch
    have hcl := fun Ψ (hΦ : FRel w₂ _ Ψ) => sim_mayOut hW hnf hl
      (hag.read (.step hA hr (by simp))) (hok.read (.step hA hr (by simp)))
      (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    have hcf := fun k' t' (hk : k' < _) (ht' : _ = some t') Ψ'
        (hF' : FRel w₂ _ Ψ') => sim_mayOut hW hnf (hf k' t' hk ht')
      (hag.read (.step hA hr (mem_take_eps (pre := [_]) ht' (by omega))))
      (hok.read (.step hA hr (mem_take_eps (pre := [_]) ht' (by omega))))
      (π₂ := ⟨Ψ', _⟩) ⟨rfl, hF'⟩
    have hcc := fun Ψ' (hF' : FRel w₂ _ Ψ') => sim_mayOut hW hnf hcd
      (hag.read (.step hA hr (mem_take_eps (pre := [_]) ht (by omega))))
      (hok.read (.step hA hr (mem_take_eps (pre := [_]) ht (by omega))))
      (π₂ := ⟨Ψ', _⟩) ⟨rfl, hF'⟩
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    exact (found_cov hΦ (hcl Ψ hΦ) hv ht hcf hcc hF (hc.sub fun r hr' => by simp [hr'])
      ((hW.dataMemo hr).sub fun r hr' => by simp [hr'])
      hW.fix₂).all hnf.1
  | .keys hx hl hv hK ho => by
    have hA := AStep.keys (M := M) hx hl hv hK ho
    have hcl := fun Ψ (hΦ : FRel w₂ _ Ψ) => sim_mayOut hW hnf hl
      (hag.read (.step hA hr (by simp))) (hok.read (.step hA hr (by simp)))
      (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    have hKC := sim_keysW hW hnf hK
      (fun ρ hρ => hag.read (.step hA hr (List.mem_cons_of_mem _ hρ)))
      (fun ρ hρ => hok.read (.step hA hr (List.mem_cons_of_mem _ hρ)))
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    exact (keys_cov hW hΦ hx (hcl Ψ hΦ) hv hKC ho).all hnf.1
termination_by structural h

/-- An instance that the source reaches along a path is related to one that the target reaches at
the key of its own path, which matches every key that the source path matches: a row of the source
is a row that the target request gives alike, at the same position. -/
theorem sim_aInstanceAt {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) (hnf : SimNoFallback w₂ O₂)
    {q : Key} {i : Instance} {rs : List Place} (h : AInstanceAt w₁ q i rs)
    (hag : ∀ ρ ∈ rs, SimAgree w₁ w₂ O₁ O₂ ρ) (hok : ∀ ρ ∈ rs, SimOkS w₁ w₂ ρ) :
    ∃ i' rs', AInstanceAt w₂ i'.path i' rs' ∧ IRel w₂ i i' ∧
      (∀ K, Key.Matches q K → Key.Matches i'.path K) ∧
      ∀ r ∈ rs, ∃ r' ∈ rs', PRel w₂ r r' :=
  match h with
  | .root => ⟨.mk w₂.ctx.prog.root [] [], [], AInstanceAt.root, by rw [hW.prog]; exact .same,
      fun _ h => h, by simp⟩
  | .app (n := n) (l := l) (e := e) hi he hj _ => by
    obtain ⟨i', rs', hi', hI, hmt, hrr⟩ := sim_aInstanceAt hW hnf hi
      (fun ρ hρ => hag ρ (by simp [hρ])) (fun ρ hρ => hok ρ (by simp [hρ]))
    have hcj := fun i₂ (hI₂ : IRel w₂ _ i₂) => sim_mayOut hW hnf hj (hag _ (by simp))
      (hok _ (by simp)) (π₂ := ⟨i₂.frameOf _, _⟩) ⟨rfl, FRel.ofInstance hI₂ _⟩
    obtain ⟨j', hj', hJ⟩ := Covered.inst (hcj i' hI)
    have he₂ : w₂.ctx.evidence.application i'.definition n = some (l, e) := by
      rw [Ctx.evidence_eq hW.prog.symm hW.ann.symm, IRel.definition hI]
      exact he
    have hp' : j'.path = i'.path ++ [.application n] := by
      obtain ⟨f, args, rfl⟩ := QuerySimGiven.application_apply he
      rw [Lemma.Ir.QueryDepthW.QueryTwo.apply_invC hj']
      simp [Instance.frameOf, Frame.positions, Frame.bound, Frame.instance, Instance.path]
    refine ⟨j', rs' ++ [⟨i'.frameOf l, e⟩], ?_, hJ, fun K hK => ?_, fun r hr' => ?_⟩
    · rw [hp']
      exact .app hi' he₂ hj' hp'
    · obtain ⟨K₀, x, rfl, hK₀, hx⟩ := Lemma.Ir.QueryDepthW.Rank.RKP.matches_snoc hK
      rw [hp']
      exact Lemma.Link.QueryGraph.matches_snoc (hmt _ hK₀) hx
    rcases List.mem_append.mp hr' with hr' | hr'
    · obtain ⟨r', hr'', hpr⟩ := hrr r hr'
      exact ⟨r', by simp [hr''], hpr⟩
    · simp only [List.mem_singleton] at hr'
      subst hr'
      exact ⟨⟨i'.frameOf l, e⟩, by simp, ⟨rfl, FRel.ofInstance hI l⟩⟩
  | .row (p := p) (i := i) (l := l) (k := k) (m := m) hi hD hmm hr ht hF hp => by
    obtain ⟨i', rs', hi', hI, hmt, hrr⟩ := sim_aInstanceAt hW hnf hi
      (fun ρ hρ => hag ρ (by simp [hρ])) (fun ρ hρ => hok ρ (by simp [hρ]))
    have hel := fun i₂ (hI₂ : IRel w₂ _ i₂) => sim_elemFrom hW hnf ht (hag _ (by simp))
      (hok _ (by simp)) (π₂ := ⟨i₂.frame _, _⟩) ⟨rfl, FRel.ofInstance hI₂ (some _)⟩
    have hFc : ForceCov w₂ _ _ := fun t₂ htr => sim_forceOut hW hnf hF
      (fun e Φ' heq => by subst heq; exact hag _ (by simp [Thunk.reads]))
      (fun e Φ' heq => by subst heq; exact hok _ (by simp [Thunk.reads])) htr
    obtain ⟨t'', r', hEF, hFo, hR, hrd⟩ := elem_inst hW (hel i' hI) hF hFc
    obtain ⟨hr₂, fb, hfb⟩ := p8_rowsRead_sim hW hnf hi hI hD hmm hr
      (hag ⟨i.frame l, m.expr⟩ (by simp)).local
    have hD₂ := def_sim hW hI hD
    -- The row of the source is a row that the source request gives: the row that a request may
    -- yet give is at no path after a label.
    obtain ⟨⟨E, hT⟩, hsrc⟩ := p8_row_path hD hmm
      (p8_ainst_at_site (p8_planned₁ hW) hW.intake₁ hi) hr hfb ht hF
    obtain ⟨k₁, n, hn, hp₁⟩ : ∃ k₁ n, w₁.ctx.req (i.path ++ [.label l]) = some (.rows n) ∧
        _ = i.path ++ [.label l, .position (k₁ + 1)] := by
      rcases hsrc with h | h
      · exact h
      · rw [hp] at h
        have hlen := congrArg List.length h
        simp [rowPath] at hlen
    have hk : k = k₁ + 1 := by
      rw [hp, hi.path_eq] at hp₁
      simpa using hp₁
    subst hk
    -- The target request gives the same rows, at the same path.
    obtain ⟨hip, hn₂⟩ := p8_rows_sim hW hnf hi hI hD hmm hr.1 hfb
      (hag ⟨i.frame l, m.expr⟩ (by simp)).local hn hT
    have hgen := IRel.path hR
    rw [show Instance.path _ = p ++ [.label l, .position (k₁ + 1)] from hp] at hgen
    obtain ⟨k', hp'⟩ : ∃ k', r'.path = i'.path ++ [.label l, .position (k' + 1)] := by
      rcases (p8_row_path hD₂ hmm (p8_ainst_at_site ⟨_, hW.planned⟩ hW.intake₂ hi')
        hr₂ hfb hEF hFo).2 with ⟨k', -, -, h⟩ | h
      · exact ⟨k', h⟩
      · have hnone := p8_gen_rowPath hgen h p l (k₁ + 1) rfl
        rw [hip, hi.path_eq, hnone] at hn₂
        cases hn₂
    have hk' : k' = k₁ := by
      obtain ⟨a', ha' | ha'⟩ := p8_gen_last hgen (p ++ [.label l]) (k₁ + 1) (by simp)
      · rw [hp', show i'.path ++ [Segment.label l, .position (k' + 1)] =
          i'.path ++ [.label l] ++ [.position (k' + 1)] by simp] at ha'
        obtain ⟨-, h2⟩ := List.append_inj' ha' rfl
        simpa using h2
      · rw [hp', show i'.path ++ [Segment.label l, .position (k' + 1)] =
          i'.path ++ [.label l] ++ [.position (k' + 1)] by simp] at ha'
        obtain ⟨-, h2⟩ := List.append_inj' ha' rfl
        simp at h2
    subst hk'
    refine ⟨r', rs' ++ [⟨i'.frame l, m.expr⟩] ++ t''.reads, ?_, hR, fun K hK => ?_,
      fun r hr' => ?_⟩
    · rw [hp']
      exact .row hi' hD₂ hmm hr₂ hEF hFo hp'
    · rw [show p ++ [Segment.label l, .position (k' + 1)] =
        p ++ [.label l] ++ [.position (k' + 1)] by simp] at hK
      obtain ⟨K₁, y, rfl, hK₁, hy⟩ := Lemma.Ir.QueryDepthW.Rank.RKP.matches_snoc hK
      obtain ⟨K₀, x, rfl, hK₀, hx⟩ := Lemma.Ir.QueryDepthW.Rank.RKP.matches_snoc hK₁
      rw [hp', show i'.path ++ [Segment.label l, .position (k' + 1)] =
        i'.path ++ [.label l] ++ [.position (k' + 1)] by simp]
      exact Lemma.Link.QueryGraph.matches_snoc (Lemma.Link.QueryGraph.matches_snoc (hmt _ hK₀) hx) hy
    rcases List.mem_append.mp hr' with hr' | hr'
    · rcases List.mem_append.mp hr' with hr' | hr'
      · obtain ⟨r'', hr'', hpr⟩ := hrr r hr'
        exact ⟨r'', by simp [hr''], hpr⟩
      · simp only [List.mem_singleton] at hr'
        subst hr'
        exact ⟨⟨i'.frame _, _⟩, by simp, ⟨rfl, FRel.ofInstance hI (some _)⟩⟩
    · obtain ⟨r'', hr'', hpr⟩ := hrd r hr'
      exact ⟨r'', by simp [hr''], hpr⟩
termination_by structural h

theorem sim_unitReads {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) (hnf : SimNoFallback w₂ O₂)
    {f : Key × Nat × Nat × Int} {rs : List Place} (h : UnitReads w₁ f rs)
    (hag : ∀ ρ ∈ rs, SimAgree w₁ w₂ O₁ O₂ ρ) (hok : ∀ ρ ∈ rs, SimOkS w₁ w₂ ρ) :
    ∃ rs', UnitReads w₂ f rs' ∧ ∀ r ∈ rs, ∃ r' ∈ rs', PRel w₂ r r' :=
  match h with
  | .size hκ hi => by
    obtain ⟨i', rs', hi', hI, hmt, hrr⟩ := sim_aInstanceAt hW hnf hi
      (fun ρ hρ => hag ρ (by simp [hρ])) (fun ρ hρ => hok ρ (by simp [hρ]))
    refine ⟨_, .size (hmt _ hκ) hi', fun r hr' => ?_⟩
    rcases List.mem_append.mp hr' with hr' | hr'
    · obtain ⟨r', hr'', hpr⟩ := hrr r hr'
      exact ⟨r', by simp [hr''], hpr⟩
    · simp only [List.mem_singleton] at hr'
      subst hr'
      exact ⟨⟨i'.sizeFrame, _⟩, by simp, ⟨rfl, FRel.ofInstance hI none⟩⟩
  | .list (i := i) (l := l) (m := m) hq hκ hi hD hm hr => by
    obtain ⟨i', rs', hi', hI, hmt, hrr⟩ := sim_aInstanceAt hW hnf hi
      (fun ρ hρ => hag ρ (by simp [hρ])) (fun ρ hρ => hok ρ (by simp [hρ]))
    obtain ⟨hr₂, -⟩ := p8_rowsRead_sim hW hnf hi hI hD hm hr
      (hag ⟨i.frame l, m.expr⟩ (by simp)).local
    refine ⟨_, .list hq (hmt _ hκ) hi' (def_sim hW hI hD) hm hr₂, fun r hr' => ?_⟩
    rcases List.mem_append.mp hr' with hr' | hr'
    · obtain ⟨r', hr'', hpr⟩ := hrr r hr'
      exact ⟨r', by simp [hr''], hpr⟩
    · simp only [List.mem_singleton] at hr'
      subst hr'
      exact ⟨⟨i'.frame _, _⟩, by simp, ⟨rfl, FRel.ofInstance hI (some _)⟩⟩
termination_by structural h

/-- What `unique` and `index` read in the world, covered (`KeysC`). -/
theorem sim_keysW {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) (hnf : SimNoFallback w₂ O₂)
    {ts : List Thunk} {rs : List Place} {os : List Outcome} (h : KeysW w₁ ts rs os)
    (hag : ∀ ρ ∈ rs, SimAgree w₁ w₂ O₁ O₂ ρ) (hok : ∀ ρ ∈ rs, SimOkS w₁ w₂ ρ) :
    KeysC w₁ w₂ ts rs os :=
  match h with
  | .nil => .nil
  | .cons hF hp hl hk hr =>
    .cons hF (fun t₂ htr => sim_forceOut hW hnf hF
        (fun e Φ' heq => by subst heq; exact hag _ (by simp [Thunk.reads]))
        (fun e Φ' heq => by subst heq; exact hok _ (by simp [Thunk.reads])) htr) hp hl
      (fun n p x h1 h2 p' hpp => sim_mayOut hW hnf (hk n p x h1 h2)
        (hag p (by simp [List.mem_of_getElem? h1])) (hok p (by simp [List.mem_of_getElem? h1])) hpp)
      (sim_keysW hW hnf hr (fun ρ hρ => hag ρ (by simp [hρ])) (fun ρ hρ => hok ρ (by simp [hρ])))
  | .none hF hn hr =>
    .none hF (fun t₂ htr => sim_forceOut hW hnf hF
        (fun e Φ' heq => by subst heq; exact hag _ (by simp [Thunk.reads]))
        (fun e Φ' heq => by subst heq; exact hok _ (by simp [Thunk.reads])) htr) hn
      (sim_keysW hW hnf hr (fun ρ hρ => hag ρ (by simp [hρ])) (fun ρ hρ => hok ρ (by simp [hρ])))
termination_by structural h

end

/-! ## Corollaries -/

theorem sim_mayBePresent {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) (hnf : SimNoFallback w₂ O₂)
    {π₁ : Place} (h : MayBePresent w₁ π₁) (hag : SimAgree w₁ w₂ O₁ O₂ π₁) (hok : SimOkS w₁ w₂ π₁)
    {π₂ : Place} (hπ : PRel w₂ π₁ π₂) : MayBePresent w₂ π₂ := by
  obtain ⟨o, ho, hp⟩ := h
  exact Covered.mayBePresent (sim_mayOut hW hnf ho hag hok hπ) hp

/-- The places that a place reaches are places it depends on. -/
theorem Reaches.dep {w : World} {π ρ : Place} (h : Reaches w π ρ) : World.Dep w π ρ := by
  induction h with
  | here => exact .here
  | read _ hr ih => exact .read ih hr

theorem sim_pending {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) (hnf : SimNoFallback w₂ O₂)
    {π₁ ρ₁ : Place} (h : Pending w₁ π₁ ρ₁) (hag : SimAgree w₁ w₂ O₁ O₂ π₁) (hok : SimOkS w₁ w₂ π₁)
    {π₂ : Place} (hπ : PRel w₂ π₁ π₂) : ∃ ρ₂, PRel w₂ ρ₁ ρ₂ ∧ Pending w₂ π₂ ρ₂ := by
  induction h with
  | here hp => exact ⟨π₂, hπ, .here (sim_mayBePresent hW hnf hp hag hok hπ)⟩
  | read hpend hr hp ih =>
    obtain ⟨ρ₂, hpr, hP⟩ := ih
    have hagρ := hag.dep (Reaches.dep hpend.reaches)
    have hokρ := hok.dep (Reaches.dep hpend.reaches)
    obtain ⟨ρ₂', hpr', hrd⟩ := sim_mayRead hW hnf hr hagρ hokρ hpr
    exact ⟨ρ₂', hpr', .read hP hrd
      (sim_mayBePresent hW hnf hp (hagρ.read hr) (hokρ.read hr) hpr')⟩

theorem sim_reaches {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) (hnf : SimNoFallback w₂ O₂)
    {π₁ ρ₁ : Place} (h : Reaches w₁ π₁ ρ₁) (hag : SimAgree w₁ w₂ O₁ O₂ π₁) (hok : SimOkS w₁ w₂ π₁)
    {π₂ : Place} (hπ : PRel w₂ π₁ π₂) : ∃ ρ₂, PRel w₂ ρ₁ ρ₂ ∧ Reaches w₂ π₂ ρ₂ := by
  induction h with
  | here => exact ⟨π₂, hπ, .here⟩
  | read hre hr ih =>
    obtain ⟨ρ₂, hpr, hR⟩ := ih
    obtain ⟨ρ₂', hpr', hrd⟩ :=
      sim_mayRead hW hnf hr (hag.dep (Reaches.dep hre)) (hok.dep (Reaches.dep hre)) hpr
    exact ⟨ρ₂', hpr', .read hR hrd⟩

/-- The two worlds agree on what a place may be when they agree on every key and, when the requests
of the target may give rows, every place that the source place depends on is in a frame at the site
of its path. -/
theorem SimAgree.of_global {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (h : ∀ K, KeyAgree w₁ w₂ O₁ O₂ K) {π : Place}
    (hs : w₂.Rows → ∀ ρ, World.Dep w₁ π ρ → GoodP w₁ w₁.ctx.ann ρ ∧
      Ren.MS w₁.ctx.evidence ρ.frame.instance.definition ρ.frame.instance.path) :
    SimAgree w₁ w₂ O₁ O₂ π :=
  fun ρ hρ => ⟨fun K _ => h K, fun hr => (hs hr ρ hρ).1, fun hr => (hs hr ρ hρ).2⟩

/-! ## The keys of the worlds of the theorems -/

/-- The requests that widen an extension and the requests that widen the request it extends agree
on every key, with the keys that each may yet supply. -/
theorem KeyAgree.widening {c c' : Ctx} {A : Annotations}
    (hS' : Setup c' A) (hE : Extends c c') (K : Key) :
    KeyAgree (c'.widening A) (c.widening A) c'.openW c.openW K := by
  have hev : c'.evidence = c.evidence := Ctx.evidence_eq hE.1 hE.2.2.1
  refine ⟨fun ⟨h1, h2, h3⟩ => ?_, ?_⟩
  · have hn : c.req K = none := by
      cases hK : c.req K with
      | none => rfl
      | some v =>
        have := hE.2.2.2.1 K v hK
        rw [this] at h1
        cases h1
    rw [hev, hE.1] at h2 h3
    exact ⟨hn, h2, h3⟩
  · show c'.req K = c.req K ∨ (c.req K = none ∧ c.openW K)
    cases hK : c.req K with
    | some v => exact Or.inl (hE.2.2.2.1 K v hK)
    | none =>
      cases hK' : c'.req K with
      | none => exact Or.inl rfl
      | some v' =>
        have hne : c'.req K ≠ none := by rw [hK']; simp
        have hk := hS'.intake.legal K hne
        rw [hev, hE.1] at hk
        exact Or.inr ⟨rfl, hK, hE.2.2.2.2 K hK hne, hk⟩

/-- The world of an accepted request that may yet supply nothing and the requests that a plan of
the program accepts agree on every key: the target may yet supply every key that a request can
supply. -/
theorem KeyAgree.accepting {c τ : Ctx} {A : Annotations}
    (hτ : Setup τ A) (hacc : c.Accepts τ) (K : Key) :
    KeyAgree ⟨τ, fun _ _ => False, False, fun _ => False, 0⟩ (c.accepting A)
      (fun _ => False) (fun k => c.evidence.KeyOf c.prog k) K := by
  refine ⟨fun h => h.elim, ?_⟩
  show τ.req K = none ∨ (none = none ∧ c.evidence.KeyOf c.prog K)
  cases hK : τ.req K with
  | none => exact Or.inl rfl
  | some v =>
    have hk := hτ.intake.legal K (by rw [hK]; simp)
    rw [Ctx.evidence_eq hacc.1 hacc.2.2.1, hacc.1] at hk
    exact Or.inr ⟨rfl, hk⟩

end Lemma.Ir
