module
public import Proofs.QuerySimPairs
public import Proofs.QueryChangesMono
public import Proofs.QuerySited
public import Proofs.QueryRank
public import Proofs.QueryOwner
public import Proofs.FramesSited

/-! The simulation of the world of an accepted request that supplies what it supplies and may yet
supply nothing (`⟨τ, fun _ _ => False, False, fun _ => False, 0⟩`) in the world
of the requests that a plan of the program accepts (`Ctx.accepting`), for Unavoidable (P8e).

The target world may yet supply keys of members with a fallback, so `SimNoFallback` does not hold
and the simulation of `QuerySim.lean` does not apply. What Unavoidable needs is outcomes only: the
recursion here follows the outcomes and only the reads along which a value flows (`Place.Flows`),
except for ordinary data whose elements can be covered directly (`p8e_elem_data`).
The returned outcome must still be covered, including violations. A source
that may yet supply nothing has no `openReads`, and a read of a supplied value is no read along its
flow (`p8e_supplied_not_flows`). -/

@[expose] public section

namespace Lemma.Ir

open Classical QueryDepthW QueryDepthW.Rank QuerySim QuerySimStepBasic QuerySimStepList

/-- The two worlds of the accepting pair, in what the restricted simulation uses: the source may yet
supply nothing, the target request supplies nothing, and the source is typed. -/
structure P8eHyp (w₁ w₂ : World) (O₂ : Key → Prop) (A : Annotations) : Prop where
  sim : SimWorlds w₁ w₂ (fun _ => False) O₂
  none₂ : ∀ k, w₂.ctx.req k = none
  hyp₁ : TS.Hyp w₁ A
  nodup : ∀ (d : Nat) (D : Definition), w₁.ctx.prog.definitions[d]? = some D →
    (D.members.map (·.label)).Nodup

/-- What the restricted simulation needs at the places a source place depends on: `SimOkS`. -/
def AccOk (w₁ w₂ : World) (π : Place) : Prop :=
  SimOkS w₁ w₂ π

theorem AccOk.dep {w₁ w₂ : World} {π ρ : Place} (h : AccOk w₁ w₂ π)
    (hd : World.Dep w₁ π ρ) : AccOk w₁ w₂ ρ :=
  SimOkS.dep h hd

theorem AccOk.read {w₁ w₂ : World} {π ρ : Place} (h : AccOk w₁ w₂ π)
    (hr : MayRead' w₁ π ρ) : AccOk w₁ w₂ ρ :=
  h.dep (.read .here hr)

theorem AccOk.at {w₁ w₂ : World} {π₁ π₂ : Place} (h : AccOk w₁ w₂ π₁)
    (hπ : PRel w₂ π₁ π₂) : SimOkAtR w₁ w₂ π₁ π₂ :=
  SimOkS.at h hπ

/-- What the rule of a source place gives, followed in the target: the outcome is covered, and every
read carrying a value along its flow relates to a target read unless its elements
are covered as ordinary data by `p8e_elem_data`. -/
def StepCovF (w₂ : World) (π₁ π₂ : Place) (rs : List Place) (o : Outcome) : Prop :=
  Covered w₂ π₂ o ∧ ∀ r ∈ rs, Place.Flows π₁ r → (w₂.Rows → ¬ DataRead w₂ r) → ∃ r', PRel w₂ r r' ∧ MayRead' w₂ π₂ r'

theorem p8e_flows {w₂ : World} {π₁ π₂ : Place} {rs : List Place} {o : Outcome}
    (h : StepCov w₂ π₂ rs o) : StepCovF w₂ π₁ π₂ rs o :=
  ⟨h.1, fun r hr _ _ => h.2 r hr⟩

theorem p8e_flows_data {w₂ : World} {π₁ π₂ : Place} {rs : List Place} {o : Outcome}
    (h : StepCovData w₂ π₂ rs o) : StepCovF w₂ π₁ π₂ rs o :=
  ⟨h.1, fun r hr _ => h.2 r hr⟩

theorem p8e_elem_data {w₁ w₂ : World} {O₂ : Key → Prop} {A : Annotations}
    (hH : P8eHyp w₁ w₂ O₂ A) {ρ π : Place} {t : Thunk} (ht : ElemFrom w₁ ρ t)
    (cont : (w₂.Rows → ¬ DataRead w₂ ρ) → ElemCov w₂ π t) : ElemCov w₂ π t := by
  by_cases hd : w₂.Rows ∧ DataRead w₂ ρ
  · exact hd.2.elem hH.sim hd.1 ht
  · exact cont fun hr ht => hd ⟨hr, ht⟩

/-- One rule of a place, followed in a target whose request supplies nothing. -/
theorem p8e_step {w₁ w₂ : World} {M : Memo} {π₁ π₂ : Place} {rs : List Place} {o : Outcome}
    {O₁ O₂ : Key → Prop} (hW : SimWorlds w₁ w₂ O₁ O₂) (hnone : ∀ k, w₂.ctx.req k = none)
    (h : Step w₁.ctx M π₁ rs o) (he : ¬ π₁.IsElement) (hag : LocalAgree w₁ w₂ O₁ O₂ π₁)
    (ih : ReadsCov w₁ w₂ M rs) (hπ : PRel w₂ π₁ π₂) : StepCovF w₂ π₁ π₂ rs o := by
  cases hg : π₁.expr.simGroup
  · exact p8e_flows_data (step_sim_basic hW h he hg hag ih hπ)
  · exact p8e_flows (step_sim_strict hW h he hg hag ih hπ)
  · exact p8e_flows_data (step_sim_list hW h he hg hag ih hπ)
  · have h' := step_sim_given_parts hW h he hg hag ih hπ
    exact ⟨h'.1, h'.2.2 hnone⟩

/-- A world that may yet supply nothing supplies no member. -/
theorem p8e_not_supplies {w₁ w₂ : World} {O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ (fun _ => False) O₂) {Φ : Frame} {l : Nat} : ¬ w₁.Supplies Φ l := by
  intro hs
  obtain ⟨k, -, hk⟩ := hW.sup₁ Φ l hs
  exact hk

/-- A `given` that no argument binds passes on no value along a read. -/
theorem p8e_supplied_not_flows {Φ : Frame} {l : Nat} {fb : Option Expr} {ρ : Place}
    (hb : Φ.instance.argument l = none) : ¬ Place.Flows ⟨Φ, .given l fb⟩ ρ := by
  rintro ⟨e, Ψ, ha, -⟩
  simp only at ha
  rw [hb] at ha
  cases ha

/-! ## The restricted simulation -/

mutual

theorem p8e_mayOut {w₁ w₂ : World} {O₂ : Key → Prop} {A : Annotations} (hH : P8eHyp w₁ w₂ O₂ A)
    {π₁ : Place} {o : Outcome} (h : MayOut w₁ π₁ o) (hag : SimAgree w₁ w₂ (fun _ => False) O₂ π₁)
    (hok : AccOk w₁ w₂ π₁) {π₂ : Place} (hπ : PRel w₂ π₁ π₂) : Covered w₂ π₂ o :=
  match h with
  | .step hA hr =>
    (p8e_aStepC hH hA hr (fun r hr' o' hm r' hp =>
      p8e_mayOut hH (hr r hr' o' hm) (hag.read (.step hA hr hr')) (hok.read (.step hA hr hr'))
        hp) hag hok hπ).1
  | .free h₁ hp hv =>
    Covered.free (Covered.mayBePresent (p8e_mayOut hH h₁ hag hok hπ) hp) hv
  | .split h₁ h₂ hne hv =>
    split_cov (p8e_mayOut hH h₁ hag hok hπ) (p8e_mayOut hH h₂ hag hok hπ) hne hv
  | .opened hb hD hm hs hv => by
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    exact opened_cov hH.sim hag.local hΦ hb hD hm hs hv
  | .unknown he hv => Covered.of_mayOut (.unknown (FRel.isElement hπ he) hv)
  | .element hk ht ho => by
    have hagL := hag.dep (.bound .here hk)
    have hokL := hok.dep (.bound .here hk)
    have hF : ForceCov w₂ _ _ := fun t₂ htr => p8e_forceOut hH ho
      (fun e Φ' heq => by subst heq; exact hag.dep (.elem (.bound .here hk) ht))
      (fun e Φ' heq => by subst heq; exact hok.dep (.elem (.bound .here hk) ht)) htr
    have hel := fun Ψl' (hFl : FRel w₂ _ Ψl') =>
      p8e_elemFrom hH ht hagL hokL (π₂ := ⟨Ψl', _⟩) ⟨rfl, hFl⟩
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    obtain ⟨Ψl', hk₂, hFl⟩ := bound_zero hΦ hk
    exact element_cov hH.sim hk₂ (hel Ψl' hFl) ho hF
  | .pick hx h₁ hp ht ho => by
    have hagL := hag.dep (.pick .here hx)
    have hokL := hok.dep (.pick .here hx)
    have hF : ForceCov w₂ _ _ := fun t₂ htr => p8e_forceOut hH ho
      (fun e Φ' heq => by subst heq; exact hag.dep (.elem (.pick .here hx) ht))
      (fun e Φ' heq => by subst heq; exact hok.dep (.elem (.pick .here hx) ht)) htr
    have hc₁ := fun Ψ (hΦ : FRel w₂ _ Ψ) =>
      p8e_mayOut hH h₁ hagL hokL (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    have hel := fun Ψ (hΦ : FRel w₂ _ Ψ) =>
      p8e_elemFrom hH ht hagL hokL (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    obtain ⟨o₁', h₁', hp'⟩ := Covered.mayBePresent (hc₁ Ψ hΦ) hp
    exact pick_cov hH.sim hx h₁' hp' (hel Ψ hΦ) ho hF
  | .pickFree hx h₁ hp hv => by
    have hc₁ := fun Ψ (hΦ : FRel w₂ _ Ψ) => p8e_mayOut hH h₁ (hag.dep (.pick .here hx))
      (hok.dep (.pick .here hx)) (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    obtain ⟨o₁', h₁', hp'⟩ := Covered.mayBePresent (hc₁ Ψ hΦ) hp
    exact Covered.of_mayOut (.pickFree hx h₁' hp' hv)
  | .product h₁ hp ho => by
    have hc₁ := fun Ψ (hΦ : FRel w₂ _ Ψ) => p8e_mayOut hH h₁ (hag.dep (.list .here rfl))
      (hok.dep (.list .here rfl)) (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    have hcb := fun Ψ (hΦ : FRel w₂ _ Ψ) => p8e_mayOut hH ho (hag.read (.body rfl h₁ hp))
      (hok.read (.body rfl h₁ hp))
      (π₂ := ⟨Ψ.extend _ (.pending _ Ψ) 0, _⟩) ⟨rfl, .keep hΦ (.pending hΦ)⟩
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    obtain ⟨o₁', h₁', hp'⟩ := Covered.mayBePresent (hc₁ Ψ hΦ) hp
    exact product_cov h₁' hp' (hcb Ψ hΦ)
  | .changing hb hc hv => by
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    exact Covered.free (p8_changing hb hc hok hΦ).1 hv
termination_by structural h

theorem p8e_mayRead {w₁ w₂ : World} {O₂ : Key → Prop} {A : Annotations} (hH : P8eHyp w₁ w₂ O₂ A)
    {π₁ ρ₁ : Place} (h : MayRead' w₁ π₁ ρ₁) (hfl : Place.Flows π₁ ρ₁)
    (hn : w₂.Rows → ¬ DataRead w₂ ρ₁) (hag : SimAgree w₁ w₂ (fun _ => False) O₂ π₁)
    (hok : AccOk w₁ w₂ π₁) {π₂ : Place} (hπ : PRel w₂ π₁ π₂) :
    ∃ ρ₂, PRel w₂ ρ₁ ρ₂ ∧ MayRead' w₂ π₂ ρ₂ :=
  match h with
  | .step hA hr hρ =>
    (p8e_aStepC hH hA hr (fun r hr' o' hm r' hp =>
      p8e_mayOut hH (hr r hr' o' hm) (hag.read (.step hA hr hr')) (hok.read (.step hA hr hr'))
        hp) hag hok hπ).2 _ hρ hfl hn
  | .listOf (l := l) hb hc => by
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    exact ⟨⟨Ψ, l⟩, ⟨rfl, hΦ⟩, (p8_changing hb hc hok hΦ).2⟩
  | .body (e := e) (l := l) (b := b) hb h₁ hp => by
    have hc₁ := fun Ψ (hΦ : FRel w₂ _ Ψ) => p8e_mayOut hH h₁ (hag.dep (.list .here hb))
      (hok.dep (.list .here hb)) (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    obtain ⟨o₁', h₁', hp'⟩ := Covered.mayBePresent (hc₁ Ψ hΦ) hp
    exact ⟨⟨Ψ.extend e (.pending l Ψ) 0, b⟩, ⟨rfl, .keep hΦ (.pending hΦ)⟩, .body hb h₁' hp'⟩
  | .element (e := e) hk ht => by
    have hel := fun Ψl' (hFl : FRel w₂ _ Ψl') => p8e_elemFrom hH ht
      (hag.dep (.bound .here hk)) (hok.dep (.bound .here hk)) (π₂ := ⟨Ψl', _⟩) ⟨rfl, hFl⟩
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    obtain ⟨Ψl', hk₂, hFl⟩ := bound_zero hΦ hk
    cases hel Ψl' hFl with
    | ordinary hw he ht => exact absurd ⟨_, .elem _, he, ht⟩ (hn hw)
    | @pending _ _ Φt Ψt hEF hF => exact ⟨⟨Ψt, e⟩, ⟨rfl, hF⟩, .element hk₂ hEF⟩
  | .pick (e := e) hx h₁ hp ht => by
    have hagL := hag.dep (.pick .here hx)
    have hokL := hok.dep (.pick .here hx)
    have hc₁ := fun Ψ (hΦ : FRel w₂ _ Ψ) =>
      p8e_mayOut hH h₁ hagL hokL (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    have hel := fun Ψ (hΦ : FRel w₂ _ Ψ) =>
      p8e_elemFrom hH ht hagL hokL (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    obtain ⟨o₁', h₁', hp'⟩ := Covered.mayBePresent (hc₁ Ψ hΦ) hp
    cases hel Ψ hΦ with
    | ordinary hw he ht => exact absurd ⟨_, .elem _, he, ht⟩ (hn hw)
    | @pending _ _ Φt Ψt hEF hF => exact ⟨⟨Ψt, e⟩, ⟨rfl, hF⟩, .pick hx h₁' hp' hEF⟩
  | .keyElem (e := e) hx h₁ hp ht => by
    have hagL := hag.read (keyList_read hx h₁ hp)
    have hokL := hok.read (keyList_read hx h₁ hp)
    have hc₁ := fun Ψ (hΦ : FRel w₂ _ Ψ) =>
      p8e_mayOut hH h₁ hagL hokL (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    have hel := fun Ψ (hΦ : FRel w₂ _ Ψ) =>
      p8e_elemFrom hH ht hagL hokL (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    obtain ⟨o₁', h₁', hp'⟩ := Covered.mayBePresent (hc₁ Ψ hΦ) hp
    cases hel Ψ hΦ with
    | ordinary hw he ht => exact absurd ⟨_, .elem _, he, ht⟩ (hn hw)
    | @pending _ _ Φt Ψt hEF hF => exact ⟨⟨Ψt, e⟩, ⟨rfl, hF⟩, .keyElem hx h₁' hp' hEF⟩
  | .keyPlace hx h₁ hp ht hj hk hρ => by
    have hagL := hag.read (keyList_read hx h₁ hp)
    have hokL := hok.read (keyList_read hx h₁ hp)
    have hc₁ := fun Ψ (hΦ : FRel w₂ _ Ψ) =>
      p8e_mayOut hH h₁ hagL hokL (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    have hel := fun Ψ (hΦ : FRel w₂ _ Ψ) =>
      p8e_elemFrom hH ht hagL hokL (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    have hF : ForceCov w₂ _ _ := fun t₂ htr => p8e_forceOut hH hj
      (fun e Φ' heq => by subst heq; exact hagL.dep (.elem .here ht))
      (fun e Φ' heq => by subst heq; exact hokL.dep (.elem .here ht)) htr
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    obtain ⟨o₁', h₁', hp'⟩ := Covered.mayBePresent (hc₁ Ψ hΦ) hp
    obtain ⟨t'', j', hEF, hFo, hIj, -⟩ := elem_inst hH.sim (hel Ψ hΦ) hj hF
    obtain ⟨ps', hk', hf⟩ := keyPlaces_rel hIj hk
    rw [hH.sim.prog] at hk'
    obtain ⟨r', hr'', hpr⟩ := Lemma.Link.QuerySearch.forall₂_mem_left hf hρ
    exact ⟨r', hpr, .keyPlace hx h₁' hp' hEF hFo hk' hr''⟩
  | .supplied hb hD hm hr hsh hf hu hρ =>
    absurd hfl (p8e_supplied_not_flows hb)
termination_by structural h

theorem p8e_elemFrom {w₁ w₂ : World} {O₂ : Key → Prop} {A : Annotations} (hH : P8eHyp w₁ w₂ O₂ A)
    {π₁ : Place} {t : Thunk} (h : ElemFrom w₁ π₁ t) (hag : SimAgree w₁ w₂ (fun _ => False) O₂ π₁)
    (hok : AccOk w₁ w₂ π₁) {π₂ : Place} (hπ : PRel w₂ π₁ π₂) : ElemCov w₂ π₂ t :=
  match h with
  | .list hm hv ht => (Covered.list (p8e_mayOut hH hm hag hok hπ) hv).2 _ ht
  | .map h₁ hp => by
    have hc₁ := fun Ψ (hΦ : FRel w₂ _ Ψ) => p8e_mayOut hH h₁ (hag.dep (.list .here rfl))
      (hok.dep (.list .here rfl)) (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    obtain ⟨o₁', h₁', hp'⟩ := Covered.mayBePresent (hc₁ Ψ hΦ) hp
    exact .pending (.map h₁' hp') (.keep hΦ (.pending hΦ))
  | .pass hr hf ht => by
    refine p8e_elem_data hH ht (fun hn => ?_)
    obtain ⟨ρ₂, hpr, hrd⟩ := p8e_mayRead hH hr hf hn hag hok hπ
    obtain ⟨ρ₂', hpr', hrd', hf'⟩ := (hok.at hπ).pass _ ρ₂ hn hr hf hpr hrd
    exact ElemCov.pass hrd' hf' (p8e_elemFrom hH ht (hag.read hr) (hok.read hr) hpr')
  | .member (Φ := Φ) (e := e) (l := l) (ds := ds) (ty := ty) (j := j) (m := m) hj hD hm hr ht => by
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    have hre := project_reads_operand hr
    have hop : ∀ ρ₂, PRel w₂ ⟨Φ, e⟩ ρ₂ → ∃ o, Covered w₂ ρ₂ o :=
      fun ρ₂ hp => ⟨_, p8e_mayOut hH hj (hag.read hre) (hok.read hre) hp⟩
    obtain ⟨j', hj', hI⟩ := Covered.inst
      (p8e_mayOut hH hj (hag.read hre) (hok.read hre) (π₂ := ⟨Ψ, e⟩) ⟨rfl, hΦ⟩)
    have hD₂ := def_sim hH.sim hI hD
    have hpr : PRel w₂ ⟨j.frame l, m.expr⟩ ⟨j'.frame l, m.expr⟩ :=
      ⟨rfl, FRel.ofInstance hI (some l)⟩
    obtain ⟨o, hco⟩ := p8e_memberRead hH hr rfl hag hok hop _ hpr
    obtain ⟨o₂, ho₂⟩ := Covered.exists_mayOut hco
    have hrd : MayRead' w₂ ⟨Ψ, .project e l ds ty⟩ ⟨j'.frame l, m.expr⟩ :=
      MayRead'.step (AStep.member hj' hD₂ hm (memo1_self _ o₂)) (memo1_hr ho₂ _) (by simp)
    exact ElemCov.lift (fun t' h' => ElemFrom.member hj' hD₂ hm hrd h')
      (p8e_elemFrom hH ht (hag.read hr) (hok.read hr) hpr)
  | .picked (e := e) hx h₁ hp hl ht => by
    refine p8e_elem_data hH ht (fun hn => ?_)
    have hagL := hag.dep (.pick .here hx)
    have hokL := hok.dep (.pick .here hx)
    have ihO := fun Φ₂ (hΦ : FRel w₂ _ Φ₂) =>
      p8e_mayOut hH h₁ hagL hokL (π₂ := ⟨Φ₂, _⟩) ⟨rfl, hΦ⟩
    have ihL := fun Φ₂ (hΦ : FRel w₂ _ Φ₂) =>
      p8e_elemFrom hH hl hagL hokL (π₂ := ⟨Φ₂, _⟩) ⟨rfl, hΦ⟩
    have ihT := fun Ψ₂ (hΨ : FRel w₂ _ Ψ₂) =>
      p8e_elemFrom hH ht (hag.dep (.elem (.pick .here hx) hl))
        (hok.dep (.elem (.pick .here hx) hl)) (π₂ := ⟨Ψ₂, e⟩) ⟨rfl, hΨ⟩
    obtain ⟨Φ₂, rfl, hΦ⟩ := prel_mk hπ
    exact QuerySimElem.sim_picked hx hp (ihO Φ₂ hΦ) (ihL Φ₂ hΦ) hn ihT
  | .head (l := l) (e := e) hl hv ho ht => by
    refine p8e_elem_data hH ht (fun hn => ?_)
    have hdE : World.Dep w₁ _ ⟨_, e⟩ := .elem (.pick (x := .first l) .here rfl) (.list hl hv List.mem_cons_self)
    have ihO := fun Φ₂ (hΦ : FRel w₂ _ Φ₂) => p8e_mayOut hH hl (hag.dep (.pick (x := .first l) .here rfl))
      (hok.dep (.pick (x := .first l) .here rfl)) (π₂ := ⟨Φ₂, _⟩) ⟨rfl, hΦ⟩
    have ihE := fun Ψ₂ (hΨ : FRel w₂ _ Ψ₂) => Covered.exists_mayOut
      (p8e_mayOut hH ho (hag.dep hdE) (hok.dep hdE) (π₂ := ⟨Ψ₂, e⟩) ⟨rfl, hΨ⟩)
    have ihT := fun Ψ₂ (hΨ : FRel w₂ _ Ψ₂) =>
      p8e_elemFrom hH ht (hag.dep hdE) (hok.dep hdE) (π₂ := ⟨Ψ₂, e⟩) ⟨rfl, hΨ⟩
    obtain ⟨Φ₂, rfl, hΦ⟩ := prel_mk hπ
    exact QuerySimElem.sim_head hv (ihO Φ₂ hΦ) ihE hn ihT
  | .tail (l := l) (e := e) hl hv hlt ho ht => by
    refine p8e_elem_data hH ht (fun hn => ?_)
    have hdE : World.Dep w₁ _ ⟨_, e⟩ :=
      .elem (.pick (x := .last l) .here rfl) (.list hl hv (List.mem_of_getLast? hlt))
    have ihO := fun Φ₂ (hΦ : FRel w₂ _ Φ₂) => p8e_mayOut hH hl (hag.dep (.pick (x := .last l) .here rfl))
      (hok.dep (.pick (x := .last l) .here rfl)) (π₂ := ⟨Φ₂, _⟩) ⟨rfl, hΦ⟩
    have ihE := fun Ψ₂ (hΨ : FRel w₂ _ Ψ₂) => Covered.exists_mayOut
      (p8e_mayOut hH ho (hag.dep hdE) (hok.dep hdE) (π₂ := ⟨Ψ₂, e⟩) ⟨rfl, hΨ⟩)
    have ihT := fun Ψ₂ (hΨ : FRel w₂ _ Ψ₂) =>
      p8e_elemFrom hH ht (hag.dep hdE) (hok.dep hdE) (π₂ := ⟨Ψ₂, e⟩) ⟨rfl, hΨ⟩
    obtain ⟨Φ₂, rfl, hΦ⟩ := prel_mk hπ
    exact QuerySimElem.sim_tail hv hlt (ihO Φ₂ hΦ) ihE hn ihT
  | .found (l := l) (cond := cond) (e := e) (k := k) (o := o) hl hv hk hf hc hch ho ht => by
    refine p8e_elem_data hH ht (fun hn => ?_)
    have hA := ElemReads.found_aStep hl hv hk hf hc hch (o := o)
    have hrs := ElemReads.single_reads ho
    have hdE : World.Dep w₁ _ ⟨_, e⟩ :=
      .elem (.pick (x := .find l cond) .here rfl) (.list hl hv (List.mem_of_getElem? hk))
    have ihO := fun Φ₂ (hΦ : FRel w₂ _ Φ₂) => p8e_mayOut hH hl (hag.dep (.pick (x := .find l cond) .here rfl))
      (hok.dep (.pick (x := .find l cond) .here rfl)) (π₂ := ⟨Φ₂, _⟩) ⟨rfl, hΦ⟩
    have ihF := fun Φ₂ (hΦ : FRel w₂ _ Φ₂) k' t' t₂ (hk' : k' < k) (ht' : _ = some t')
        (htr : TRel w₂ t' t₂) => p8e_mayOut hH (hf k' t' hk' ht')
      (hag.read (.step hA (hrs _) (mem_take_eps (pre := [_]) ht' (by omega))))
      (hok.read (.step hA (hrs _) (mem_take_eps (pre := [_]) ht' (by omega))))
      (π₂ := ⟨Φ₂.extend _ t₂ (k' + 1), _⟩) ⟨rfl, .keep hΦ htr⟩
    have ihC := fun Φ₂ (hΦ : FRel w₂ _ Φ₂) Ψ₂ (hΨ : FRel w₂ _ Ψ₂) => p8e_mayOut hH hc
      (hag.read (.step hA (hrs _) (mem_take_eps (pre := [_]) hk (by omega))))
      (hok.read (.step hA (hrs _) (mem_take_eps (pre := [_]) hk (by omega))))
      (π₂ := ⟨Φ₂.extend _ (.pending e Ψ₂) (k + 1), _⟩) ⟨rfl, .keep hΦ (.pending hΨ)⟩
    have ihE := fun Ψ₂ (hΨ : FRel w₂ _ Ψ₂) => Covered.exists_mayOut
      (p8e_mayOut hH ho (hag.dep hdE) (hok.dep hdE) (π₂ := ⟨Ψ₂, e⟩) ⟨rfl, hΨ⟩)
    have ihT := fun Ψ₂ (hΨ : FRel w₂ _ Ψ₂) =>
      p8e_elemFrom hH ht (hag.dep hdE) (hok.dep hdE) (π₂ := ⟨Ψ₂, e⟩) ⟨rfl, hΨ⟩
    obtain ⟨Φ₂, rfl, hΦ⟩ := prel_mk hπ
    exact QuerySimElem.sim_found hv hk (ihO Φ₂ hΦ) (ihF Φ₂ hΦ) (ihC Φ₂ hΦ) (hH.sim.fix₂ _) ihE hn ihT
  | .fallback hb hr ho ht => by
    have hd := ElemReads.fallback_read hb hr ho
    have ihE := fun Φ₂ (hΦ : FRel w₂ _ Φ₂) => Covered.exists_mayOut
      (p8e_mayOut hH ho (hag.read hd) (hok.read hd) (π₂ := ⟨Φ₂, _⟩) ⟨rfl, hΦ⟩)
    have ihT := fun Φ₂ (hΦ : FRel w₂ _ Φ₂) =>
      p8e_elemFrom hH ht (hag.read hd) (hok.read hd) (π₂ := ⟨Φ₂, _⟩) ⟨rfl, hΦ⟩
    obtain ⟨Φ₂, rfl, hΦ⟩ := prel_mk hπ
    exact QuerySimElem.sim_fallback hb (FRel.instance hΦ) (hH.none₂ _) (ihE Φ₂ hΦ) (ihT Φ₂ hΦ)
termination_by structural h

/-- A place that a projection reads may have an outcome at every target place it becomes, when its
operand may. -/
theorem p8e_memberRead {w₁ w₂ : World} {O₂ : Key → Prop} {A : Annotations} (hH : P8eHyp w₁ w₂ O₂ A)
    {π : Place} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {ρ : Place}
    (h : MayRead' w₁ π ρ) (hx : π.expr = .project e l ds ty) (hag : SimAgree w₁ w₂ (fun _ => False) O₂ π)
    (hok : AccOk w₁ w₂ π) (hop : ∀ ρ₂, PRel w₂ ⟨π.frame, e⟩ ρ₂ → ∃ o, Covered w₂ ρ₂ o) :
    ∀ ρ₂, PRel w₂ ρ ρ₂ → ∃ o, Covered w₂ ρ₂ o :=
  match h with
  | .step hA hr hρ =>
    project_read_cov hx hA (fun r hr' o' hm r' hp => p8e_mayOut hH (hr r hr' o' hm)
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

theorem p8e_forceOut {w₁ w₂ : World} {O₂ : Key → Prop} {A : Annotations} (hH : P8eHyp w₁ w₂ O₂ A)
    {t : Thunk} {o : Outcome} (h : ForceOut w₁ t o)
    (hag : ∀ e Φ, t = .pending e Φ → SimAgree w₁ w₂ (fun _ => False) O₂ ⟨Φ, e⟩)
    (hok : ∀ e Φ, t = .pending e Φ → AccOk w₁ w₂ ⟨Φ, e⟩)
    {t₂ : Thunk} (ht : TRel w₂ t t₂) : ForceCovered w₂ t₂ o :=
  match h with
  | .ready => ready_fcov ht
  | .pending hm =>
    pending_fcov (fun Ψ₂ hF => p8e_mayOut hH hm (hag _ _ rfl) (hok _ _ rfl)
      (π₂ := ⟨Ψ₂, _⟩) ⟨rfl, hF⟩) ht
termination_by structural h

/-- The rule of a world (`AStep`), with the coverage of what it reads from its memo. -/
theorem p8e_aStepC {w₁ w₂ : World} {O₂ : Key → Prop} {A : Annotations} (hH : P8eHyp w₁ w₂ O₂ A) {M : Memo}
    {π₁ : Place} {rs : List Place} {o : Outcome} (h : AStep w₁ M π₁ rs o)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w₁ r o') (hc : HCov w₂ M rs)
    (hag : SimAgree w₁ w₂ (fun _ => False) O₂ π₁) (hok : AccOk w₁ w₂ π₁) {π₂ : Place} (hπ : PRel w₂ π₁ π₂) :
    StepCovF w₂ π₁ π₂ rs o :=
  match h with
  | .step hs he _ => p8e_step hH.sim hH.none₂ hs he hag.local (fun r hr' o' hm =>
      ⟨hr r hr' o' hm, fun r' hp => hc r hr' o' hm r' hp⟩) hπ
  | .supplied hb hD hm hs ho => by
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    refine p8e_flows ?_
    exact supplied_cov hH.sim hag.local hΦ hb hD hm hs ho
  | .openReads _ _ _ hs _ _ _ => absurd hs (p8e_not_supplies hH.sim)
  | .member hj hD hm hM => by
    have hcj := fun Ψ (hΦ : FRel w₂ _ Ψ) => p8e_mayOut hH hj
      (hag.read (.step (.member hj hD hm hM) hr (by simp)))
      (hok.read (.step (.member hj hD hm hM) hr (by simp))) (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    refine p8e_flows ?_
    exact member_cov hH.sim hΦ (hcj Ψ hΦ) hD hm hM hc
  | .head hl hv hF => by
    have hcl := fun Ψ (hΦ : FRel w₂ _ Ψ) => p8e_mayOut hH hl
      (hag.read (.step (.head hl hv hF) hr (by simp)))
      (hok.read (.step (.head hl hv hF) hr (by simp))) (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    refine p8e_flows_data ?_
    exact head_cov hΦ (hcl Ψ hΦ) hv hF (hc.sub fun r hr' => List.mem_cons_of_mem _ hr')
      ((hH.sim.dataMemo hr).sub fun r hr' => List.mem_cons_of_mem _ hr')
  | .tail hl hv ht hF => by
    have hcl := fun Ψ (hΦ : FRel w₂ _ Ψ) => p8e_mayOut hH hl
      (hag.read (.step (.tail hl hv ht hF) hr (by simp)))
      (hok.read (.step (.tail hl hv ht hF) hr (by simp))) (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    refine p8e_flows_data ?_
    exact tail_cov hΦ (hcl Ψ hΦ) hv ht hF (hc.sub fun r hr' => List.mem_cons_of_mem _ hr')
      ((hH.sim.dataMemo hr).sub fun r hr' => List.mem_cons_of_mem _ hr')
  | .found hl hv ht hf hcd hF hch => by
    have hA := AStep.found hl hv ht hf hcd hF hch
    have hcl := fun Ψ (hΦ : FRel w₂ _ Ψ) => p8e_mayOut hH hl
      (hag.read (.step hA hr (by simp))) (hok.read (.step hA hr (by simp)))
      (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    have hcf := fun k' t' (hk : k' < _) (ht' : _ = some t') Ψ'
        (hF' : FRel w₂ _ Ψ') => p8e_mayOut hH (hf k' t' hk ht')
      (hag.read (.step hA hr (mem_take_eps (pre := [_]) ht' (by omega))))
      (hok.read (.step hA hr (mem_take_eps (pre := [_]) ht' (by omega))))
      (π₂ := ⟨Ψ', _⟩) ⟨rfl, hF'⟩
    have hcc := fun Ψ' (hF' : FRel w₂ _ Ψ') => p8e_mayOut hH hcd
      (hag.read (.step hA hr (mem_take_eps (pre := [_]) ht (by omega))))
      (hok.read (.step hA hr (mem_take_eps (pre := [_]) ht (by omega))))
      (π₂ := ⟨Ψ', _⟩) ⟨rfl, hF'⟩
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    refine p8e_flows_data ?_
    exact found_cov hΦ (hcl Ψ hΦ) hv ht hcf hcc hF (hc.sub fun r hr' => by simp [hr'])
      ((hH.sim.dataMemo hr).sub fun r hr' => by simp [hr'])
      hH.sim.fix₂
  | .keys hx hl hv hK ho => by
    have hA := AStep.keys (M := M) hx hl hv hK ho
    have hcl := fun Ψ (hΦ : FRel w₂ _ Ψ) => p8e_mayOut hH hl
      (hag.read (.step hA hr (by simp))) (hok.read (.step hA hr (by simp)))
      (π₂ := ⟨Ψ, _⟩) ⟨rfl, hΦ⟩
    have hKC := p8e_keysW hH hK
      (fun ρ hρ => hag.read (.step hA hr (List.mem_cons_of_mem _ hρ)))
      (fun ρ hρ => hok.read (.step hA hr (List.mem_cons_of_mem _ hρ)))
    obtain ⟨Ψ, rfl, hΦ⟩ := prel_mk hπ
    refine p8e_flows_data ?_
    exact keys_cov hH.sim hΦ hx (hcl Ψ hΦ) hv hKC ho
termination_by structural h

/-- What `unique` and `index` read in the world, covered (`KeysC`). -/
theorem p8e_keysW {w₁ w₂ : World} {O₂ : Key → Prop} {A : Annotations} (hH : P8eHyp w₁ w₂ O₂ A)
    {ts : List Thunk} {rs : List Place} {os : List Outcome} (h : KeysW w₁ ts rs os)
    (hag : ∀ ρ ∈ rs, SimAgree w₁ w₂ (fun _ => False) O₂ ρ) (hok : ∀ ρ ∈ rs, AccOk w₁ w₂ ρ) :
    KeysC w₁ w₂ ts rs os :=
  match h with
  | .nil => .nil
  | .cons hF hp hl hk hr =>
    .cons hF (fun t₂ htr => p8e_forceOut hH hF
        (fun e Φ' heq => by subst heq; exact hag _ (by simp [Thunk.reads]))
        (fun e Φ' heq => by subst heq; exact hok _ (by simp [Thunk.reads])) htr) hp hl
      (fun n p x h1 h2 p' hpp => p8e_mayOut hH (hk n p x h1 h2)
        (hag p (by simp [List.mem_of_getElem? h1])) (hok p (by simp [List.mem_of_getElem? h1])) hpp)
      (p8e_keysW hH hr (fun ρ hρ => hag ρ (by simp [hρ])) (fun ρ hρ => hok ρ (by simp [hρ])))
  | .none hF hn hr =>
    .none hF (fun t₂ htr => p8e_forceOut hH hF
        (fun e Φ' heq => by subst heq; exact hag _ (by simp [Thunk.reads]))
        (fun e Φ' heq => by subst heq; exact hok _ (by simp [Thunk.reads])) htr) hn
      (p8e_keysW hH hr (fun ρ hρ => hag ρ (by simp [hρ])) (fun ρ hρ => hok ρ (by simp [hρ])))
termination_by structural h

end

/-! ## The accepting pair -/

/-- The world of an accepted request that supplies what it supplies and may yet supply nothing. -/
noncomputable abbrev p8e_src (τ : Ctx) : World :=
  ⟨τ, fun _ _ => False, False, fun _ => False, 0⟩

/-! ## The places of the source are at the sites of their paths -/

namespace AccSited

open Ren FramesSitedProof QueryDepthW.Rank

/-- The source world is ranked: it gives no rows and supplies nothing. -/
theorem ranked_src {τ : Ctx} {A : Annotations} (hτ : Setup τ A) :
    RankedWorld (p8e_src τ) A :=
  ranked_world ⟨⟨hτ⟩, fun h => h, fun _ _ h => h.elim⟩

/-- The source world and the widening world of its request differ only in what they may yet
supply. -/
theorem twin_src (τ : Ctx) :
    RKA.Twin (Ctx.wideningCh τ (fun _ => False)) (p8e_src τ) where
  prog := rfl
  rows := rfl
  gives := fun h => h
  ev := rfl
  leaf := fun _ h => h
  leaf2 := fun _ h hn => absurd h hn

/-- Every place that a good place in a sited frame depends on is good and in a sited frame. -/
theorem sit_dep {w : World} {A : Annotations} (hS : Setup w.ctx A) (hR : RankedWorld w A)
    {π ρ : Place} (h : World.Dep w π ρ) (hg : GoodP w A π) (hF : AtF (GW w) π.frame) :
    GoodP w A ρ ∧ AtF (GW w) ρ.frame := by
  induction h with
  | here => exact ⟨hg, hF⟩
  | read _ hr ih =>
    obtain ⟨g, f⟩ := ih
    exact ⟨(hR.read g hr).1, sit_mayRead hS hR hr g f⟩
  | list _ hb ih =>
    obtain ⟨g, f⟩ := ih
    exact ⟨(hR.operand g (Or.inl (by simp [hb]))).1, f⟩
  | pick _ hx ih =>
    obtain ⟨g, f⟩ := ih
    exact ⟨(hR.operand g (Or.inr (Or.inl hx))).1, f⟩
  | bound _ hk ih =>
    obtain ⟨g, f⟩ := ih
    exact ⟨(hR.element g hk).1, pending_frame (bound_frame f hk)⟩
  | elem _ ht ih =>
    obtain ⟨g, f⟩ := ih
    exact ⟨(hR.elem g ht).1, pending_frame (sit_elem hS hR ht g f)⟩

/-- The places of an answer are good in the source world and in sited frames. -/
theorem answer_sited {τ : Ctx} {A : Annotations} {es : List Entry} (hτ : Setup τ A)
    (hT : TotalLaw τ es) : ∀ (i : Nat) (e : Entry), es[i]? = some e →
      GoodP (p8e_src τ) A e.place ∧ AtF (GW (p8e_src τ)) e.place.frame := by
  have hA := hT.1
  have hR := ranked_src hτ
  have hel : ∀ e ∈ es, ¬ e.place.IsElement :=
    fun e he => entry_not_element hτ hA hT.placedIn he
  have hmay := answer_mayOut (w := p8e_src τ) hA rfl (fun _ h => h) hel
  have hgood : ∀ e ∈ es, GoodP (p8e_src τ) A e.place :=
    fun e he => RKA.tP (twin_src τ) (answer_good_widening hτ (fun _ => False) hT e he)
  have hstep : ∀ (i : Nat) (e : Entry), es[i]? = some e →
      SoundHold (Check.site (GW (p8e_src τ))) (Memo.ofEntries (es.take i)) →
      HoldF (Check.site (GW (p8e_src τ))) e.place.frame →
      HoldO (Check.site (GW (p8e_src τ))) e.outcome ∧
        ∀ r ∈ e.reads, HoldF (Check.site (GW (p8e_src τ))) r.frame := by
    intro i e he hM hF
    have hmem := List.mem_of_getElem? he
    have hs : AStep (p8e_src τ) (Memo.ofEntries (es.take i)) e.place e.reads e.outcome :=
      .step (hA.2 i e he) (hel e hmem) (fun _ _ _ h => h)
    have hr : ∀ r ∈ e.reads, ∀ o', Memo.ofEntries (es.take i) r = some o' →
        MayOut (p8e_src τ) r o' := by
      intro r _ o' hm
      obtain ⟨k, a, hk, hka, hap, hao⟩ := Memo.ofEntries_take hm
      have := (hmay k a hka).1
      rw [hap, hao] at this
      exact this
    have hg := hgood e hmem
    exact sit_aStep (w := p8e_src τ) hτ hR hs hg hF (fun r h => (hR.step hg hs hr r h).1)
      (fun r _ hFr o' hm => hM r o' hm hFr)
  intro i e he
  exact ⟨hgood e (List.mem_of_getElem? he),
    hold_all' hA hT.placedIn (AtI.mk (ms_root τ) (by simp)) hstep
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) i e he⟩

end AccSited

/-- At the fixpoint, a place that changes in the world of the requests that a plan accepts may have
a `present` source there. -/
theorem accepting_fix {c : Ctx} {A : Annotations} (ρ : Place)
    (hc : (c.accepting A).Changes ρ) : MayBePresent (c.accepting A) ρ :=
  ((QueryDepthW.Fix.fix_existsA (c := c) (A := A) ρ).mp hc).2

theorem p8e_hyp {c τ : Ctx} {A : Annotations} (hS : Setup c A)
    (hτ : Setup τ A) (hacc : c.Accepts τ) :
    P8eHyp (p8e_src τ) (c.accepting A) (fun k => c.evidence.KeyOf c.prog k) A where
  sim := SimWorlds.accepting hS hτ hacc accepting_fix
  none₂ := fun _ => rfl
  hyp₁ := ⟨hτ⟩
  nodup := labels_nodup hτ

/-- At every place of the source, the restricted simulation has what it needs. -/
theorem p8e_accOk {c τ : Ctx} {A : Annotations} (π : Place) :
    AccOk (p8e_src τ) (c.accepting A) π :=
  ⟨fun _ _ _ hκ => simOkAtR_all hκ, fun _ _ _ _ _ _ hc => hc.elim⟩

/-- **P8e.** What a place of the source may be is covered at every related place of the
world of the requests that a plan of the program accepts. -/
theorem sim_mayOut_accepting {c τ : Ctx} {A : Annotations} (hS : Setup c A)
    (hτ : Setup τ A) (hacc : c.Accepts τ) {π₁ π₂ : Place} {o : Outcome}
    (h : MayOut (p8e_src τ) π₁ o) (hg : GoodP (p8e_src τ) A π₁)
    (hF : FramesSitedProof.AtF (Ren.GW (p8e_src τ)) π₁.frame)
    (hπ : PRel (c.accepting A) π₁ π₂) : Covered (c.accepting A) π₂ o :=
  p8e_mayOut (p8e_hyp hS hτ hacc) h
    (SimAgree.of_global (KeyAgree.accepting hτ hacc) fun _ _ hd =>
      let h := AccSited.sit_dep hτ (AccSited.ranked_src hτ) hd hg hF
      ⟨by change GoodP _ τ.ann _; rw [hτ.ann]; exact h.1, h.2.instance'.holds⟩)
    (p8e_accOk (c := c) π₁) hπ

end Lemma.Ir
