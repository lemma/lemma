module
public import Proofs.QuerySimInherited
public import Proofs.QuerySimStepList6

/-! The rules of list operators followed from a source world into a target world: what such a rule gives and reads in the source is covered at a
related target place, from coverage of what it reads. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QuerySimStepList

open QuerySimStepBasic

/-- `product` over its elements, covered also when one element is the product. -/
theorem product_case {w₁ w : World} {M : Memo} {Φ Ψ : Frame} {l b : Expr} {v : Value}
    {ts : List Thunk} {os : List Outcome} {o : Outcome} (hδ : w₁.ctx.δ = w.ctx.δ)
    (hΦ : FRel w Φ Ψ) (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some ts)
    (hg : Gets M (elementPlaces (.product l b) Φ ts b) os)
    (ho : strict os (productOut w₁.ctx Φ) = some o)
    (hcov : HCov w M (⟨Φ, l⟩ :: elementPlaces (.product l b) Φ ts b))
    (hfix : ∀ ρ, w.Changes ρ → MayBePresent w ρ) :
    StepCov w ⟨Ψ, .product l b⟩ (⟨Φ, l⟩ :: elementPlaces (.product l b) Φ ts b) o := by
  refine strict_family (f' := fun _ => productOut w.ctx Ψ) hΦ (by intro k h; cases h) rfl hl hv
    hg ho hcov (fun _ vs vs' _ _ hvv hfv => productOut_sim hδ hvv hfv)
    (fun M' v' ts' os' o' h1 h2 h3 h4 => Step.product h1 h2 h3 h4)
    (fun M' o' h1 h2 => Step.productNone h1 h2) ?_ hfix
  intro vs hvs hfv hpx _ hel hcase
  cases o with
  | violation S hS => exact Covered.free hpx viol_free
  | val x =>
    rcases productOut_single hfv with hsc | rfl
    · exact Covered.free hpx (fun v' h' => by cases h'; exact hsc)
    · have hos := Lemma.Ir.mapM_value_eq hvs
      simp only [List.map_cons, List.map_nil] at hos
      subst hos
      obtain ⟨t, rfl, hMt⟩ := gets_single hg
      have hmem : (⟨Φ.extend (.product l b) t 1, b⟩ : Place) ∈
          (⟨Φ, l⟩ :: elementPlaces (.product l b) Φ [t] b) := by
        simp [elementPlaces]
      rcases hcase with hpL | ⟨hch, v', ts', hm', hv', hts⟩
      · have hcU := hcov _ hmem _ hMt ⟨Ψ.extend (.product l b) (.pending l Ψ) 0, b⟩
          ⟨rfl, FRel.elem hΦ one_ne_zero rfl hpL (hel t (List.mem_singleton_self _))⟩
        obtain ⟨o₁, h₁, hp₁⟩ := hpL
        exact (cov_pass (π := ⟨Ψ, .product l b⟩) (fun o' ho' => MayOut.product h₁ hp₁ ho')
          (fun _ _ => MayRead'.body rfl h₁ hp₁) ⟨rfl, _, 0, rfl⟩ hcU).1
      · exact product_single hΦ hm' hv' hts (fun r' hpr => hcov _ hmem _ hMt r' hpr) hch

end QuerySimStepList

open QuerySimStepBasic QuerySimStepList

theorem step_sim_list {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    {M : Memo} {π₁ π₂ : Place} {rs : List Place}
    {o : Outcome} (hW : SimWorlds w₁ w₂ O₁ O₂) (h : Step w₁.ctx M π₁ rs o)
    (he : ¬ π₁.IsElement) (hg : π₁.expr.simGroup = .list) (hag : LocalAgree w₁ w₂ O₁ O₂ π₁)
    (ih : ReadsCov w₁ w₂ M rs) (hπ : PRel w₂ π₁ π₂) :
    StepCovData w₂ π₂ rs o := by
  obtain ⟨Φ, e₁⟩ := π₁
  obtain ⟨Ψ, e₂⟩ := π₂
  obtain ⟨he₂, hΦ⟩ := hπ
  simp only at he₂ hΦ
  subst he₂
  have hfix := hW.fix₂
  have hcov : HCov w₂ M rs := fun r hr o hM r' hp => (ih r hr o hM).2 r' hp
  have hcL : ∀ l o', (⟨Φ, l⟩ : Place) ∈ rs → M ⟨Φ, l⟩ = some o' → Covered w₂ ⟨Ψ, l⟩ o' :=
    fun l o' hm hM => hcov _ hm _ hM _ ⟨rfl, hΦ⟩
  have data := hW.dataMemo (M := M) (rs := rs) (fun r hr o ho => (ih r hr o ho).1)
  cases h with
  | @list _ es ty =>
    apply StepCov.data
    have hrel : ORel w₂ (.val (.list (es.map fun e => Thunk.pending e Φ)))
        (.val (.list (es.map fun e => Thunk.pending e Ψ))) := by
      refine .val (vrel_list ?_)
      apply forall₂_of_idx (by simp)
      intro k x y hx hy
      simp only [List.getElem?_map, Option.map_eq_some_iff] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨a', ha', rfl⟩ := hy
      rw [ha] at ha'
      cases ha'
      exact .pending hΦ
    exact ⟨Or.inl ⟨_, MayOut.step (M := fun _ => none)
      (p5_stepN Step.list (by intro k h; cases h) rfl) (by simp), hrel⟩,
      by simp⟩
  | map hl hv =>
    apply StepCov.data
    exact map_case hΦ hl hv hcov hfix
  | mapNone hl hn =>
    apply StepCov.data
    exact none_caseC hΦ (hcL _ _ (by simp) hl) hn rfl
      (fun hch o' hn' => p5_step (Step.mapNone (memo1_self _ _) hn') (by intro k h; cases h) rfl
        hch)
  | @filter _ l cond ts os o v hl hv hgs ho =>
    apply StepCov.data
    refine strict_family (f' := fun ts' vs => some (.val (.list (keep ts' vs)))) hΦ
      (by intro k h; cases h) rfl hl hv hgs ho hcov ?_
      (fun M' v' ts' os' o' h1 h2 h3 h4 => Step.filter h1 h2 h3 h4)
      (fun M' o' h1 h2 => Step.filterNone h1 h2) ?_ hfix
    · intro ts' vs vs' hts _ hvv hfv
      have := Option.some.inj hfv
      subst this
      exact ⟨_, rfl, .val (vrel_list (keep_rel hts hvv))⟩
    · intro vs _ hfv hpx hrd hel _
      have := Option.some.inj hfv
      subst this
      exact Covered.of_present_list hpx rfl fun t ht =>
        ElemCov.pass hrd rfl (hel t (Lemma.Ir.ListKeysProof.keep_sub t ht))
  | filterNone hl hn =>
    apply StepCov.data
    exact none_caseC hΦ (hcL _ _ (by simp) hl) hn rfl
      (fun hch o' hn' => p5_step (Step.filterNone (memo1_self _ _) hn') (by intro k h; cases h) rfl
        hch)
  | @sort _ l key dir ts os o v hl hv hgs ho =>
    apply StepCov.data
    refine strict_family
      (f' := fun ts' vs => some (.val (.list (sortThunks (dir == .desc) ts' vs)))) hΦ
      (by intro k h; cases h) rfl hl hv hgs ho hcov ?_
      (fun M' v' ts' os' o' h1 h2 h3 h4 => Step.sort h1 h2 h3 h4)
      (fun M' o' h1 h2 => Step.sortNone h1 h2) ?_ hfix
    · intro ts' vs vs' hts _ hvv hfv
      have := Option.some.inj hfv
      subst this
      exact ⟨_, rfl, .val (vrel_list (sortThunks_rel _ hts hvv))⟩
    · intro vs _ hfv hpx hrd hel _
      have := Option.some.inj hfv
      subst this
      exact Covered.of_present_list hpx rfl fun t ht =>
        ElemCov.pass hrd rfl (hel t (BoundProof.sortThunks_sub t ht))
  | sortNone hl hn =>
    apply StepCov.data
    exact none_caseC hΦ (hcL _ _ (by simp) hl) hn rfl
      (fun hch o' hn' => p5_step (Step.sortNone (memo1_self _ _) hn') (by intro k h; cases h) rfl
        hch)
  | find hl hv hf =>
    exact find_case hΦ hl hv hf hcov data hfix
  | findNone hl hn =>
    apply StepCov.data
    exact none_caseC hΦ (hcL _ _ (by simp) hl) hn rfl
      (fun hch o' hn' => p5_step (Step.findNone (memo1_self _ _) hn') (by intro k h; cases h) rfl
        hch)
  | any hl hv hgj hj =>
    apply StepCov.data
    exact junction_family hΦ (by intro k h; cases h) rfl hl hv hgj hj hcov
      (fun M' v' ts' rs' os' o' h1 h2 h3 h4 => Step.any h1 h2 h3 h4)
      (fun M' o' h1 h2 => Step.anyNone h1 h2) hfix
  | anyNone hl hn =>
    apply StepCov.data
    exact none_caseC hΦ (hcL _ _ (by simp) hl) hn rfl
      (fun hch o' hn' => p5_step (Step.anyNone (memo1_self _ _) hn') (by intro k h; cases h) rfl
        hch)
  | all hl hv hgj hj =>
    apply StepCov.data
    exact junction_family hΦ (by intro k h; cases h) rfl hl hv hgj hj hcov
      (fun M' v' ts' rs' os' o' h1 h2 h3 h4 => Step.all h1 h2 h3 h4)
      (fun M' o' h1 h2 => Step.allNone h1 h2) hfix
  | allNone hl hn =>
    apply StepCov.data
    exact none_caseC hΦ (hcL _ _ (by simp) hl) hn rfl
      (fun hch o' hn' => p5_step (Step.allNone (memo1_self _ _) hn') (by intro k h; cases h) rfl
        hch)
  | @sum _ l body ty ts os o v hl hv hgs ho =>
    apply StepCov.data
    refine strict_family (f' := fun _ => sumOut w₂.ctx Ψ ty) hΦ
      (by intro k h; cases h) rfl hl hv hgs ho hcov
      (fun _ vs vs' _ _ hvv hfv => sumOut_sim hW.δ hvv hfv)
      (fun M' v' ts' os' o' h1 h2 h3 h4 => Step.sum h1 h2 h3 h4)
      (fun M' o' h1 h2 => Step.sumNone h1 h2) ?_ hfix
    intro vs _ hfv hpx _ _ _
    exact Covered.free hpx (fun v' h' => by subst h'; exact sumOut_scalar hfv)
  | sumNone hl hn =>
    apply StepCov.data
    exact none_caseC hΦ (hcL _ _ (by simp) hl) hn rfl
      (fun hch o' hn' => p5_step (Step.sumNone (memo1_self _ _) hn') (by intro k h; cases h) rfl
        hch)
  | product hl hv hgs ho =>
    apply StepCov.data
    exact product_case hW.δ hΦ hl hv hgs ho hcov hfix
  | productNone hl hn =>
    apply StepCov.data
    exact none_caseC hΦ (hcL _ _ (by simp) hl) hn rfl
      (fun hch o' hn' => p5_step (Step.productNone (memo1_self _ _) hn') (by intro k h; cases h) rfl
        hch)
  | first hl hv hF =>
    refine pick_case hΦ (by intro k h; cases h) rfl rfl hl hv List.mem_cons_self hF hcov data ?_
      (fun M' o' h1 h2 => Step.firstNone h1 h2)
    intro ts' hts
    cases hts with
    | cons htr _ =>
      exact ⟨_, htr, List.mem_cons_self, fun v' hm hv' =>
        ⟨fun M' rt' o' hF' => AStep.head hm hv' hF', fun e Ψt he o' ho' t₀ ht₀ => by
          subst he
          exact ElemFrom.head hm hv' ho' ht₀⟩⟩
  | firstEmpty hl hv =>
    apply StepCov.data
    exact empty_case hΦ (by intro k h; cases h) rfl hl hv hcov
      (fun M' v' h1 h2 => Step.firstEmpty h1 h2) (fun M' o' h1 h2 => Step.firstNone h1 h2)
  | firstNone hl hn =>
    apply StepCov.data
    exact none_case hΦ (hcL _ _ (by simp) hl) hn
      (fun o' hn' => p5_stepN (Step.firstNone (memo1_self _ _) hn') (by intro k h; cases h) rfl)
  | last hl hv ht hF =>
    refine pick_case hΦ (by intro k h; cases h) rfl rfl hl hv (List.mem_of_getLast? ht) hF hcov data ?_
      (fun M' o' h1 h2 => Step.lastNone h1 h2)
    intro ts' hts
    obtain ⟨t', ht', htr⟩ := forall₂_getLast hts ht
    exact ⟨t', htr, List.mem_of_getLast? ht', fun v' hm hv' =>
      ⟨fun M' rt' o' hF' => AStep.tail hm hv' ht' hF', fun e Ψt he o' ho' t₀ ht₀ => by
        subst he
        exact ElemFrom.tail hm hv' ht' ho' ht₀⟩⟩
  | lastEmpty hl hv =>
    apply StepCov.data
    exact empty_case hΦ (by intro k h; cases h) rfl hl hv hcov
      (fun M' v' h1 h2 => Step.lastEmpty h1 h2) (fun M' o' h1 h2 => Step.lastNone h1 h2)
  | lastNone hl hn =>
    apply StepCov.data
    exact none_case hΦ (hcL _ _ (by simp) hl) hn
      (fun o' hn' => p5_stepN (Step.lastNone (memo1_self _ _) hn') (by intro k h; cases h) rfl)
  | unique hl hv hK ho =>
    exact keys_case hW.prog hΦ (Or.inl ⟨rfl, rfl⟩) hl hv hK ho hcov data
      (fun M' o' h1 h2 => Step.uniqueNone h1 h2)
  | uniqueNone hl hn =>
    apply StepCov.data
    exact none_case hΦ (hcL _ _ (by simp) hl) hn
      (fun o' hn' => p5_stepN (Step.uniqueNone (memo1_self _ _) hn') (by intro k h; cases h) rfl)
  | index hl hv hK ho =>
    exact keys_case hW.prog hΦ (Or.inr ⟨rfl, rfl⟩) hl hv hK ho hcov data
      (fun M' o' h1 h2 => Step.indexNone h1 h2)
  | indexNone hl hn =>
    apply StepCov.data
    exact none_case hΦ (hcL _ _ (by simp) hl) hn
      (fun o' hn' => p5_stepN (Step.indexNone (memo1_self _ _) hn') (by intro k h; cases h) rfl)
  | _ => simp [Expr.simGroup] at hg

end Lemma.Ir
