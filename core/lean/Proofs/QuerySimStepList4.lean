module
public import Proofs.QuerySimStepList3

/-! The rules of list operators followed in a target world (P4 of the simulation, RFC-violations
§7), one family at a time: `map`; the strict folds over the elements (`filter`, `sort`, `sum`,
`product`); `any` and `all`; a pick of one element (`first`, `last`); an empty list; `find`; and
`unique` and `index`. In each the list read is related in the target, or it may have a `present`
source there. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QuerySimStepList

open QuerySimStepBasic

/-! ## `map` -/

theorem map_case {w : World} {M : Memo} {Φ Ψ : Frame} {l body : Expr} {v : Value}
    {ts : List Thunk} (hΦ : FRel w Φ Ψ) (hl : M ⟨Φ, l⟩ = some (.val v))
    (hv : v.asList? = some ts) (hcov : HCov w M [⟨Φ, l⟩])
    (hfix : ∀ ρ, w.Changes ρ → MayBePresent w ρ)
    (hd : Outcome.DepthLE w.depthLimit
      (.val (.list (ts.mapIdx fun j t => Thunk.pending body (Φ.extend (.map l body) t (j + 1)))))) :
    StepCov w ⟨Ψ, .map l body⟩ [⟨Φ, l⟩]
      (.val (.list (ts.mapIdx fun j t => Thunk.pending body (Φ.extend (.map l body) t (j + 1))))) := by
  have hcL := hcov _ (by simp) _ hl ⟨Ψ, l⟩ ⟨rfl, hΦ⟩
  obtain ⟨hcase, hel⟩ := Covered.list hcL hv
  have hne : ∀ k, Expr.map l body ≠ .binder k := by intro k h; cases h
  rcases p5_split hfix hcase with ⟨hch, v', hm', hvv⟩ | hp
  · obtain ⟨ts', hv', hts⟩ := vrel_asList hvv hv
    have hrel : ORel w
        (.val (.list (ts.mapIdx fun j t => Thunk.pending body (Φ.extend (.map l body) t (j + 1)))))
        (.val (.list (ts'.mapIdx fun j t => Thunk.pending body (Ψ.extend (.map l body) t (j + 1))))) := by
      refine .val (vrel_list ?_)
      apply forall₂_of_idx (by simp [hts.length_eq])
      intro k x y hx hy
      simp only [List.getElem?_mapIdx, Option.map_eq_some_iff] at hx hy
      obtain ⟨t, ht, rfl⟩ := hx
      obtain ⟨t', ht', rfl⟩ := hy
      exact .pending (.keep hΦ (forall₂_idx hts k t t' ht ht'))
    have hA := p5_step (w := w) (Step.map (M := memo1 ⟨Ψ, l⟩ (.val v')) (body := body)
      (memo1_self _ _) hv') hne rfl hch (ORel.depth hrel hd)
    have hr := memo1_hr hm' [⟨Ψ, l⟩]
    refine ⟨Or.inl ⟨_, MayOut.step hA hr, hrel⟩, fun r hr' => ?_⟩
    · simp only [List.mem_singleton] at hr'
      subst hr'
      exact ⟨⟨Ψ, l⟩, ⟨rfl, hΦ⟩, MayRead'.step hA hr (by simp)⟩
  · obtain ⟨hpx, hrd⟩ := pres_setupC hp (x := .map l body) (b := body) rfl
      (fun hch o' hn' => p5_step (Step.mapNone (memo1_self _ _) hn') hne rfl hch
        (p5_noValue_depth hn'))
    obtain ⟨o₁, h₁, hp₁⟩ := hp
    refine ⟨Covered.of_present_list hpx rfl fun t ht => ?_, fun r hr' => ?_⟩
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ht
      simp only [List.getElem?_mapIdx, Option.map_eq_some_iff] at hk
      obtain ⟨t₀, ht₀, rfl⟩ := hk
      exact ElemCov.pending (ElemFrom.map h₁ hp₁) (FRel.elem hΦ (Nat.succ_ne_zero k) rfl
        ⟨o₁, h₁, hp₁⟩ (hel t₀ (List.mem_of_getElem? ht₀)))
    · simp only [List.mem_singleton] at hr'
      subst hr'
      exact ⟨⟨Ψ, l⟩, ⟨rfl, hΦ⟩, hrd⟩

/-! ## Strict folds over the elements -/

/-- What a list that the target relates or that may have a `present` source there gives. -/
def ListCase (w : World) (L : Place) (ts : List Thunk) : Prop :=
  MayBePresent w L ∨ ¬ w.Changes L ∧ ∃ v' ts', MayOut w L (.val v') ∧ v'.asList? = some ts' ∧
    List.Forall₂ (TRel w) ts ts'

theorem strict_family {w : World} {M : Memo} {Φ Ψ : Frame} {x l b : Expr} {v : Value}
    {ts : List Thunk} {os : List Outcome} {o : Outcome}
    {f : List Value → Option Outcome} {f' : List Thunk → List Value → Option Outcome}
    (hΦ : FRel w Φ Ψ) (hne : ∀ k, x ≠ .binder k) (hop : x.bodyOp? = some (l, b))
    (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some ts)
    (hg : Gets M (elementPlaces x Φ ts b) os) (ho : strict os f = some o)
    (hcov : HCov w M (⟨Φ, l⟩ :: elementPlaces x Φ ts b))
    (hf : ∀ ts' vs vs', List.Forall₂ (TRel w) ts ts' → os.mapM Outcome.value? = some vs →
      List.Forall₂ (VRel w) vs vs' → f vs = some o → ∃ o', f' ts' vs' = some o' ∧ ORel w o o')
    (hA : ∀ M' v' ts' os' o', M' ⟨Ψ, l⟩ = some (.val v') → v'.asList? = some ts' →
      Gets M' (elementPlaces x Ψ ts' b) os' → strict os' (f' ts') = some o' →
      Step w.ctx M' ⟨Ψ, x⟩ (⟨Ψ, l⟩ :: elementPlaces x Ψ ts' b) o')
    (hN : ∀ M' o', M' ⟨Ψ, l⟩ = some o' → o'.NoValue → Step w.ctx M' ⟨Ψ, x⟩ [⟨Ψ, l⟩] o')
    (hpres : ∀ vs, os.mapM Outcome.value? = some vs → f vs = some o →
      MayBePresent w ⟨Ψ, x⟩ → MayRead' w ⟨Ψ, x⟩ ⟨Ψ, l⟩ → (∀ t ∈ ts, ElemCov w ⟨Ψ, l⟩ t) →
      ListCase w ⟨Ψ, l⟩ ts → Covered w ⟨Ψ, x⟩ o)
    (hfix : ∀ ρ, w.Changes ρ → MayBePresent w ρ) (hd : o.DepthLE w.depthLimit) :
    StepCov w ⟨Ψ, x⟩ (⟨Φ, l⟩ :: elementPlaces x Φ ts b) o := by
  have hcL := hcov _ (by simp) _ hl ⟨Ψ, l⟩ ⟨rfl, hΦ⟩
  obtain ⟨hcase, hel⟩ := Covered.list hcL hv
  rcases p5_split hfix hcase with ⟨hch, v', hm', hvv⟩ | hp
  · obtain ⟨ts', hv', hts⟩ := vrel_asList hvv hv
    obtain ⟨os', hg', hR⟩ := elems_rel (l := l) (oL := .val v') hΦ hts hg
      (fun r hr => List.mem_cons_of_mem _ hr) hcov
    obtain ⟨o', ho', hor⟩ := strict_sim hR ho (fun vs vs' hvs hvv hfv => hf ts' vs vs' hts hvs hvv hfv)
    have hA' := p5_step (hA _ _ _ _ _ (emem_L _ _ _ _ _ _ _ _) hv' hg' ho') hne hop hch
      (by rcases hor with hor | ⟨hp', -⟩
          · exact ORel.depth hor hd
          · exact p5_present_depth hp')
    have hr := emem_ok (op := x) (b := b) (l := l) hΦ hts hcov hm'
      (⟨Ψ, l⟩ :: elementPlaces x Ψ ts' b) (fun r hr => List.mem_cons.mp hr)
    have hmo := MayOut.step hA' hr
    have hrdL : MayRead' w ⟨Ψ, x⟩ ⟨Ψ, l⟩ := MayRead'.step hA' hr (by simp)
    refine ⟨?_, fun r hr' => ?_⟩
    · rcases hor with hor | ⟨hp', vs, hvs, hfv⟩
      · exact Or.inl ⟨o', hmo, hor⟩
      · exact hpres vs hvs hfv ⟨o', hmo, hp'⟩ hrdL hel (Or.inr ⟨hch, v', ts', hm', hv', hts⟩)
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · exact ⟨⟨Ψ, l⟩, ⟨rfl, hΦ⟩, hrdL⟩
      · obtain ⟨r', hr'', hpr⟩ := eps_rel hΦ hts r hr'
        exact ⟨r', hpr, MayRead'.step hA' hr (List.mem_cons_of_mem _ hr'')⟩
  · obtain ⟨hpx, hrd⟩ := pres_setupC hp (x := x) hop
      (fun hch o' hn' => p5_step (hN _ _ (memo1_self _ _) hn') hne hop hch (p5_noValue_depth hn'))
    refine ⟨?_, fun r hr' => ?_⟩
    · rcases strict_cases ho with ⟨vs, hvs, hfv⟩ | ⟨S, hS, rfl⟩
      · exact hpres vs hvs hfv hpx hrd hel (Or.inl hp)
      · exact Covered.free hpx viol_free
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · exact ⟨⟨Ψ, l⟩, ⟨rfl, hΦ⟩, hrd⟩
      · exact body_reads hΦ hop hp hel r hr'

/-- What `product` gives nests no deeper than what it reads. -/
theorem p5_product_depth {n : Nat} {c : Ctx} {Ψ : Frame} {os : List Outcome} {o : Outcome}
    (hos : ∀ x ∈ os, x.DepthLE n) (h : strict os (productOut c Ψ) = some o) : o.DepthLE n :=
  QueryDepthW.strict_depth hos h fun vs hvs o' hf => by
    cases o' with
    | val v =>
      rcases productOut_single hf with hr | rfl
      · exact QueryDepthW.rigid_depth hr
      · exact hvs v (by simp)
    | violation => trivial

/-- The product of one element at a related list: the target reads the related element. -/
theorem product_single {w : World} {Φ Ψ : Frame} {l b : Expr} {v v' : Value} {t : Thunk}
    {ts' : List Thunk} (hΦ : FRel w Φ Ψ) (hm' : MayOut w ⟨Ψ, l⟩ (.val v'))
    (hv' : v'.asList? = some ts') (hts : List.Forall₂ (TRel w) [t] ts')
    (hc : ∀ r', PRel w ⟨Φ.extend (.product l b) t 1, b⟩ r' → Covered w r' (.val v))
    (hch : ¬ w.Changes ⟨Ψ, l⟩) :
    Covered w ⟨Ψ, .product l b⟩ (.val v) := by
  obtain ⟨t', htr⟩ : ∃ t', ts' = [t'] ∧ TRel w t t' := by
    cases hts with
    | cons htr hnil => cases hnil; exact ⟨_, rfl, htr⟩
  obtain ⟨rfl, htr⟩ := htr
  have hcp := hc ⟨Ψ.extend (.product l b) t' 1, b⟩ ⟨rfl, .keep hΦ htr⟩
  have hneq : (⟨Ψ.extend (.product l b) t' 1, b⟩ : Place) ≠ ⟨Ψ, l⟩ :=
    fun h => extend_ne Ψ _ _ _ (congrArg Place.frame h)
  have hstep : ∀ o'' o₃, MayOut w ⟨Ψ.extend (.product l b) t' 1, b⟩ o'' →
      strict [o''] (productOut w.ctx Ψ) = some o₃ →
      MayOut w ⟨Ψ, .product l b⟩ o₃ ∧
        MayRead' w ⟨Ψ, .product l b⟩ ⟨Ψ.extend (.product l b) t' 1, b⟩ := by
    intro o'' o₃ hm'' hs
    let M2 : Memo := fun r => if r = ⟨Ψ, l⟩ then some (.val v')
      else if r = ⟨Ψ.extend (.product l b) t' 1, b⟩ then some o'' else none
    have hML : M2 ⟨Ψ, l⟩ = some (.val v') := by simp [M2]
    have hMp : M2 ⟨Ψ.extend (.product l b) t' 1, b⟩ = some o'' := by simp [M2, hneq]
    have hg : Gets M2 (elementPlaces (.product l b) Ψ [t'] b) [o''] := by
      simp only [elementPlaces, List.mapIdx_cons, List.mapIdx_nil, Nat.zero_add]
      exact .cons hMp .nil
    have hr : ∀ r ∈ (⟨Ψ, l⟩ :: elementPlaces (.product l b) Ψ [t'] b), ∀ x, M2 r = some x →
        MayOut w r x := by
      intro r hr x hx
      simp only [elementPlaces, List.mapIdx_cons, List.mapIdx_nil, Nat.zero_add,
        List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hML] at hx; cases hx; exact hm'
      · rw [hMp] at hx; cases hx; exact hm''
    have hne : ¬ (⟨Ψ, .product l b⟩ : Place).IsElement := notElem (by intro k h; cases h)
    have hpm : (⟨Ψ.extend (.product l b) t' 1, b⟩ : Place) ∈
        (⟨Ψ, l⟩ :: elementPlaces (.product l b) Ψ [t'] b) := by
      simp [elementPlaces]
    have hA := AStep.step (Step.product hML hv' hg hs) hne
      (fun l' b' hb' => by cases hb'; exact hch)
      (p5_product_depth (fun x hx => by
        simp only [List.mem_singleton] at hx
        subst hx
        exact MayOut.depth hm'') hs)
    exact ⟨MayOut.step hA hr, MayRead'.step hA hr hpm⟩
  have hs1 : ∀ x, strict [Outcome.val x] (productOut w.ctx Ψ) = some (.val x) := by
    intro x
    simp [strict, Outcome.IsVal, Outcome.value?, productOut, foldOut]
  have hpres : MayBePresent w ⟨Ψ.extend (.product l b) t' 1, b⟩ →
      ∃ o₃, MayOut w ⟨Ψ, .product l b⟩ o₃ ∧ o₃.HasPresent ∧
        MayRead' w ⟨Ψ, .product l b⟩ ⟨Ψ.extend (.product l b) t' 1, b⟩ := by
    intro hpp
    obtain ⟨S, hS, hmS, hpS⟩ := MayBePresent.violation hpp
    have hnv : ¬ [Outcome.violation S hS].all Outcome.IsVal = true := by
      simp [Outcome.IsVal]
    obtain ⟨o₃, ho₃⟩ := combined_isSome' hnv
    have hs : strict [Outcome.violation S hS] (productOut w.ctx Ψ) = some o₃ := by
      unfold strict
      simp only [hnv, ↓reduceIte, Bool.false_eq_true]
      exact ho₃
    obtain ⟨hm₃, hrd⟩ := hstep _ _ hmS hs
    exact ⟨o₃, hm₃, (combined_hasPresent ho₃).mpr ⟨_, List.mem_singleton_self _, hpS⟩, hrd⟩
  rcases hcp with ⟨o'', hm'', hor⟩ | ⟨hpp, v₀, ts₀, heq, hvl, hel'⟩ | ⟨hpp, v₀, ve, heq, hme, hh⟩
  · cases hor with
    | @val _ x hvx =>
      exact Or.inl ⟨_, (hstep _ _ hm'' (hs1 x)).1, .val hvx⟩
  · cases heq
    obtain ⟨S, hS, hmS, hpS⟩ := MayBePresent.violation hpp
    have hnv : ¬ [Outcome.violation S hS].all Outcome.IsVal = true := by
      simp [Outcome.IsVal]
    obtain ⟨o₃, ho₃⟩ := combined_isSome' hnv
    have hs : strict [Outcome.violation S hS] (productOut w.ctx Ψ) = some o₃ := by
      unfold strict
      simp only [hnv, ↓reduceIte, Bool.false_eq_true]
      exact ho₃
    obtain ⟨hm₃, hrd⟩ := hstep _ _ hmS hs
    have hp₃ : o₃.HasPresent := (combined_hasPresent ho₃).mpr ⟨_, List.mem_singleton_self _, hpS⟩
    exact Covered.of_present_list ⟨o₃, hm₃, hp₃⟩ hvl fun t ht => ElemCov.pass hrd ⟨rfl, t', 1, rfl⟩ (hel' t ht)
  · cases heq
    obtain ⟨o₃, hm₃, hp₃, hrd⟩ := hpres hpp
    exact Covered.of_hole ⟨o₃, hm₃, hp₃⟩ (hstep _ _ hme (hs1 ve)).1 (hh.pass hrd ⟨rfl, t', 1, rfl⟩)

end QuerySimStepList

end Lemma.Ir
