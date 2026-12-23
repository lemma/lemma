module
public import Proofs.QuerySimInherited
public import Proofs.QuerySimStepList4

/-! The rules of list operators followed in a target world, continued: `any` and `all`; a pick of one element (`first`, `last`); an empty list; and
`unique` and `index`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QuerySimStepList

open QuerySimStepBasic

/-! ## `any` and `all` -/

theorem junction_family {w : World} {M : Memo} {Φ Ψ : Frame} {x l b : Expr} {v : Value}
    {ts : List Thunk} {rs : List Place} {os : List Outcome} {o : Outcome} {ab : Bool}
    (hΦ : FRel w Φ Ψ) (hne : ∀ k, x ≠ .binder k) (hop : x.bodyOp? = some (l, b))
    (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some ts)
    (hg : GetJunction M ab (elementPlaces x Φ ts b) rs os) (ho : junction ab os = some o)
    (hcov : HCov w M (⟨Φ, l⟩ :: rs))
    (hA : ∀ M' v' ts' rs' os' o', M' ⟨Ψ, l⟩ = some (.val v') → v'.asList? = some ts' →
      GetJunction M' ab (elementPlaces x Ψ ts' b) rs' os' → junction ab os' = some o' →
      Step w.ctx M' ⟨Ψ, x⟩ (⟨Ψ, l⟩ :: rs') o')
    (hN : ∀ M' o', M' ⟨Ψ, l⟩ = some o' → o'.NoValue → Step w.ctx M' ⟨Ψ, x⟩ [⟨Ψ, l⟩] o')
    (hfix : ∀ ρ, w.Changes ρ → MayBePresent w ρ) :
    StepCov w ⟨Ψ, x⟩ (⟨Φ, l⟩ :: rs) o := by
  have hcL := hcov _ (by simp) _ hl ⟨Ψ, l⟩ ⟨rfl, hΦ⟩
  obtain ⟨hcase, hel⟩ := Covered.list hcL hv
  rcases p5_split hfix hcase with ⟨hch, v', hm', hvv⟩ | hp
  · obtain ⟨ts', hv', hts⟩ := vrel_asList hvv hv
    obtain ⟨rs', os', hg', hR, hrr⟩ := gj_rel (M' := emem w Φ x ts (⟨Φ, l⟩ :: rs) M ⟨Ψ, l⟩ (.val v'))
      hg (ep_forall₂ (Φ := Φ) (Ψ := Ψ) (op := x) (e := b) hts)
      (fun p p' o hR hp ho => emem_rel hcov hΦ p p' o hR (List.mem_cons_of_mem _ hp) ho)
    obtain ⟨o', ho', hor⟩ := junction_sim hR ho
    have hA' := p5_step (hA _ _ _ _ _ _ (emem_L _ _ _ _ _ _ _ _) hv' hg' ho') hne hop hch
    have hsub := Lemma.Ir.QueryDepthW.TS.seekGetJunction_sub hg'
    have hr := emem_ok (op := x) (b := b) (l := l) hΦ hts hcov hm' (⟨Ψ, l⟩ :: rs')
      (fun r hr => by
        rcases List.mem_cons.mp hr with h | h
        · exact Or.inl h
        · exact Or.inr (hsub r h))
    have hmo := MayOut.step hA' hr
    refine ⟨?_, fun r hr' => ?_⟩
    · rcases hor with hor | ⟨hp', hvs⟩
      · exact Or.inl ⟨o', hmo, hor⟩
      · exact Covered.free ⟨o', hmo, hp'⟩ hvs
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · exact ⟨⟨Ψ, l⟩, ⟨rfl, hΦ⟩, MayRead'.step hA' hr (by simp)⟩
      · obtain ⟨r', hr'', hR'⟩ := Lemma.Link.QuerySearch.forall₂_mem_left hrr hr'
        exact ⟨r', hR'.prel hΦ, MayRead'.step hA' hr (List.mem_cons_of_mem _ hr'')⟩
  · obtain ⟨hpx, hrd⟩ := pres_setupC hp (x := x) hop
      (fun hch o' hn' => p5_step (hN _ _ (memo1_self _ _) hn') hne hop hch)
    refine ⟨Covered.free hpx (junction_scalar ho), fun r hr' => ?_⟩
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact ⟨⟨Ψ, l⟩, ⟨rfl, hΦ⟩, hrd⟩
    · exact body_reads hΦ hop hp hel r (Lemma.Ir.QueryDepthW.TS.seekGetJunction_sub hg r hr')

/-! ## A pick of one element -/

theorem pick_case {w : World} {M : Memo} {Φ Ψ : Frame} {x l : Expr} {v : Value}
    {ts : List Thunk} {t : Thunk} {rt : List Place} {o : Outcome}
    (hΦ : FRel w Φ Ψ) (hne : ∀ k, x ≠ .binder k) (hx : x.picksFrom? = some l)
    (hxb : x.bodyOp? = none)
    (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some ts) (htm : t ∈ ts)
    (hF : Forces M t rt o) (hcov : HCov w M (⟨Φ, l⟩ :: rt))
    (data : DataMemo w M (⟨Φ, l⟩ :: rt))
    (hsel : ∀ ts', List.Forall₂ (TRel w) ts ts' → ∃ t', TRel w t t' ∧ t' ∈ ts' ∧
      ∀ v', MayOut w ⟨Ψ, l⟩ (.val v') →
        v'.asList? = some ts' → (∀ M' rt' o', Forces M' t' rt' o' →
        AStep w M' ⟨Ψ, x⟩ ([⟨Ψ, l⟩] ++ rt') o') ∧
        ∀ e Ψt, t' = .pending e Ψt → ∀ o', MayOut w ⟨Ψt, e⟩ o' →
          ∀ t₀, ElemFrom w ⟨Ψt, e⟩ t₀ → ElemFrom w ⟨Ψ, x⟩ t₀)
    (hN : ∀ M' o', M' ⟨Ψ, l⟩ = some o' → o'.NoValue → Step w.ctx M' ⟨Ψ, x⟩ [⟨Ψ, l⟩] o') :
    StepCovData w ⟨Ψ, x⟩ (⟨Φ, l⟩ :: rt) o := by
  have hcL := hcov _ (by simp) _ hl ⟨Ψ, l⟩ ⟨rfl, hΦ⟩
  obtain ⟨hcase, hel⟩ := Covered.list hcL hv
  have hcrt : HCov w M rt := hcov.sub fun r hr => List.mem_cons_of_mem _ hr
  rcases hcase with ⟨v', hm', hvv⟩ | hp
  · obtain ⟨ts', hv', hts⟩ := vrel_asList hvv hv
    obtain ⟨t', htr, htm', hA⟩ := hsel ts' hts
    have hEF : ElemFrom w ⟨Ψ, l⟩ t' := ElemFrom.list hm' hv' htm'
    obtain ⟨hcv, hrds, hpre⟩ := forced_rel htr hF hcrt
      (hA v' hm' hv').2 (hA v' hm' hv').1
    refine ⟨hcv, fun r hr' _ => ?_⟩
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact ⟨⟨Ψ, l⟩, ⟨rfl, hΦ⟩, hpre _ (by simp)⟩
    · exact hrds r hr'
  · obtain ⟨-, hrd⟩ := pres_setup hp (x := x)
      (fun o' hn' => p5_stepN (hN _ _ (memo1_self _ _) hn') hne hxb)
    obtain ⟨hcv, hrds⟩ := pick_forced hx hp (hel t htm) hF hcrt
      (data.sub fun r hr => List.mem_cons_of_mem _ hr)
    refine ⟨hcv, fun r hr' hn => ?_⟩
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact ⟨⟨Ψ, l⟩, ⟨rfl, hΦ⟩, hrd⟩
    · exact hrds r hr' hn

end QuerySimStepList

end Lemma.Ir
