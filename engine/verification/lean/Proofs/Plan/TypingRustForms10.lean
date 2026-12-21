module
public import Proofs.Plan.TypingRustForms9
public import Proofs.Heap.Bind

/-! `unit_type` of `Typer::combine`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link

open Classical

theorem typ_unit_loop1 (fs : Slice ir.program.Factor) :
    plan.typing.forms.Typer.unit_type_loop1 fs
      (alloc.vec.Vec.new (Usize × I64)) 0#usize ⦃ r =>
      r.val = fs.val.map (fun f => (f.measure, f.exponent)) ⦄ := by
  unfold plan.typing.forms.Typer.unit_type_loop1 plan.typing.forms.Typer.unit_type_loop1.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × I64) × Usize) => fs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ fs.val.length ∧
      q.1.val = (fs.val.take q.2.val).map (fun f => (f.measure, f.exponent)))
  · rintro ⟨pairs, p⟩ ⟨hp, hv⟩
    simp only at hp hv ⊢
    split_ifs with hl
    · have hs : p.val < fs.val.length := hl
      have hlen : pairs.val.length < Usize.max := by
        have h1 : fs.val.length ≤ Usize.max := fs.property
        rw [hv]; simp; omega
      step as ⟨f, hf⟩
      step as ⟨pairs1, hp1⟩
      step as ⟨p1, hp1'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hp1, hv, hp1', typ_take_map_succ _ _ _ hs]
      simp [hf]
    · have : p.val = fs.val.length := by
        have : ¬ p.val < fs.val.length := hl
        omega
      simp only [spec_ok]
      rw [hv, this, List.take_length]
  · refine ⟨by simp, ?_⟩
    simp [alloc.vec.Vec.new, alloc.vec.Vec.val]
    rfl

theorem typ_pairs_rep {nodes : List ir.program.Node} (rf : List ir.program.Factor)
    {lf : List (Expr × Nat × Nat × Int)} (h : FactorsRep nodes rf lf) :
    List.Forall₂ (fun (p : Usize × I64) (q : Nat × Int) => NatRep p.1 q.1 ∧ IntRep p.2 q.2)
      (rf.map fun f => (f.measure, f.exponent)) (lf.map fun f => (f.2.1, f.2.2.2)) := by
  induction rf generalizing lf with
  | nil => cases h; exact List.Forall₂.nil
  | cons a xs ih =>
    cases h with
    | cons he hm hu hz hr =>
      exact List.Forall₂.cons ⟨hm, hz⟩ (ih hr)

theorem typ_unit_type (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {D : Nat}
    {bs : List Ty} (hI : PlanInputs rp ra P A) (hD : NatRep self.definition D)
    {rf : alloc.vec.Vec ir.program.Factor} {lf : List (Expr × Nat × Nat × Int)}
    (hf : FactorsRep rp.exprs.nodes.val rf.val lf) {kids : Slice ir.syntax.Ty} {ks : List Ty}
    (hk : List.Forall₂ TyRep kids.val ks) (hlen : ks.length = lf.length) :
    ∃ o, plan.typing.forms.Typer.unit_type
        plan.occurrences.Direct.Insts.Lemma_irPlanTypingInferenceBuffer
        (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer (Usize × I64))
        self rp (alloc.vec.Vec.deref rf) kids () = .ok (.Ok o,()) ∧
      OptRep TyRep o (Typing.comb P ⟨D, bs⟩ (.unit lf) ks) := by
  unfold plan.typing.forms.Typer.unit_type
  obtain ⟨hl, -⟩ := typ_factors_nth _ hf
  have hemp : core.slice.Slice.is_empty (alloc.vec.Vec.deref rf) =
      ok (decide (rf.val.length = 0)) := by
    simp [core.slice.Slice.is_empty, alloc.vec.Vec.deref, alloc.vec.Vec.val]
  rw [hemp]
  simp only [bind_ok]
  obtain ⟨b1, hb1, hb1i⟩ := Lemma.Proofs.spec_imp_exists (typ_unit_loop0 (D := D) self hI hf hk hlen
    (decide ¬decide (rf.val.length = 0) = true))
  rw [hb1]
  simp only [bind_ok]
  have hnon : (decide ¬decide (rf.val.length = 0) = true) = true ↔ lf ≠ [] := by
    have h0 : rf.val.length = lf.length := hl
    rcases lf with _ | ⟨a, t⟩
    · simp at h0; simp [h0]
    · have h1 : rf.val.length ≠ 0 := by rw [h0]; simp
      simp [h1]

  have hA : b1 = true ↔ (lf ≠ [] ∧ ∀ p ∈ lf.zip ks, Typing.factorOk P D p.1 p.2) := by
    rw [hb1i, hnon]
    have hz := typ_zip_forall lf ks hlen.symm (fun F K => Typing.factorOk P D F K)
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, hz.mpr (fun j hj => h2 j hj)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => hz.mp h2 j hj⟩
  have hfail : ∀ (h : ¬ (lf ≠ [] ∧ lf.length = ks.length ∧
      (∀ p ∈ lf.zip ks, Typing.factorOk P D p.1 p.2) ∧
      (∀ f ∈ lf, ∀ g ∈ lf, f.2.1 = g.2.1 → f.1 = g.1) ∧
      P.combDim (lf.map fun f => (f.2.1, f.2.2.2)) ≠ 0 ∧
      Ty.WF P D (.elem (.measure (.dimension (P.combDim (lf.map fun f => (f.2.1, f.2.2.2)))))))),
      OptRep TyRep none (Typing.comb P ⟨D, bs⟩ (.unit lf) ks) := by
    intro h
    simp only [Typing.comb, Typing.unitTy]
    rw [ite_eq_right h]; trivial
  by_cases hb1t : b1 = true
  · simp only [hb1t, ↓reduceIte]
    obtain ⟨b2, hb2, hb2i⟩ := Lemma.Proofs.spec_imp_exists (typ_one_instance hI.2.1.1 hf)
    rw [hb2]
    simp only [bind_ok]
    by_cases hb2t : b2 = true
    · simp only [hb2t, ↓reduceIte,plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,
        bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      obtain ⟨pairs, hpv, hpr⟩ := Lemma.Proofs.spec_imp_exists (typ_unit_loop1 (alloc.vec.Vec.deref rf))
      rw [hpv]
      simp only [bind_ok]
      have hrel := typ_pairs_rep rf.val hf
      obtain ⟨o, ho, hom⟩ := N.combDim rp ra P A (alloc.vec.Vec.deref pairs)
        (lf.map fun f => (f.2.1, f.2.2.2)) hI (by
          have h1 : (alloc.vec.Vec.deref pairs).val = pairs.val := by
            simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
          rw [h1, hpr]
          simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using hrel)
      unfold plan.measures.comb_dim at ho
      obtain ⟨⟨decision,⟨⟩⟩,call,ret⟩ := (HeapSpec.bind_eq_ok ..).mp ho
      cases decision with
      | Err => simp [uncurry] at ret
      | Ok result =>
        simp only [uncurry,ok.injEq] at ret
        subst o
        simp only [call,bind_ok,uncurry]
        cases result with
        | none =>
          refine ⟨none, by simp, hfail ?_⟩
          rintro ⟨-, -, -, -, -, hw⟩
          exact hom (typ_wf_fits64 hw)
        | some d =>
          have hom' : DimRep d (P.combDim (lf.map fun f : Expr × Nat × Nat × Int => (f.2.1, f.2.2.2))) :=
            hom
          obtain ⟨c, hc, hci⟩ := typ_wf N self (.Elem (.Measure (.Dimension d)))
            (T := .elem (.measure (.dimension
              (P.combDim (lf.map fun f : Expr × Nat × Nat × Int => (f.2.1, f.2.2.2))))))
            hI hD hom'
          dsimp only
          rw [hc]
          simp only [bind_ok]
          have hAll := hA.mp hb1t
          have hOne := hb2i.mp hb2t
          by_cases hct : c = true
          · simp only [hct, ↓reduceIte]
            refine ⟨some _, rfl, ?_⟩
            have hw := hci.mp hct
            simp only [Typing.comb, Typing.unitTy]
            split_ifs with hh
            · exact hom
            · exact absurd ⟨hAll.1, hlen.symm, hAll.2, hOne, hw.1, hw⟩ hh
          · simp only [hct, Bool.false_eq_true, ↓reduceIte]
            refine ⟨none, rfl, hfail ?_⟩
            rintro ⟨-, -, -, -, -, hw⟩
            exact hct (hci.mpr hw)
    · simp only [hb2t, Bool.false_eq_true, ↓reduceIte]
      refine ⟨none, by simp, hfail ?_⟩
      rintro ⟨-, -, -, h4, -⟩
      exact hb2t (hb2i.mpr h4)
  · simp only [hb1t, Bool.false_eq_true, ↓reduceIte]
    refine ⟨none, by simp, hfail ?_⟩
    rintro ⟨h1, h2, h3, -⟩
    exact hb1t (hA.mpr ⟨h1, h3⟩)
end Lemma.Link
