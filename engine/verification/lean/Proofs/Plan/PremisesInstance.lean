module
public import Proofs.Plan.PremisesMember

/-! `instance_given_ok`: clause 6 of `Program.MemberOk`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

/-- What `PremFacts_lean` gives of the facts. -/
def PremFactsOk (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (F : plan.premises.Facts) : Prop :=
  List.Forall₂ (ApplicationRep rp ra) F.applications.val (P.applications A) ∧
  F.labels.val.length = F.applications.val.length ∧
  (∀ k, PremLabelsAt rp F.applications.val F.labels.val k) ∧ PremShape rp F.open.val ∧
  ∀ d i D m, P.definitions[d]? = some D → D.members[i]? = some m →
    (PremOn F.open.val d i ↔ m.expr.IsGiven ∧ P.OpenTo A d m.label)

theorem PremInstDefs_rep {e : ir.syntax.Elem} {f : Elem} (h : ElemRep e f) :
    PremIsInst e = true ↔ f.instDefs.isSome = true := by
  cases e <;> cases f <;> simp_all [PremIsInst, ElemRep, Elem.instDefs]

theorem PremRequestRows_lean {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hP : ProgramRep rp P) {F : plan.premises.Facts}
    (hF : PremFactsOk rp ra P A F) (dd : Nat) :
    (∃ e m, PremRows rp F.open.val dd e m) ↔ P.RequestRows A dd := by
  obtain ⟨_, _, _, _, hon⟩ := hF
  constructor
  · rintro ⟨e, i, hOn, hRows⟩
    obtain ⟨rd, rm, a1, a2, a3⟩ : ∃ rd rm, rp.definitions.val[e]? = some rd ∧
        rd.members.val[i]? = some rm ∧ ∃ y, PremRowsOf rm.ty = some y ∧ y.val = dd := by
      simp only [PremRowsAt] at hRows
      cases h1 : rp.definitions.val[e]? with
      | none => simp [h1] at hRows
      | some rd =>
        cases h2 : rd.members.val[i]? with
        | none => simp [h1, h2] at hRows
        | some rm => simp [h1, h2] at hRows; exact ⟨rd, rm, rfl, h2, hRows⟩
    obtain ⟨D, m, hD, hm, hmr⟩ := PremLean_of_rust hP a1 a2
    obtain ⟨hg, ho⟩ := (hon e i D m hD hm).mp hOn
    exact ⟨e, D, m, hD, List.mem_of_getElem? hm, hg, ho, (PremRowsOf_rep hmr.2.1 dd).mp a3⟩
  · rintro ⟨e, D, m, hD, hm, hg, ho, hty⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    obtain ⟨rd, rm, a1, a2, hmr⟩ := PremMemberAt_of_rep hP hD hi
    obtain ⟨y, hy1, hy2⟩ := (PremRowsOf_rep hmr.2.1 dd).mpr hty
    exact ⟨e, i, (hon e i D m hD hi).mpr ⟨hg, ho⟩, by simp [PremRowsAt, a1, a2, hy1, hy2]⟩

theorem PremInstanceGiven_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A) {F : plan.premises.Facts}
    (hF : PremFactsOk rp ra P A F) (d mi : Usize) (dl : Nat) (D : Definition) (m : MemberDecl)
    (hd : NatRep d dl) (hD : P.definitions[dl]? = some D) (hm : D.members[mi.val]? = some m) :
    plan.premises.instance_given_ok rp F d mi ⦃ r =>
      r = true ↔ (m.expr = .given m.label none → m.ty.instDefs.isSome = true →
        (∀ a ∈ P.applications A, a.2.1 = dl → m.label ∈ a.2.2.1.map Prod.fst) ∧
          ¬ P.RequestMakes A dl) ⦄ := by
  obtain ⟨hP, hW, _, _, _, _⟩ := id hI
  obtain ⟨rd, hrd, hdr⟩ := PremDef_of_rep hP hd hD
  obtain ⟨rm, hrm, hmr⟩ := PremMember_of_rep hdr hm
  unfold plan.premises.instance_given_ok
  have hdb := (PremIndex_of_getElem? hrd).1
  have hmb : mi.val < rd.members.val.length := (PremIndex_of_getElem? hrm).1
  step as ⟨d1, hd1⟩
  have e1 : d1 = rd := by rw [hd1]; exact (PremIndex_of_getElem? hrd).2
  subst e1
  step as ⟨m0, hm0⟩
  have e2 : m0 = rm := by rw [hm0]; exact (PremIndex_of_getElem? hrm).2
  subst e2
  step as ⟨m1, hm1⟩
  have e3 : m1 = m0 := by rw [hm1, hm0]
  subst e3
  obtain ⟨n0, hn0⟩ := Lemma.Link.ExprRep.node hmr.2.2.2.1
  have hnb := (PremIndex_of_getElem? hn0).1
  step as ⟨n, hn⟩
  have hn' : n = n0 := by rw [hn]; exact (PremIndex_of_getElem? hn0).2
  subst hn'
  have hlbl : m1.label.val = m.label := hmr.1.1
  have hgv := PremGiven_of_rep hmr.2.2.2.1
  by_cases hgiv : ∃ u f, rp.exprs.nodes.val[m1.expr.val]? = some (ir.program.Node.Given u f)
  · obtain ⟨u, f, hu⟩ := hgiv
    have hng : n = ir.program.Node.Given u f := Option.some.inj (hn0.symm.trans hu)
    subst hng
    cases f with
    | some j =>
      obtain ⟨x, hx⟩ := PremGiven_some_inv hmr.2.2.2.1 hn0
      simp only [spec_ok]
      refine ⟨fun _ hh => ?_, fun _ => trivial⟩
      rw [hx] at hh
      simp at hh
    | none =>
      have hx := PremGiven_none_inv hmr.2.2.2.1 hn0
      simp only
      by_cases hl : u = m1.label
      · simp only [hl, ↓reduceIte]
        have hmx : m.expr = .given m.label none := by rw [hx, ← hlbl, hl]
        step as ⟨m2, hm2⟩
        have e4 : m2 = m1 := by rw [hm2]; exact (PremIndex_of_getElem? hrm).2
        subst e4
        have hty := hmr.2.1
        cases hrt : m2.ty with
        | Elem e =>
          simp only
          rw [hrt] at hty
          obtain ⟨f, hf⟩ : ∃ f, m.ty = .elem f ∧ ElemRep e f := by
            cases hm' : m.ty <;> simp_all [TyRep]
          rw [PremInstance_spec]
          simp only [bind_ok]
          have hinst : PremIsInst e = true ↔ m.ty.instDefs.isSome = true := by
            rw [hf.1]; exact PremInstDefs_rep hf.2
          have hbind := PremAllBind_lean (labels := F.labels.val) hF.1 hF.2.2.1 hd hlbl
          have hmk : (d = rp.root ∨ ∃ e m, PremRows rp F.open.val d.val e m) ↔
              P.RequestMakes A dl := by
            unfold Program.RequestMakes
            rw [hd.1, PremRequestRows_lean hP hF dl]
            have hroot : rp.root.val = P.root := hP.2.2.1.1
            constructor
            · rintro (h1 | h1)
              · exact Or.inl (by rw [← hroot, ← h1]; exact hd.1.symm)
              · exact Or.inr h1
            · rintro (h1 | h1)
              · exact Or.inl (UScalar.eq_of_val_eq (by rw [hroot, ← h1]; exact hd.1))
              · exact Or.inr h1
          by_cases hi : PremIsInst e = true
          · simp only [hi, ↓reduceIte]
            step with PremAllBind_spec F hF.2.1 d m2.label as ⟨b1, hb1⟩
            by_cases hb1t : b1 = true
            · simp only [hb1t, ↓reduceIte]
              step with PremRequestMakes_spec rp F hF.2.2.2.1 d as ⟨b2, hb2⟩
              constructor
              · intro hnb _ _
                refine ⟨hbind.mp (hb1.mp hb1t), fun hmk' => ?_⟩
                have : b2 = true := hb2.mpr (hmk.mpr hmk')
                simp [this] at hnb
              · intro hh
                obtain ⟨_, h2⟩ := hh hmx (hinst.mp hi)
                have : ¬ b2 = true := fun hb => h2 (hmk.mp (hb2.mp hb))
                simpa using this
            · have hb1f : b1 = false := Bool.eq_false_iff.mpr hb1t
              simp only [hb1f, Bool.false_eq_true, ↓reduceIte, spec_ok]
              constructor
              · intro hh; exact absurd hh (by simp)
              · intro hh
                obtain ⟨h1, _⟩ := hh hmx (hinst.mp hi)
                exact absurd (hb1.mpr (hbind.mpr h1)) hb1t
          · have hif : PremIsInst e = false := Bool.eq_false_iff.mpr hi
            simp only [hif, Bool.false_eq_true, ↓reduceIte, spec_ok]
            refine ⟨fun _ _ hh => ?_, fun _ => trivial⟩
            exact absurd (hinst.mpr hh) hi
        | List e =>
          simp only [spec_ok]
          rw [hrt] at hty
          refine ⟨fun _ _ hh => ?_, fun _ => trivial⟩
          cases hm' : m.ty <;> simp_all [TyRep, Ty.instDefs]
        | Keyed a b =>
          simp only [spec_ok]
          rw [hrt] at hty
          refine ⟨fun _ _ hh => ?_, fun _ => trivial⟩
          cases hm' : m.ty <;> simp_all [TyRep, Ty.instDefs]
      · simp only [hl, ↓reduceIte, spec_ok]
        refine ⟨fun _ hh => ?_, fun _ => trivial⟩
        exfalso
        apply hl
        have : m.label = u.val := by
          have := congrArg (fun e => match e with | .given l _ => l | _ => 0) (hx.symm.trans hh)
          simpa using this.symm
        exact UScalar.eq_of_val_eq (by rw [hlbl, this])
  · have hng : ¬ m.expr.IsGiven := fun hh => hgiv (hgv.mpr hh)
    cases n <;> first
      | (exfalso; exact hgiv ⟨_, _, hn0⟩)
      | (simp only [spec_ok]
         exact ⟨fun _ hh => absurd (by rw [hh]; trivial) hng, fun _ => trivial⟩)

end Lemma.Link
