module
public import Proofs.Plan.PremisesPlacement
public import Proofs.Plan.PremisesFactsLean

/-! The clauses of `Program.MemberOk`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

theorem PremGivenPlacement_spec (hOcc : Produce.occurrences) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hI : PlanInputs rp ra P A) (d mi : Usize) (dl : Nat) (D : Definition) (m : MemberDecl)
    (hd : NatRep d dl) (hD : P.definitions[dl]? = some D) (hm : D.members[mi.val]? = some m) :
    plan.premises.given_placement_ok rp ra d mi ⦃ r =>
      r = true ↔ (∀ x ∈ Expr.occ 0 (A.member dl m.label) m.expr, x.1.IsGiven → x.1 = m.expr) ∧
        ∀ l fb, m.expr = .given l fb → l = m.label ⦄ := by
  obtain ⟨hP, hW, hA, _, _, _⟩ := id hI
  obtain ⟨rd, hrd, hdr⟩ := PremDef_of_rep hP hd hD
  obtain ⟨rm, hrm, hmr⟩ := PremMember_of_rep hdr hm
  unfold plan.premises.given_placement_ok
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
  step with PremMemberAnn_rep hA d m1.label dl D m hd hD (List.mem_of_getElem? hm) hmr.1 as ⟨ar, har⟩
  have hocc : plan.occurrences.occurrences rp ra 0#usize m1.expr ar ⦃ v =>
      List.Forall₂ (OccurrenceRep rp ra) v.val (Expr.occ 0 (A.member dl m.label) m.expr) ⦄ := by
    obtain ⟨v, hv, hf⟩ := hOcc rp ra P A 0#usize m1.expr ar 0 m.expr (A.member dl m.label) hI
      ⟨D, List.mem_of_getElem? hD, Or.inl ⟨m, List.mem_of_getElem? hm, Relation.ReflTransGen.refl⟩⟩
      (by simp) hmr.2.2.2 har
    rw [hv]; exact (spec_ok v).mpr hf
  step with hocc as ⟨occ, hoc⟩
  have hocc' : ∀ (k : Nat) (o : plan.occurrences.Occurrence), occ.val[k]? = some o →
      ∃ n, rp.exprs.nodes.val[o.expr.val]? = some n := by
    intro k o ho
    obtain ⟨x, _, hx⟩ := PremForall₂_getElem?' hoc k o ho
    exact PremNode_of_rep hx.1
  step with PremGivenLoop_spec rp m1.expr occ hocc' as ⟨ok1, hok1⟩
  obtain ⟨n0, hn0⟩ := PremNode_of_rep hmr.2.2.2
  have hnb := (PremIndex_of_getElem? hn0).1
  step as ⟨n, hn⟩
  have hn' : n = n0 := by rw [hn]; exact (PremIndex_of_getElem? hn0).2
  subst hn'
  have hocc2 := PremOcc_iff (rp := rp) (ra := ra) hW hmr.2.2.2 hoc
  have hQ : ok1 = true ↔ ∀ x ∈ Expr.occ 0 (A.member dl m.label) m.expr, x.1.IsGiven → x.1 = m.expr :=
    hok1.trans hocc2
  have hlbl : m1.label.val = m.label := hmr.1.1
  have hgv : (∃ u f, rp.exprs.nodes.val[m1.expr.val]? = some (ir.program.Node.Given u f)) ↔
      m.expr.IsGiven := PremGiven_of_rep hmr.2.2.2
  by_cases hgiv : ∃ u f, rp.exprs.nodes.val[m1.expr.val]? = some (ir.program.Node.Given u f)
  · obtain ⟨u, f, hu⟩ := hgiv
    have hng : n = ir.program.Node.Given u f := Option.some.inj (hn0.symm.trans hu)
    subst hng
    simp only
    -- the expression is a `given` with the label `u`
    obtain ⟨l, fb, hmx, hl⟩ := PremGiven_inv hmr.2.2.2 hn0
    by_cases hok : ok1 = true
    · simp only [hok, ↓reduceIte, spec_ok]
      constructor
      · intro hh
        have hh' : u = m1.label := by simpa using hh
        refine ⟨hQ.mp hok, fun l' fb' hm' => ?_⟩
        rw [hmx] at hm'
        simp only [Expr.given.injEq] at hm'
        rw [← hm'.1, hl, hh', hlbl]
      · rintro ⟨_, h2⟩
        have := h2 l fb hmx
        have : u = m1.label := UScalar.eq_of_val_eq (by rw [← hl, this, hlbl])
        simpa using this
    · have hokf : ok1 = false := Bool.eq_false_iff.mpr hok
      simp only [hokf, Bool.false_eq_true, ↓reduceIte, spec_ok]
      constructor
      · intro hh; exact absurd hh (by simp)
      · rintro ⟨h1, _⟩; exact absurd (hQ.mpr h1) hok
  · have hng : ¬ m.expr.IsGiven := fun hh => hgiv (hgv.mpr hh)
    cases n <;> first
      | (exfalso; exact hgiv ⟨_, _, hn0⟩)
      | (simp only [spec_ok]
         exact ⟨fun hh => ⟨hQ.mp hh, fun l fb hm' => absurd (by rw [hm']; trivial) hng⟩,
           fun h1 => hQ.mpr h1.1⟩)

theorem PremLabelsOf_spec (F : plan.premises.Facts) (a : Usize) (ls : alloc.vec.Vec Usize)
    (h : F.labels.val[a.val]? = some ls) :
    plan.premises.Facts.labels_of F a ⦃ r => r.val = ls.val ⦄ := by
  obtain ⟨hb, hv⟩ := PremIndex_of_getElem? h
  unfold plan.premises.Facts.labels_of
  step as ⟨v, hv'⟩
  have : v = ls := by rw [hv']; exact hv
  subst this
  simp [alloc.vec.Vec.deref]

theorem PremAllBind_spec (F : plan.premises.Facts)
    (hl : F.labels.val.length = F.applications.val.length) (d label : Usize) :
    plan.premises.all_applications_bind F d label ⦃ r =>
      r = true ↔ ∀ (k : Nat) (a : plan.occurrences.Application), F.applications.val[k]? = some a →
        a.applied = d → ∃ ls, F.labels.val[k]? = some ls ∧
          ∃ j, j < ls.val.length ∧ ls.val[j]? = some label ⦄ := by
  unfold plan.premises.all_applications_bind plan.premises.all_applications_bind_loop
    plan.premises.all_applications_bind_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => F.applications.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ F.applications.val.length ∧ (q.1 = true ↔
      ∀ (k : Nat) (a : plan.occurrences.Application), k < q.2.val →
        F.applications.val[k]? = some a → a.applied = d → ∃ ls, F.labels.val[k]? = some ls ∧
          ∃ j, j < ls.val.length ∧ ls.val[j]? = some label))
  · rintro ⟨ok1, a⟩ ⟨ha, h⟩
    simp only at ha h ⊢
    by_cases hok : ok1 = true
    · simp only [hok, ↓reduceIte]
      by_cases hlt : a < alloc.vec.Vec.len F.applications
      · have hs : a.val < F.applications.val.length := hlt
        simp only [hlt, ↓reduceIte]
        step as ⟨a1, ha1⟩
        have hok' := h.mp hok
        have hls : a.val < F.labels.val.length := by omega
        obtain ⟨ls, hls'⟩ : ∃ ls, F.labels.val[a.val]? = some ls :=
          ⟨_, List.getElem?_eq_getElem hls⟩
        have ha1' : F.applications.val[a.val]? = some a1 := by
          rw [ha1, List.getElem?_eq_getElem hs]
        by_cases hap : a1.applied = d
        · simp only [hap, ↓reduceIte]
          step with PremLabelsOf_spec F a ls hls' as ⟨s, hs'⟩
          step with PremContains_spec s label as ⟨b, hb⟩
          step as ⟨a2, ha2⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [ha2]
          constructor
          · intro hbt k a' hk hk' hap'
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt' | heq
            · exact hok' k a' hlt' hk' hap'
            · subst heq
              rw [ha1'] at hk'
              have := Option.some.inj hk'
              subst this
              refine ⟨ls, hls', ?_⟩
              have := hb.mp hbt
              rw [hs'] at this
              exact this
          · intro hh
            obtain ⟨ls', hls2, hj⟩ := hh a.val a1 (by omega) ha1' hap
            rw [hls'] at hls2
            have := Option.some.inj hls2
            subst this
            apply hb.mpr
            rw [hs']; exact hj
        · simp only [hap, ↓reduceIte]
          step as ⟨a2, ha2⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [ha2]
          constructor
          · intro _ k a' hk hk' hap'
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt' | heq
            · exact hok' k a' hlt' hk' hap'
            · subst heq
              rw [ha1'] at hk'
              have := Option.some.inj hk'
              subst this
              exact absurd hap' hap
          · intro _; trivial
      · simp only [hlt, ↓reduceIte, spec_ok]
        have : a.val = F.applications.val.length := by
          have : ¬ a.val < F.applications.val.length := hlt
          omega
        constructor
        · intro _ k a' hk hk'
          exact h.mp hok k a' (by have := (PremIndex_of_getElem? hk).1; omega) hk hk'
        · intro _; trivial
    · have hokf : ok1 = false := Bool.eq_false_iff.mpr hok
      simp only [hokf, Bool.false_eq_true, ↓reduceIte, spec_ok]
      constructor
      · intro hh; exact absurd hh (by simp)
      · intro hh
        apply absurd _ hok
        rw [h]
        intro k a' hk hk' hap
        exact hh k a' hk' hap
  · refine ⟨by simp, by simp, ?_⟩
    simp

/-- An element type that is a set of instances, or a row. -/
def PremIsInst : ir.syntax.Elem → Bool
  | .Inst _ => true
  | .Row _ => true
  | _ => false

theorem PremInstDefs_spec (e : ir.syntax.Elem) :
    plan.types.inst_defs e ⦃ r => r.isSome = PremIsInst e ⦄ := by
  unfold plan.types.inst_defs
  cases e <;> simp [PremIsInst]
  · step as ⟨v, hv⟩
    simp
  · unfold plan.types.single
    simp [lift, alloc.vec.Vec.extend_from_slice]
    obtain ⟨c, hc, _⟩ := PremSpec_ok (List.clone_spec (clone := liftFun1 core.clone.impls.CloneUsize.clone)
      (l := (Array.make 1#usize [‹Usize›] (by simp)).to_slice.val) (by intro x _; rfl))
    rw [hc]
    simp

theorem PremAllBind_lean {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} {apps : List plan.occurrences.Application} {labels : List (alloc.vec.Vec Usize)}
    (happs : List.Forall₂ (ApplicationRep rp ra) apps (P.applications A))
    (hlab : ∀ k, PremLabelsAt rp apps labels k) {d label : Usize} {dl l : Nat}
    (hd : NatRep d dl) (hl : label.val = l) :
    (∀ (k : Nat) (a : plan.occurrences.Application), apps[k]? = some a → a.applied = d →
        ∃ ls, labels[k]? = some ls ∧ ∃ j, j < ls.val.length ∧ ls.val[j]? = some label) ↔
      ∀ x ∈ P.applications A, x.2.1 = dl → l ∈ x.2.2.1.map Prod.fst := by
  constructor
  · intro h x hx hxd
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨a, ha, hxr⟩ := PremForall₂_getElem? happs k x hk
    obtain ⟨f, n, args, hnode, hargs, hf⟩ := PremApp_node hxr
    obtain ⟨f', n', args', hnode', ls', hls', hls''⟩ := hlab k a ha
    rw [hnode] at hnode'
    have := Option.some.inj hnode'
    obtain ⟨rfl, rfl, rfl⟩ := (by injection this with h1 h2 h3; exact ⟨h1, h2, h3⟩ :
      f = f' ∧ n = n' ∧ args = args')
    have hap : a.applied = d := UScalar.eq_of_val_eq (by rw [hxr.2.1.1, hxd, hd.1])
    obtain ⟨ls, hls, hj⟩ := h k a ha hap
    rw [hls'] at hls
    have := Option.some.inj hls
    subst this
    rw [PremArgsRep_labels hargs, ← hl]
    have := (PremMemLabel _ _).mp hj
    rw [hls''] at this
    simpa [Function.comp_def] using this
  · intro h k a ha hap
    obtain ⟨x, hx, hxr⟩ := PremForall₂_getElem?' happs k a ha
    obtain ⟨f, n, args, hnode, hargs, hf⟩ := PremApp_node hxr
    obtain ⟨f', n', args', hnode', ls, hls, hls''⟩ := hlab k a ha
    rw [hnode] at hnode'
    have := Option.some.inj hnode'
    obtain ⟨rfl, rfl, rfl⟩ := (by injection this with h1 h2 h3; exact ⟨h1, h2, h3⟩ :
      f = f' ∧ n = n' ∧ args = args')
    have hxd : x.2.1 = dl := by rw [← hxr.2.1.1, hap, hd.1]
    have hmem := h x (List.mem_of_getElem? hx) hxd
    refine ⟨ls, hls, ?_⟩
    rw [PremMemLabel, hls'']
    rw [PremArgsRep_labels hargs, ← hl] at hmem
    simpa [Function.comp_def] using hmem

end Lemma.Link
