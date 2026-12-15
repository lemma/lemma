module
public import Proofs.Reasons.TypingMemberTyped
public import Proofs.Plan.PremisesMember

/-! `given_reasons`: a `given` is the whole expression of the member whose label it names. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

theorem given_loop_eq (rp : ir.program.Program) (expr : Usize)
    (occ : alloc.vec.Vec plan.occurrences.Occurrence) :
    plan.typing_reasons.given_reasons_loop rp.exprs rp.definitions rp.measures rp.root expr occ true
      0#usize = plan.premises.given_placement_ok_loop rp.exprs rp.definitions rp.measures rp.root
      expr occ true 0#usize := by
  unfold plan.typing_reasons.given_reasons_loop plan.premises.given_placement_ok_loop
  rfl

/-- `given_reasons`. -/
theorem given_acc {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} {L : Limits} {d mi : Usize} {dl ll : Nat} {D : Definition} {m : MemberDecl}
    {rd : ir.program.Definition} {rm : ir.program.Member} (E : MemEnv rp ra P A d mi dl ll D m rd rm)
    (sp : plan.reports.Spot) (out : alloc.vec.Vec plan.reports.Report)
    (hroom : out.val.length + 4 < Usize.max) :
    Spec' (plan.typing_reasons.given_reasons rp ra sp d mi out)
      (fun out' => Acc sp (TyF P A L (.member dl ll)) out out'
        (fun c => P.MemberFails A dl m c ∧ (c = .givenNotWhole ∨ c = .givenLabelMismatch)) 2) := by
  have hF : ∀ c : Reason, (∀ ns, c ≠ .noType ns) → c ≠ .declaredTypeMismatch →
      (false = true ↔ TyF P A L (.member dl ll) c) := fun c h1 h2 =>
    ⟨fun h => absurd h (by simp), fun h => absurd h (tyf_member_not h1 h2)⟩
  have hmem := member_of_find E.hmem
  have hHE : P.HasExpr m.expr :=
    ⟨D, List.mem_of_getElem? E.hD, Or.inl ⟨m, hmem.1, Relation.ReflTransGen.refl⟩⟩
  have hlbl : rm.label.val = m.label := E.hmr.1.1
  unfold plan.typing_reasons.given_reasons
  rw [E.idx_def]
  simp only [Std.bind_ok]
  rw [E.idx_mem]
  simp only [Std.bind_ok]
  obtain ⟨ann, hann1, hann⟩ := spec_imp_exists (SC.member_ann_rep E.hin E.hD hmem.1 d rm.label
    E.hd.1 hlbl)
  rw [hann1]
  simp only [Std.bind_ok]
  obtain ⟨occ, hocc1, hocc⟩ := Produce.occurrences_proof rp ra P A 0#u128 rm.expr ann 0 m.expr
    (A.member dl m.label) E.hin hHE (by simp) E.hmr.2.2.2 hann
  rw [hocc1]
  simp only [Std.bind_ok]
  have hocc' : ∀ (k : Nat) (o : plan.occurrences.Occurrence), occ.val[k]? = some o →
      ∃ n, rp.exprs.nodes.val[o.expr.val]? = some n := by
    intro k o ho
    obtain ⟨x, _, hx⟩ := PremForall₂_getElem?' hocc k o ho
    exact PremNode_of_rep hx.1
  obtain ⟨whole, hwhole1, hwhole⟩ := spec_imp_exists (PremGivenLoop_spec rp rm.expr occ hocc')
  rw [given_loop_eq, hwhole1]
  simp only [Std.bind_ok]
  have hwhole' : whole = true ↔ ∀ x ∈ Expr.occ 0 (A.member dl m.label) m.expr,
      x.1.IsGiven → x.1 = m.expr := hwhole.trans (PremOcc_iff E.hin.2.1.1 E.hmr.2.2.2 hocc)
  refine Spec'.bind (Acc.push_unless (n := 0) (Acc.refl sp (TyF P A L (.member dl ll)) out) whole
    (P.MemberFails A dl m .givenNotWhole) (by
      show whole = true ↔ ¬ ¬ ∀ x ∈ Expr.occ 0 (A.member dl m.label) m.expr,
        x.1.IsGiven → x.1 = m.expr
      rw [not_not]; exact hwhole')
    plan.reports.Reason.GivenNotWhole .givenNotWhole trivial false (hF _ (by simp) (by simp))
    (by simp) (by omega)) ?_
  intro out1 hacc1
  have hl1 := hacc1.length
  obtain ⟨n0, hn0⟩ := PremNode_of_rep E.hmr.2.2.2
  have hnl : rm.expr.val < rp.exprs.nodes.val.length := (List.getElem?_eq_some_iff.mp hn0).1
  have hn' : rp.exprs.nodes.val[rm.expr.val] = n0 := (List.getElem?_eq_some_iff.mp hn0).2
  rw [vec_index_ok rp.exprs.nodes rm.expr hnl, hn']
  simp only [Std.bind_ok]
  have hgv : (∃ u f, rp.exprs.nodes.val[rm.expr.val]? = some (ir.program.Node.Given u f)) ↔
      m.expr.IsGiven := PremGiven_of_rep E.hmr.2.2.2
  have hfinal : ∀ (mm : Bool), (mm = true ↔ P.MemberFails A dl m .givenLabelMismatch) →
      Spec' (if mm = true then (do
          let r ← plan.typing_reasons.report sp plan.reports.Reason.GivenLabelMismatch false
          alloc.vec.Vec.push out1 r) else ok out1)
        (fun out' => Acc sp (TyF P A L (.member dl ll)) out out'
          (fun c => P.MemberFails A dl m c ∧ (c = .givenNotWhole ∨ c = .givenLabelMismatch)) 2) := by
    intro mm hmm
    refine Spec'.mono (Acc.push_if (n := 1) hacc1 mm _ hmm plan.reports.Reason.GivenLabelMismatch
      .givenLabelMismatch trivial false (hF _ (by simp) (by simp)) ?_ (by omega)) ?_
    · rintro c ((h | ⟨rfl, -⟩)) <;> simp
      exact h.elim
    · intro o ho
      refine (ho.congr (fun c => ?_)).mono (by omega)
      constructor
      · rintro ((h | ⟨rfl, h⟩) | ⟨rfl, h⟩)
        · exact h.elim
        · exact ⟨h, Or.inl rfl⟩
        · exact ⟨h, Or.inr rfl⟩
      · rintro ⟨h, (rfl | rfl)⟩
        · exact Or.inl (Or.inr ⟨rfl, h⟩)
        · exact Or.inr ⟨rfl, h⟩
  by_cases hgiv : ∃ u f, n0 = ir.program.Node.Given u f
  · obtain ⟨u, f, rfl⟩ := hgiv
    obtain ⟨l, fb, hmx, hl⟩ := PremGiven_inv E.hmr.2.2.2 hn0
    simp only [Std.bind_ok]
    refine hfinal _ ?_
    show _ ↔ ¬ ∀ l fb, m.expr = Expr.given l fb → l = m.label
    constructor
    · intro h hall
      have := hall l fb hmx
      have hu : u.val = m.label := by rw [← hl]; exact this
      apply (by simpa using h : ¬ u = rm.label)
      exact UScalar.eq_of_val_eq (by rw [hu, hlbl])
    · intro h
      have hne : l ≠ m.label := fun hh => h (fun l' fb' hm' => by
        rw [hmx] at hm'; simp only [Expr.given.injEq] at hm'; rw [← hm'.1]; exact hh)
      simp only [bne_iff_ne, ne_eq]
      intro hu
      apply hne
      rw [hl, ← hlbl, hu]
  · have hnog : ∀ l fb, m.expr ≠ Expr.given l fb := by
      intro l fb hm
      have : m.expr.IsGiven := by rw [hm]; trivial
      obtain ⟨u, f, hu⟩ := hgv.mpr this
      exact hgiv ⟨u, f, Option.some.inj (hn0.symm.trans hu)⟩
    have hmm : (false = true ↔ P.MemberFails A dl m .givenLabelMismatch) := by
      show _ ↔ ¬ ∀ l fb, m.expr = Expr.given l fb → l = m.label
      constructor
      · intro h; exact absurd h (by simp)
      · intro h; exact absurd (fun l fb hm => absurd hm (hnog l fb)) h
    cases n0 <;> first
      | (exfalso; exact hgiv ⟨_, _, rfl⟩)
      | (simp only [Std.bind_ok]; exact hfinal false hmm)

end Lemma.Link
