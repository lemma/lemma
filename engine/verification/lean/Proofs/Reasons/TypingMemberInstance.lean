module
public import Proofs.Reasons.TypingMemberAbout
public import Proofs.Reasons.TypingShared

/-! `instance_reasons`: the clauses `instanceNotBound` and `requestMakesInstance` of
`Program.MemberFails`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

/-- `is_open_instance`: the member is `given` of its own label with no fallback, of the type of an
instance. -/
theorem open_instance_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} {d mi : Usize} {dl ll : Nat} {D : Definition} {m : MemberDecl}
    {rd : ir.program.Definition} {rm : ir.program.Member} (E : MemEnv rp ra P A d mi dl ll D m rd rm) :
    Spec' (plan.typing_reasons.is_open_instance rp d mi)
      (fun r => r = true ↔ (m.expr = .given m.label none ∧ m.ty.instDefs.isSome = true)) := by
  unfold plan.typing_reasons.is_open_instance
  rw [E.idx_def]
  simp only [Std.bind_ok]
  rw [E.idx_mem]
  simp only [Std.bind_ok]
  obtain ⟨n0, hn0⟩ := Lemma.Link.ExprRep.node E.hmr.2.2.2
  rw [vecIndexOk _ _ hn0]
  simp only [Std.bind_ok]
  have hlbl : rm.label.val = m.label := E.hmr.1.1
  have hgv : (∃ u f, n0 = ir.program.Node.Given u f) ↔ m.expr.IsGiven := by
    rw [← PremGiven_of_rep E.hmr.2.2.2]
    constructor
    · rintro ⟨u, f, rfl⟩; exact ⟨u, f, hn0⟩
    · rintro ⟨u, f, h1⟩; rw [hn0] at h1; exact ⟨u, f, Option.some.inj h1⟩
  have hnot : (¬ ∃ (u : Usize) (f : Option Usize), n0 = ir.program.Node.Given u f) →
      Spec' (ok false) (fun r => r = true ↔ (m.expr = .given m.label none ∧
        m.ty.instDefs.isSome = true)) := by
    intro hne
    refine Spec'.of_ok ⟨fun h => by simp at h, fun ⟨h, _⟩ => ?_⟩
    exact (hne (hgv.mpr (by rw [h]; trivial))).elim
  cases n0 with
  | Given u o =>
    cases o with
    | none =>
      have hx := PremGiven_none_inv E.hmr.2.2.2 hn0
      by_cases hl : u = rm.label
      · simp only [hl, ↓reduceIte]
        have hmx : m.expr = .given m.label none := by rw [hx, ← hlbl, hl]
        have hty := E.hmr.2.1
        cases hrt : rm.ty with
        | Elem e =>
          simp only
          rw [hrt] at hty
          obtain ⟨f, hf, hef⟩ := typ_tyRep_elem hty
          refine Spec'.bind (Spec'.of_spec (PremInstDefs_spec e)) ?_
          intro o1 ho1
          refine Spec'.of_ok ?_
          have hinst : PremIsInst e = true ↔ m.ty.instDefs.isSome = true := by
            rw [hf]; exact PremInstDefs_rep hef
          show core.option.Option.is_some o1 = true ↔ _
          have : core.option.Option.is_some o1 = o1.isSome := rfl
          rw [this, ho1]
          exact ⟨fun h => ⟨hmx, hinst.mp h⟩, fun h => hinst.mpr h.2⟩
        | List e =>
          simp only
          rw [hrt] at hty
          refine Spec'.of_ok ⟨fun h => by simp at h, fun ⟨_, hh⟩ => ?_⟩
          cases hm' : m.ty <;> simp_all [TyRep, Ty.instDefs]
        | Keyed a b =>
          simp only
          rw [hrt] at hty
          refine Spec'.of_ok ⟨fun h => by simp at h, fun ⟨_, hh⟩ => ?_⟩
          cases hm' : m.ty <;> simp_all [TyRep, Ty.instDefs]
      · simp only [hl, ↓reduceIte]
        refine Spec'.of_ok ⟨fun h => by simp at h, fun ⟨hh, _⟩ => ?_⟩
        exfalso
        apply hl
        have : m.label = u.val := by
          have := congrArg (fun e => match e with | .given l _ => l | _ => 0) (hx.symm.trans hh)
          simpa using this.symm
        exact UScalar.eq_of_val_eq (by rw [hlbl, this])
    | some j =>
      obtain ⟨x, hx⟩ := PremGiven_some_inv E.hmr.2.2.2 hn0
      simp only
      refine Spec'.of_ok ⟨fun h => by simp at h, fun ⟨hh, _⟩ => ?_⟩
      rw [hx] at hh
      simp at hh
  | _ => exact hnot (by rintro ⟨u, f, h⟩; cases h)


/-- `instance_reasons`. -/
theorem instance_acc {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} {d mi : Usize} {dl ll : Nat} {D : Definition} {m : MemberDecl}
    {rd : ir.program.Definition} {rm : ir.program.Member} (E : MemEnv rp ra P A d mi dl ll D m rd rm)
    (sh : plan.Shared) (hsh : PremFactsOk rp ra P A sh.facts)
    (sp : plan.reports.Spot) (out : alloc.vec.Vec plan.reports.Report)
    (hroom : out.val.length + 3 < Usize.max) :
    Spec' (plan.typing_reasons.instance_reasons rp sh sp d mi out)
      (fun out' => Acc sp (TyF P A (.member dl ll)) out out'
        (fun c => P.MemberFails A dl m c ∧ (c = .instanceNotBound ∨ c = .requestMakesInstance)) 2) := by
  have hF : ∀ c : Reason, (∀ ns, c ≠ .noType ns) → c ≠ .declaredTypeMismatch →
      (false = true ↔ TyF P A (.member dl ll) c) := fun c h1 h2 =>
    ⟨fun h => absurd h (by simp), fun h => absurd h (tyf_member_not h1 h2)⟩
  unfold plan.typing_reasons.instance_reasons
  rw [E.idx_def]
  simp only [Std.bind_ok]
  rw [E.idx_mem]
  simp only [Std.bind_ok]
  refine Spec'.bind (open_instance_spec E) ?_
  intro O hO
  have hlbl : rm.label.val = m.label := E.hmr.1.1
  by_cases hOt : O = true
  · obtain ⟨hmx, hinst⟩ := hO.mp hOt
    simp only [hOt, ↓reduceIte]
    obtain ⟨b1, hb1, hb1i⟩ := Lemma.Proofs.spec_imp_exists (PremAllBind_spec sh.facts hsh.2.1 d rm.label)
    rw [hb1]
    simp only [Std.bind_ok]
    have hbind := PremAllBind_lean (labels := sh.facts.labels.val) hsh.1 hsh.2.2.1 E.hd hlbl
    have hpNB : P.MemberFails A dl m .instanceNotBound ↔
        ¬ ∀ a ∈ P.applications A, a.2.1 = dl → m.label ∈ a.2.2.1.map Prod.fst :=
      ⟨fun h => h.2.2, fun h => ⟨hmx, hinst, h⟩⟩
    refine Spec'.bind (Spec'.bind (Acc.push_unless (n := 0) (Acc.refl sp (TyF P A (.member dl ll)) out) b1
      (P.MemberFails A dl m .instanceNotBound) (by
        rw [hpNB, not_not]; exact hb1i.trans hbind)
      plan.reports.Reason.InstanceNotBound .instanceNotBound trivial false
      (hF _ (by simp) (by simp)) (by simp) (by omega))
      (fun v hv => Spec'.of_ok (a := (sh, v))
        (Q := fun p : plan.Shared × alloc.vec.Vec plan.reports.Report => p.1 = sh ∧
          Acc sp (TyF P A (.member dl ll)) out p.2
            (fun c => False ∨ c = Reason.instanceNotBound ∧
              P.MemberFails A dl m Reason.instanceNotBound) (0 + 1)) ⟨rfl, hv⟩)) ?_
    rintro ⟨s1, out1⟩ ⟨hs1, hacc1⟩
    simp only at hs1
    rw [hs1]
    change Spec' (do
      let b ← sh.facts.request_makes rp d
      if b = true then do
          let r ← plan.typing_reasons.report sp plan.reports.Reason.RequestMakesInstance false
          out1.push r
        else ok out1) _
    obtain ⟨b2, hb2, hb2i⟩ := Lemma.Proofs.spec_imp_exists (PremRequestMakes_spec rp sh.facts hsh.2.2.2.1 d)
    rw [hb2]
    simp only [Std.bind_ok]
    have hP := E.hin.1
    have hmkL : (d = rp.root ∨ ∃ e m, PremRows rp sh.facts.open.val d.val e m) ↔
        P.RequestMakes A dl := by
      unfold Program.RequestMakes
      rw [E.hd.1, PremRequestRows_lean hP hsh dl]
      have hroot : rp.root.val = P.root := hP.2.2.1.1
      constructor
      · rintro (h1 | h1)
        · exact Or.inl (by rw [← hroot, ← h1]; exact E.hd.1.symm)
        · exact Or.inr h1
      · rintro (h1 | h1)
        · exact Or.inl (UScalar.eq_of_val_eq (by rw [hroot, ← h1]; exact E.hd.1))
        · exact Or.inr h1
    have hpRM : P.MemberFails A dl m .requestMakesInstance ↔ P.RequestMakes A dl :=
      ⟨fun h => h.2.2, fun h => ⟨hmx, hinst, h⟩⟩
    have hl1 := hacc1.length
    refine Spec'.mono (Acc.push_if (n := 1) hacc1 b2 _ (hb2i.trans hmkL |>.trans hpRM.symm)
      plan.reports.Reason.RequestMakesInstance .requestMakesInstance trivial false
      (hF _ (by simp) (by simp)) ?_ ?_) ?_
    · rintro c (h | ⟨rfl, -⟩)
      · exact h.elim
      · simp
    · omega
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
  · have hOf : O = false := Bool.eq_false_iff.mpr hOt
    simp only [hOf, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    refine Spec'.of_ok ?_
    refine (Acc.refl sp (TyF P A (.member dl ll)) out).congr (fun c => ?_) |>.mono (by omega)
    constructor
    · intro h; exact h.elim
    · rintro ⟨h, (rfl | rfl)⟩ <;> exact hOt (hO.mpr ⟨h.1, h.2.1⟩)

end Lemma.Link
