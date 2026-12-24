module
public import Proofs.Reasons.TypingMemberCtx

/-! `declared_reasons`: the clauses `declaredTypeNotWellFormed`, `rowMemberType` and
`rowFallbackNotEmpty` of `Program.MemberFails`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

/-- A reason that is no secondary one at a member. -/
theorem tyf_member_not {P : Program} {A : Annotations} {dl ll : Nat} {c : Reason}
    (h1 : ∀ ns, c ≠ .noType ns) (h2 : c ≠ .declaredTypeMismatch) :
    ¬ TyF P A (.member dl ll) c := by
  intro h
  unfold TyF Spot.Secondary at h
  cases c <;> simp_all

/-- The member is a row, or a list of rows that is no `given` of the definition itself. -/
def BadRows (T : Ty) (e : Expr) (dl : Nat) : Prop :=
  ¬ ((∀ r, T ≠ .elem (.row r)) ∧ ∀ r, T = .list (.row r) → r = dl ∧ e.IsGiven)

theorem badRows_ok {T : Ty} {e : Expr} {dl : Nat} (hA : ∀ r, T ≠ .elem (.row r))
    (hB : ∀ r, T = .list (.row r) → r = dl ∧ e.IsGiven) : false = true ↔ BadRows T e dl :=
  ⟨fun h => absurd h (by simp), fun h => absurd ⟨hA, hB⟩ h⟩

theorem badRows_elem {T : Ty} {e : Expr} {dl : Nat} {f : Elem} (hf : T = .elem f)
    (hn : ∀ r, f ≠ .row r) : false = true ↔ BadRows T e dl := by
  subst hf
  exact badRows_ok (fun r h => hn r (Ty.elem.inj h)) (fun r h => nomatch h)

theorem badRows_elem_row {T : Ty} {e : Expr} {dl r1 : Nat} (hf : T = .elem (.row r1)) :
    true = true ↔ BadRows T e dl := by
  subst hf
  exact ⟨fun _ h => h.1 r1 rfl, fun _ => rfl⟩

theorem badRows_list {T : Ty} {e : Expr} {dl : Nat} {f : Elem} (hf : T = .list f)
    (hn : ∀ r, f ≠ .row r) : false = true ↔ BadRows T e dl := by
  subst hf
  exact badRows_ok (fun r h => nomatch h) (fun r h => absurd (Ty.list.inj h) (hn r))

theorem badRows_keyed {T : Ty} {e : Expr} {dl : Nat} {S : Finset Nat} {qs : List KeyPart}
    (hf : T = .keyed S qs) : false = true ↔ BadRows T e dl := by
  subst hf
  exact badRows_ok (fun r h => nomatch h) (fun r h => nomatch h)

theorem badRows_list_row {T : Ty} {e : Expr} {dl r1 : Nat} {b2 : Bool} (hf : T = .list (.row r1))
    (hr : r1 = dl) (hb : b2 = true ↔ e.IsGiven) : (!b2) = true ↔ BadRows T e dl := by
  subst hf
  subst hr
  have hA : ∀ r, Ty.list (.row r1) ≠ Ty.elem (.row r) := fun r h => nomatch h
  constructor
  · intro h hAB
    have hg := (hAB.2 r1 rfl).2
    have : b2 = true := hb.mpr hg
    simp [this] at h
  · intro h
    cases b2 with
    | false => rfl
    | true =>
      exact absurd ⟨hA, fun r hr => by
        have := Elem.row.inj (Ty.list.inj hr)
        exact ⟨this.symm, hb.mp rfl⟩⟩ h

theorem badRows_list_other {T : Ty} {e : Expr} {dl r1 : Nat} (hf : T = .list (.row r1))
    (hr : r1 ≠ dl) : (!false) = true ↔ BadRows T e dl := by
  subst hf
  exact ⟨fun _ h => hr (h.2 r1 rfl).1, fun _ => rfl⟩

/-- The rest of `declared_reasons` after the type is well formed. -/
theorem declared_rest {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} {d mi : Usize} {dl ll : Nat} {D : Definition} {m : MemberDecl}
    {rd : ir.program.Definition} {rm : ir.program.Member} (E : MemEnv rp ra P A d mi dl ll D m rd rm)
    (sp : plan.reports.Spot) (out out1 : alloc.vec.Vec plan.reports.Report) (ty : ir.syntax.Ty)
    (hty : TyRep ty m.ty) (bad : Bool)
    (hbad : bad = true ↔ ¬ ((∀ r, m.ty ≠ .elem (.row r)) ∧
      ∀ r, m.ty = .list (.row r) → r = dl ∧ m.expr.IsGiven))
    (hacc : Acc (MemberLt P A dl ll) sp (TyF P A (.member dl ll)) out out1
      (fun c => P.MemberFails A dl m c ∧ c = .declaredTypeNotWellFormed) 1)
    (hroom : out.val.length + 4 < Usize.max) :
    Spec' (do
      let out2 ← (if bad = true then (do
          let r ← plan.typing_reasons.report sp plan.reports.Reason.RowMemberType false
          alloc.vec.Vec.push out1 r) else ok out1)
      let b1 ← plan.premises.row_fallback_ok rp ty rm.expr
      if b1 = true then ok out2 else (do
        let r ← plan.typing_reasons.report sp plan.reports.Reason.RowFallbackNotEmpty false
        alloc.vec.Vec.push out2 r))
      (fun out' => Acc (MemberLt P A dl ll) sp (TyF P A (.member dl ll)) out out'
        (fun c => P.MemberFails A dl m c ∧
          (c = .declaredTypeNotWellFormed ∨ c = .rowMemberType ∨ c = .rowFallbackNotEmpty)) 3) := by
  have hF : ∀ c : Reason, (∀ ns, c ≠ .noType ns) → c ≠ .declaredTypeMismatch →
      (false = true ↔ TyF P A (.member dl ll) c) := fun c h1 h2 =>
    ⟨fun h => absurd h (by simp), fun h => absurd h (tyf_member_not h1 h2)⟩
  refine Spec'.bind (Acc.push_if (n := 1) hacc bad _ hbad plan.reports.Reason.RowMemberType
    .rowMemberType trivial false (hF _ (by simp) (by simp)) ?_ ?_) ?_
  · rintro c ⟨-, rfl⟩; exact RLt.clause (by simp [Reason.slot])
  · have := hacc.length; omega
  intro out2 hacc2
  obtain ⟨b1, hb1, hbi⟩ := Lemma.Proofs.spec_imp_exists (PremRowFallback_spec (rp := rp) ty m.ty rm.expr m.expr hty
    E.hmr.2.2.2.1)
  rw [hb1]
  simp only [Std.bind_ok]
  refine Spec'.mono (Acc.push_unless (n := 2) hacc2 b1 _ (by
      rw [hbi]; exact not_not.symm) plan.reports.Reason.RowFallbackNotEmpty .rowFallbackNotEmpty
    trivial false (hF _ (by simp) (by simp)) ?_ ?_) ?_
  · rintro c ((⟨-, rfl⟩ | ⟨rfl, -⟩)) <;> exact RLt.clause (by simp [Reason.slot])
  · have := hacc2.length; omega
  · intro o ho
    refine (ho.congr (fun c => ?_)).mono (by omega)
    constructor
    · rintro ((⟨h, rfl⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩)
      · exact ⟨h, Or.inl rfl⟩
      · exact ⟨h, Or.inr (Or.inl rfl)⟩
      · exact ⟨h, Or.inr (Or.inr rfl)⟩
    · rintro ⟨h, (rfl | rfl | rfl)⟩
      · exact Or.inl (Or.inl ⟨h, rfl⟩)
      · exact Or.inl (Or.inr ⟨rfl, h⟩)
      · exact Or.inr ⟨rfl, h⟩


/-- `declared_reasons`. -/
theorem declared_acc {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} {d mi : Usize} {dl ll : Nat} {D : Definition} {m : MemberDecl}
    {rd : ir.program.Definition} {rm : ir.program.Member} (E : MemEnv rp ra P A d mi dl ll D m rd rm)
    (sp : plan.reports.Spot) (out : alloc.vec.Vec plan.reports.Report)
    (hroom : out.val.length + 4 < Usize.max) :
    Spec' (SC.delivered (plan.typing_reasons.declared_reasons SC.directReports rp sp d mi ((),out)))
      (fun out' => Acc (MemberLt P A dl ll) sp (TyF P A (.member dl ll)) out out'
        (fun c => P.MemberFails A dl m c ∧
          (c = .declaredTypeNotWellFormed ∨ c = .rowMemberType ∨ c = .rowFallbackNotEmpty)) 3) := by
  have hF : ∀ c : Reason, (∀ ns, c ≠ .noType ns) → c ≠ .declaredTypeMismatch →
      (false = true ↔ TyF P A (.member dl ll) c) := fun c h1 h2 =>
    ⟨fun h => absurd h (by simp), fun h => absurd h (tyf_member_not h1 h2)⟩
  unfold plan.typing_reasons.declared_reasons
  rw [E.idx_def]
  simp only [Std.bind_ok]
  rw [E.idx_mem]
  simp only [Std.bind_ok]
  obtain ⟨b, hb, hbi⟩ := tyWf_proof rp ra P A d rm.ty dl m.ty E.hin E.hd E.hmr.2.1
  rw [hb]
  simp only [Std.bind_ok]
  simp only [plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.report,
    Std.bind_assoc,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
    SC.delivered_bind,SC.delivered_if,SC.delivered_value,Std.bind_pure]
  rw [SC.report_else_eq]
  case same =>
    cases rm.ty with
    | Elem e | List e => cases e <;> simp only [bind_ok, uncurry, Std.bind_assoc, SC.delivered_value, Std.bind_pure]
    | Keyed => simp only [bind_ok, SC.delivered_value, Std.bind_pure]
  refine Spec'.bind (Acc.push_unless (n := 0) (Acc.refl (R := MemberLt P A dl ll) sp (TyF P A (.member dl ll)) out) b
    (P.MemberFails A dl m .declaredTypeNotWellFormed) (by
      show _ ↔ ¬ ¬ _
      rw [not_not]; exact hbi) plan.reports.Reason.DeclaredTypeNotWellFormed
    .declaredTypeNotWellFormed trivial false (hF _ (by simp) (by simp)) (by simp) (by omega)) ?_
  intro out1 hacc1
  have hacc1' : Acc (MemberLt P A dl ll) sp (TyF P A (.member dl ll)) out out1
      (fun c => P.MemberFails A dl m c ∧ c = .declaredTypeNotWellFormed) 1 := by
    refine (hacc1.congr (fun c => ?_)).mono (by omega)
    constructor
    · rintro (h | ⟨rfl, h⟩)
      · exact h.elim
      · exact ⟨h, rfl⟩
    · rintro ⟨h, rfl⟩; exact Or.inr ⟨rfl, h⟩
  clear hacc1
  have hbadT : ∀ (bad : Bool),
      (bad = true ↔ ¬ ((∀ r, m.ty ≠ .elem (.row r)) ∧
        ∀ r, m.ty = .list (.row r) → r = dl ∧ m.expr.IsGiven)) →
      Spec' (do
      let out2 ← (if bad = true then (do
          let r ← plan.typing_reasons.report sp plan.reports.Reason.RowMemberType false
          alloc.vec.Vec.push out1 r) else ok out1)
      let b1 ← plan.premises.row_fallback_ok rp rm.ty rm.expr
      if b1 = true then ok out2 else (do
        let r ← plan.typing_reasons.report sp plan.reports.Reason.RowFallbackNotEmpty false
        alloc.vec.Vec.push out2 r))
      (fun out' => Acc (MemberLt P A dl ll) sp (TyF P A (.member dl ll)) out out'
        (fun c => P.MemberFails A dl m c ∧
          (c = .declaredTypeNotWellFormed ∨ c = .rowMemberType ∨ c = .rowFallbackNotEmpty)) 3) :=
    fun bad hbad => declared_rest E sp out out1 rm.ty E.hmr.2.1 bad hbad hacc1' hroom
  have hty := E.hmr.2.1
  rcases hrt : rm.ty with e | e | ⟨a, c⟩
  · rw [hrt] at hty hbadT
    obtain ⟨f, hf, hef⟩ := typ_tyRep_elem hty
    rcases e with _ | _ | _ | _ | _ | _ | r0
    all_goals first
      | (obtain ⟨r1, rfl, -⟩ := PremElemRep_row hef
         simp only [Std.bind_ok, SC.delivered_value, Std.bind_pure, SC.report_then]
         exact hbadT true (badRows_elem_row hf))
      | (have hn : ∀ r, f ≠ .row r := by cases f <;> simp_all [ElemRep]
         simp only [Std.bind_ok, SC.delivered_value, Std.bind_pure, SC.report_then]
         exact hbadT false (badRows_elem hf hn))
  · rw [hrt] at hty hbadT
    obtain ⟨f, hf, hef⟩ := typ_tyRep_list hty
    rcases e with _ | _ | _ | _ | _ | _ | r0
    rotate_left 6
    · obtain ⟨r1, rfl, hr1⟩ := PremElemRep_row hef
      obtain ⟨n0, hn0⟩ := Lemma.Link.ExprRep.node E.hmr.2.2.2.1
      have hgv : (∃ u f, n0 = ir.program.Node.Given u f) ↔ m.expr.IsGiven := by
        rw [← PremGiven_of_rep E.hmr.2.2.2.1]
        constructor
        · rintro ⟨u, f, rfl⟩; exact ⟨u, f, hn0⟩
        · rintro ⟨u, f, h1⟩; rw [hn0] at h1; exact ⟨u, f, Option.some.inj h1⟩
      by_cases hrd : r0 = d
      · subst hrd
        obtain ⟨bg, hbg, hbgi⟩ := Lemma.Proofs.spec_imp_exists (PremIsGiven_spec rp rm.expr n0 hn0)
        simp only [↓reduceIte, hbg, Std.bind_ok, uncurry, SC.delivered_value, Std.bind_pure, SC.report_then]
        have hr1' : r1 = dl := by rw [← hr1, E.hd.1]
        exact hbadT _ (badRows_list_row hf hr1' (hbgi.trans hgv))
      · have hr1' : r1 ≠ dl := by
          intro h; apply hrd; exact UScalar.eq_of_val_eq (by rw [hr1, h, E.hd.1])
        simp only [hrd, ↓reduceIte, Std.bind_ok, uncurry, SC.delivered_value, Std.bind_pure, SC.report_then]
        exact hbadT true (badRows_list_other hf hr1')
    all_goals
      have hn : ∀ r, f ≠ .row r := by cases f <;> simp_all [ElemRep]
      simp only [Std.bind_ok, uncurry, SC.delivered_value, Std.bind_pure, SC.report_then]
      exact hbadT false (badRows_list hf hn)
  · rw [hrt] at hty hbadT
    obtain ⟨S, qs, hS⟩ := PremTyRep_keyed hty
    simp only [Std.bind_ok, SC.delivered_value, Std.bind_pure, SC.report_then]
    exact hbadT false (badRows_keyed hS)

end Lemma.Link
