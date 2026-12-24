module
public import Proofs.Plan.ScopeShape
public import Proofs.Plan.ReportsSpots
public import Proofs.Plan.Pl2Roots
public import Proofs.Reasons.TypingNoTypePush
public import Proofs.Reasons.TypingMemberInstance
public import Proofs.Reasons.TypingMemberDeclared
public import Proofs.Reasons.TypingMemberAbout
public import Proofs.Plan.ReportsSizes

/-! `typed_reasons`: the typing of the expression of a member with its declared type, where the
evidence fits the expression. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

/-- The reports of `push_no_type` stand for the reasons `noType` of the paths, in the order of
the paths. -/
theorem noTypeRep_tyAre {R : Reason → Reason → Prop}
    (hord : ∀ a b, PathBefore a b → R (.noType a) (.noType b)) (sp : plan.reports.Spot) (F : Reason → Prop)
    (new : List plan.reports.Report) (Ls : List (List Nat × Bool)) (hrep : NoTypeRep sp new Ls)
    (hnd : (Ls.map Prod.fst).Pairwise PathBefore) (hF : ∀ q ∈ Ls, q.2 = true ↔ F (.noType q.1)) :
    TyAre R sp F new (fun c => ∃ q ∈ Ls, c = .noType q.1) := by
  induction hrep with
  | nil => exact (TyAre.nil sp F).congr (fun c => by simp)
  | @cons r q new' Ls' h hrest ih =>
    obtain ⟨hs, hk, ⟨v, hv, hvr⟩, hsec⟩ := h
    simp only [List.map_cons, List.pairwise_cons] at hnd
    have hF' : ∀ q' ∈ Ls', q'.2 = true ↔ F (.noType q'.1) := fun q' hq' =>
      hF q' (List.mem_cons_of_mem _ hq')
    have h1 := TyAre.single (R := R) sp F r (.noType q.1) hs hk (by rw [hv]; exact hvr)
      (hsec.trans (hF q (List.mem_cons_self ..)))
    have h2 := ih hnd.2 hF'
    have h3 := h1.append h2 (by
      rintro c c' rfl ⟨q', hq', rfl⟩
      exact hord _ _ (hnd.1 _ (List.mem_map.mpr ⟨q', hq', rfl⟩)))
    refine h3.congr (fun c => ?_)
    simp only [List.mem_cons]
    constructor
    · rintro (h | h)
      · exact ⟨q, Or.inl rfl, h⟩
      · obtain ⟨q', hq', hc⟩ := h; exact ⟨q', Or.inr hq', hc⟩
    · rintro ⟨q', (rfl | hq'), hc⟩
      · exact Or.inl hc
      · exact Or.inr ⟨q', hq', hc⟩

theorem MemEnv.fit_call {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} {d mi : Usize} {dl ll : Nat} {D : Definition}
    {m : MemberDecl} {rd : ir.program.Definition} {rm : ir.program.Member}
    (E : MemEnv rp ra P A d mi dl ll D m rd rm) (sh : plan.Shared) (indexes : ReportIndexes rp ra P A sh)
    : ∃ fit, plan.scope.member_fits rp ra sh d mi = ok fit ∧
        (fit = true ↔ Ann.Fits (A.member dl m.label) m.expr) :=
  member_fits_spec E.hin indexes E.hd E.hD E.hm

/-- `typed_reasons`. -/
theorem typed_acc (hNT : NoTypeSpec) {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} {d mi : Usize} {dl ll : Nat} {D : Definition}
    {m : MemberDecl} {rd : ir.program.Definition} {rm : ir.program.Member}
    (E : MemEnv rp ra P A d mi dl ll D m rd rm) (sh : plan.Shared) (indexes : ReportIndexes rp ra P A sh)
    (sp : plan.reports.Spot) (out : alloc.vec.Vec plan.reports.Report)
    (hroom : out.val.length + nodeLimit + 1 < Usize.max) :
    Spec' (SC.delivered (plan.typing_reasons.typed_reasons SC.directReports rp sh ra sp d mi ((),out)))
      (fun out' => Acc (MemberLt P A dl ll) sp (TyF P A (.member dl ll)) out out'
        (fun c => (c = .declaredTypeMismatch ∨ ∃ ns, c = .noType ns) ∧
          TyQ P A (.member dl ll) c) (nodeLimit + 1)) := by
  have hF : ∀ c : Reason, (∀ ns, c ≠ .noType ns) → c ≠ .declaredTypeMismatch →
      (false = true ↔ TyF P A (.member dl ll) c) := fun c h1 h2 =>
    ⟨fun h => absurd h (by simp), fun h => absurd h (tyf_member_not h1 h2)⟩
  have hmem := Lemma.Ir.member_mem_label E.hmem
  unfold plan.typing_reasons.typed_reasons
  rw [E.idx_def]
  simp only [Std.bind_ok]
  rw [E.idx_mem]
  simp only [Std.bind_ok]
  obtain ⟨fit,hfitc,hfiti⟩ := E.fit_call sh indexes
  rw [hfitc]
  simp only [Std.bind_ok]
  have hfiti' : fit = true ↔ Ann.Fits (A.member dl ll) m.expr := by
    rw [← E.hlab]; exact hfiti
  have hroot : fit = true → Spot.RootFits P A (.member dl ll) := by
    intro hf D' m' h1 h2
    rw [E.hD] at h1
    cases h1
    rw [E.hmem] at h2
    cases h2
    exact hfiti'.mp hf
  have hwalks : ∀ c : Reason, (c = .declaredTypeMismatch ∨ ∃ ns, c = .noType ns) → c.WalksExpression := by
    rintro c (rfl | ⟨ns, rfl⟩) <;> simp [Reason.WalksExpression]
  have hwf0 : Scope.WF P ⟨dl, []⟩ := fun T hT => nomatch hT
  have hs0 : ScopeRep { definition := d, binders := alloc.vec.Vec.new ir.syntax.Ty } ⟨dl, []⟩ :=
    ⟨E.hd, by simp [alloc.vec.Vec.new]⟩
  have hszA : (A.member dl ll).size < nodeLimit := by
    rw [← E.hlab]; exact member_tree_lt E.hin.2.2.2.2.2.1 E.hD hmem.1
  have hdl : dl < P.definitions.length := (List.getElem?_eq_some_iff.mp E.hD).1
  have hnoRoom : ∀ n : Nat, n ≤ nodeLimit → out.val.length + n + 1 < Usize.max := by
    intro n hn; omega
  by_cases hfit : fit = true
  · obtain ⟨o,call,hnone,hsome⟩ := least_type_none E.hin (index := some sh.members)
      (by intro t eq; cases eq; exact indexes.members) _ _ hwf0 hs0 E.hmr.2.2.2.1
      ⟨A.member dl ll, hfiti'.mp hfit, hszA⟩ (by have hnl := nodeLimit_large; simp; omega)
    change plan.typing.least_in (some sh.members) rp _ none rm.expr = ok o at call
    simp only [uncurry,hfit,↓reduceIte,SC.directReports,
      plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.infer,call,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch]
    cases o with
    | none =>
      have hHasNot : ¬ Typed.Has P ⟨dl, []⟩ m.expr := hnone.mp (by simp [core.option.Option.is_none])
      · dsimp only
        unfold plan.typing_reasons.push_no_type
        obtain ⟨found, hfound1, Ls, hforall, hLs1, hLs2, hLs3, hLs4, hLs5⟩ :=
          hNT rp ra P A d rm.expr dl m.expr (A.member dl ll) E.hin sh.members indexes.members E.hd hdl
            E.hmr.2.2.2.1 (hfiti'.mp hfit) hszA hHasNot
        simp only [uncurry,hfound1,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
        have hroomL : out.val.length + Ls.length < Usize.max := by
          have : Ls.length ≤ nodeLimit := by omega
          omega
        obtain ⟨out',call,new,hnew,hrep⟩ := push_no_type_loop_spec sp found Ls hforall out hroomL
        rw [SC.delivered_ok.mp call]
        simp only [bind_ok,uncurry,SC.delivered_value]
        apply Spec'.of_ok
        have hflag : ∀ q ∈ Ls, q.2 = true ↔ TyF P A (.member dl ll) (.noType q.1) := by
          intro q hq
          obtain ⟨-, hq2⟩ := hLs1 q hq
          rw [hq2]
          constructor
          · intro h; exact ⟨D, m, E.hD, E.hmem, h⟩
          · rintro ⟨D', m', h1, h2, h3⟩
            rw [E.hD] at h1; cases h1
            rw [E.hmem] at h2; cases h2
            exact h3
        refine ⟨new, hnew, (noTypeRep_tyAre (fun a b h => .inr ⟨rfl, .inr ⟨rfl, .inl h⟩⟩) sp _ new Ls hrep hLs3 hflag).congr (fun c => ?_), ?_⟩
        · constructor
          · rintro ⟨q, hq, rfl⟩
            refine ⟨Or.inr ⟨q.1, rfl⟩, (tyq_member E.hD E.hmem _).mpr ⟨(hLs1 q hq).1,
              fun _ => hroot hfit⟩⟩
          · rintro ⟨hc, hqq⟩
            have hq' := (tyq_member E.hD E.hmem c).mp hqq
            rcases hc with rfl | ⟨ns, rfl⟩
            · exact absurd hq'.1.1 hHasNot
            · obtain ⟨q, hq, rfl⟩ := hLs2 ns hq'.1
              exact ⟨q, hq, rfl⟩
        · have := hrep.length_eq
          have : new.length ≤ nodeLimit := by omega
          omega
    | some t =>
      obtain ⟨T, hTr, hLeast⟩ := hsome t rfl
      obtain ⟨b1, hb1, hb1i⟩ := check_type_proof tyDec_tmNeeds.types d t rm.ty
        E.hin E.hd hTr E.hmr.2.1
      dsimp only
      rw [hb1]
      simp only [Std.bind_ok]
      have hcheck : Typing.check P dl T m.ty ↔ Typed P ⟨dl, []⟩ m.expr m.ty :=
        (Typing.typed_iff_check hwf0 hLeast).symm
      by_cases hb : b1 = true
      · simp only [hb, SC.delivered_value, ↓reduceIte]
        refine Spec'.of_ok ⟨[], by simp, (TyAre.nil sp _).congr (fun c => ?_), by simp⟩
        constructor
        · intro h; exact h.elim
        · rintro ⟨hc, hq⟩
          have hq' := (tyq_member E.hD E.hmem c).mp hq
          rcases hc with rfl | ⟨ns, rfl⟩
          · exact hq'.1.2 (hcheck.mp (hb1i.mp hb))
          · exact (hq'.1.1 ⟨T, hLeast.1⟩).elim
      · obtain ⟨wf, hwf, hwfi⟩ := tyWf_proof rp ra P A d rm.ty dl m.ty E.hin E.hd E.hmr.2.1
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rw [hwf]
        simp only [Std.bind_ok, plan.typing_reasons.report, plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.report, Std.bind_assoc,uncurry, SC.delivered_bind, SC.delivered_value,Std.bind_pure]
        have hroom1 : out.val.length < Usize.max := by omega
        refine Spec'.mono (Spec'.push out (⟨sp, plan.reports.Rejection.Typing,
          plan.reports.Reason.DeclaredTypeMismatch, decide (¬ wf = true)⟩ : plan.reports.Report) hroom1) ?_
        intro out' hv
        have hf : (decide ¬wf = true) = true ↔ TyF P A (.member dl ll) .declaredTypeMismatch := by
          simp only [decide_eq_true_eq]
          rw [hwfi.not.symm.symm]
          constructor
          · intro h; exact ⟨D, m, E.hD, E.hmem, h⟩
          · rintro ⟨D', m', h1, h2, h3⟩
            rw [E.hD] at h1; cases h1
            rw [E.hmem] at h2; cases h2
            exact h3
        refine ⟨_, hv, (TyAre.single sp _ (⟨sp, plan.reports.Rejection.Typing,
          plan.reports.Reason.DeclaredTypeMismatch, decide (¬ wf = true)⟩ : plan.reports.Report)
          .declaredTypeMismatch rfl rfl trivial hf).congr
          (fun c => ?_), by simp⟩
        constructor
        · rintro rfl
          refine ⟨Or.inl rfl, (tyq_member E.hD E.hmem _).mpr ⟨⟨⟨T, hLeast.1⟩, ?_⟩,
            fun _ => hroot hfit⟩⟩
          intro h
          exact hb (hb1i.mpr (hcheck.mpr h))
        · rintro ⟨hc, hq⟩
          have hq' := (tyq_member E.hD E.hmem c).mp hq
          rcases hc with rfl | ⟨ns, rfl⟩
          · rfl
          · exact (hq'.1.1 ⟨T, hLeast.1⟩).elim
  · have hfF : fit = false := Bool.eq_false_iff.mpr hfit
    simp only [uncurry, hfF, Bool.false_eq_true, ↓reduceIte,SC.delivered_value]
    refine Spec'.of_ok ⟨[], by simp, (TyAre.nil sp _).congr (fun c => ?_), by simp⟩
    constructor
    · intro h; exact h.elim
    · rintro ⟨hc, hq⟩
      have hq' := (tyq_member E.hD E.hmem c).mp hq
      exact hfit (hfiti'.mpr (hq'.2 (hwalks c hc) _ _ E.hD E.hmem))

end Lemma.Link
