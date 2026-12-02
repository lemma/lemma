module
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

/-- The reports of `push_no_type` stand for the reasons `noType` of the paths, each once. -/
theorem noTypeRep_tyAre (sp : plan.reports.Spot) (F : Reason → Prop)
    (new : List plan.reports.Report) (Ls : List (List Nat × Bool)) (hrep : NoTypeRep sp new Ls)
    (hnd : (Ls.map Prod.fst).Nodup) (hF : ∀ q ∈ Ls, q.2 = true ↔ F (.noType q.1)) :
    TyAre sp F new (fun c => ∃ q ∈ Ls, c = .noType q.1) := by
  induction hrep with
  | nil => exact (TyAre.nil sp F).congr (fun c => by simp)
  | @cons r q new' Ls' h hrest ih =>
    obtain ⟨hs, hk, ⟨v, hv, hvr⟩, hsec⟩ := h
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hF' : ∀ q' ∈ Ls', q'.2 = true ↔ F (.noType q'.1) := fun q' hq' =>
      hF q' (List.mem_cons_of_mem _ hq')
    have h1 := TyAre.single sp F r (.noType q.1) hs hk (by rw [hv]; exact hvr)
      (hsec.trans (hF q (List.mem_cons_self ..)))
    have h2 := ih hnd.2 hF'
    have h3 := h1.append h2 (by
      rintro c rfl ⟨q', hq', hc⟩
      injection hc with h
      exact hnd.1 (List.mem_map.mpr ⟨q', hq', h.symm⟩))
    refine h3.congr (fun c => ?_)
    simp only [List.mem_cons]
    constructor
    · rintro (h | h)
      · exact ⟨q, Or.inl rfl, h⟩
      · obtain ⟨q', hq', hc⟩ := h; exact ⟨q', Or.inr hq', hc⟩
    · rintro ⟨q', (rfl | hq'), hc⟩
      · exact Or.inl hc
      · exact Or.inr ⟨q', hq', hc⟩

/-- `typed_reasons`. -/
theorem typed_acc (hNT : NoTypeSpec) {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} {L : Limits} {d mi : Usize} {dl ll : Nat} {D : Definition}
    {m : MemberDecl} {rd : ir.program.Definition} {rm : ir.program.Member}
    (E : MemEnv rp ra P A d mi dl ll D m rd rm) (sh : plan.Shared)
    (hsh : TypingShared rp ra P A sh) (sp : plan.reports.Spot)
    (out : alloc.vec.Vec plan.reports.Report) (hroom : out.val.length + nameLimit + 1 < Usize.max) :
    Spec' (plan.typing_reasons.typed_reasons rp ra sh sp d mi out)
      (fun out' => Acc sp (TyF P A L (.member dl ll)) out out'
        (fun c => (c = .declaredTypeMismatch ∨ ∃ ns, c = .noType ns) ∧
          TyQ P A L (.member dl ll) c) (nameLimit + 1)) := by
  have hF : ∀ c : Reason, (∀ ns, c ≠ .noType ns) → c ≠ .declaredTypeMismatch →
      (false = true ↔ TyF P A L (.member dl ll) c) := fun c h1 h2 =>
    ⟨fun h => absurd h (by simp), fun h => absurd h (tyf_member_not h1 h2)⟩
  have hp64 : Platform64 := E.hin.2.2.2.2.1.1
  have hmem := member_of_find E.hmem
  have hHE : P.HasExpr m.expr :=
    ⟨D, List.mem_of_getElem? E.hD, Or.inl ⟨m, hmem.1, Relation.ReflTransGen.refl⟩⟩
  have hlbl : rm.label.val = m.label := E.hmr.1.1
  unfold plan.typing_reasons.typed_reasons
  rw [E.idx_def]
  simp only [Std.bind_ok]
  rw [E.idx_mem]
  simp only [Std.bind_ok]
  obtain ⟨ann, hann1, hann⟩ := spec_imp_exists (SC.member_ann_rep E.hin E.hD hmem.1 d rm.label
    E.hd.1 hlbl)
  rw [hann1]
  simp only [Std.bind_ok]
  obtain ⟨fit, hfitc, hfiti⟩ := Decide.fits_proof rp ra P A rm.expr ann m.expr (A.member dl m.label)
    E.hin hHE E.hmr.2.2.2 hann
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
  have hszA : (A.member dl ll).size < nameLimit := by
    rw [← E.hlab]; exact member_tree_lt E.hin.2.2.2.2.2 E.hD hmem.1
  have hdl : dl < P.definitions.length := (List.getElem?_eq_some_iff.mp E.hD).1
  have hnoRoom : ∀ n : Nat, n ≤ nameLimit → out.val.length + n + 1 < Usize.max := by
    intro n hn; omega
  by_cases hfit : fit = true
  · simp only [hfit, ↓reduceIte]
    refine Spec'.bind (least_type_none E.hin _ _ hwf0 hs0 E.hmr.2.2.2
      ⟨A.member dl ll, hfiti'.mp hfit, hszA⟩ (by unfold nameLimit; simp)) ?_
    rintro o ⟨hnone, hsome⟩
    cases o with
    | none =>
      have hHasNot : ¬ Typed.Has P ⟨dl, []⟩ m.expr := hnone.mp (by simp [core.option.Option.is_none])
      obtain ⟨b1, hb1, hb1i⟩ := spec_imp_exists
        (typing_too_many_spec rp ra P A E.hin.1 sh hsh.occs)
      rw [hb1]
      simp only [Std.bind_ok]
      by_cases hb : b1 = true
      · simp only [hb, ↓reduceIte]
        refine Spec'.of_ok ⟨[], by simp, (TyAre.nil sp _).congr (fun c => ?_), by simp⟩
        constructor
        · intro h; exact h.elim
        · rintro ⟨hc, hq⟩
          have hq' := (tyq_member E.hD E.hmem c).mp hq
          rcases hc with rfl | ⟨ns, rfl⟩
          · exact hHasNot hq'.1.1
          · exact hq'.2.1 trivial (hb1i.mp hb)
      · have hbF : ¬ P.TooManyOccurrences A := fun h => hb (hb1i.mpr h)
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        unfold plan.typing_reasons.push_no_type
        obtain ⟨found, hfound1, Ls, hforall, hLs1, hLs2, hLs3, hLs4, hLs5⟩ :=
          hNT rp ra P A d rm.expr dl m.expr (A.member dl ll) E.hin E.hd hdl
            E.hmr.2.2.2 (hfiti'.mp hfit) hszA hHasNot
        rw [hfound1]
        simp only [Std.bind_ok]
        have hroomL : out.val.length + Ls.length < Usize.max := by
          have : Ls.length ≤ nameLimit := by omega
          omega
        refine Spec'.mono (push_no_type_loop_spec sp found Ls hforall out hroomL) ?_
        rintro out' ⟨new, hnew, hrep⟩
        have hflag : ∀ q ∈ Ls, q.2 = true ↔ TyF P A L (.member dl ll) (.noType q.1) := by
          intro q hq
          obtain ⟨-, hq2⟩ := hLs1 q hq
          rw [hq2]
          constructor
          · intro h; exact ⟨D, m, E.hD, E.hmem, h⟩
          · rintro ⟨D', m', h1, h2, h3⟩
            rw [E.hD] at h1; cases h1
            rw [E.hmem] at h2; cases h2
            exact h3
        refine ⟨new, hnew, (noTypeRep_tyAre sp _ new Ls hrep hLs3 hflag).congr (fun c => ?_), ?_⟩
        · constructor
          · rintro ⟨q, hq, rfl⟩
            refine ⟨Or.inr ⟨q.1, rfl⟩, (tyq_member E.hD E.hmem _).mpr ⟨(hLs1 q hq).1, fun _ => hbF,
              fun _ => hroot hfit⟩⟩
          · rintro ⟨hc, hqq⟩
            have hq' := (tyq_member E.hD E.hmem c).mp hqq
            rcases hc with rfl | ⟨ns, rfl⟩
            · exact absurd hq'.1.1 hHasNot
            · obtain ⟨q, hq, rfl⟩ := hLs2 ns hq'.1
              exact ⟨q, hq, rfl⟩
        · have := hrep.length_eq
          have : new.length ≤ nameLimit := by omega
          omega
    | some t =>
      obtain ⟨T, hTr, hLeast⟩ := hsome t rfl
      obtain ⟨typer, hnew, hdef', -, -, -⟩ := tm_new rp d
      have htyp : NatRep typer.definition dl := by rw [hdef']; exact E.hd
      rw [hnew]
      simp only [Std.bind_ok]
      obtain ⟨b1, hb1, hb1i⟩ := (tyDec_tmNeeds hp64).check rp ra P A typer t rm.ty T m.ty dl E.hin
        htyp hTr E.hmr.2.1
      rw [hb1]
      simp only [Std.bind_ok]
      have hcheck : Typing.check P dl T m.ty ↔ Typed P ⟨dl, []⟩ m.expr m.ty :=
        (Typing.typed_iff_check hwf0 hLeast).symm
      by_cases hb : b1 = true
      · simp only [hb, ↓reduceIte]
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
        simp only [Std.bind_ok, plan.typing_reasons.report]
        have hroom1 : out.val.length < Usize.max := by omega
        refine Spec'.mono (Spec'.push out (⟨sp, plan.reports.Rejection.Typing,
          plan.reports.Reason.DeclaredTypeMismatch, decide (¬ wf = true)⟩ : plan.reports.Report) hroom1) ?_
        intro out' hv
        have hf : (decide ¬wf = true) = true ↔ TyF P A L (.member dl ll) .declaredTypeMismatch := by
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
          refine ⟨Or.inl rfl, (tyq_member E.hD E.hmem _).mpr ⟨⟨⟨T, hLeast.1⟩, ?_⟩, by simp [Reason.InExpression],
            fun _ => hroot hfit⟩⟩
          intro h
          exact hb (hb1i.mpr (hcheck.mpr h))
        · rintro ⟨hc, hq⟩
          have hq' := (tyq_member E.hD E.hmem c).mp hq
          rcases hc with rfl | ⟨ns, rfl⟩
          · rfl
          · exact (hq'.1.1 ⟨T, hLeast.1⟩).elim
  · have hfF : fit = false := Bool.eq_false_iff.mpr hfit
    simp only [hfF, Bool.false_eq_true, ↓reduceIte]
    refine Spec'.of_ok ⟨[], by simp, (TyAre.nil sp _).congr (fun c => ?_), by simp⟩
    constructor
    · intro h; exact h.elim
    · rintro ⟨hc, hq⟩
      have hq' := (tyq_member E.hD E.hmem c).mp hq
      exact hfit (hfiti'.mpr (hq'.2.2 (hwalks c hc) _ _ E.hD E.hmem))

end Lemma.Link
