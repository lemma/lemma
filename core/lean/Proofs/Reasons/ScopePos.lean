module
public import Proofs.Reasons.ScopeFollow
public import Proofs.Reasons.ScopeAdd

/-! `position_reasons` of `core/src/plan/scope_reasons.rs`: the reasons of one position of the walk
of the evidence. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.SC

open Classical

/-- The reasons that hold at a position of the walk of the evidence: the node `x` with its evidence
and whether it is in a body, at the path `ns`; `fit` says that the evidence of the spot fits its
expression `e0` of the definition `dl`. -/
def PosQ (P : Program) (dl : Nat) (e0 : Expr) (fit : Bool) (it : Nd × List Nat) (c : Reason) :
    Prop :=
  match it with
  | ((x, xa, b), ns) =>
    (fit = false ∧ c = .annotationShape ns ∧
      Walk.Innermost Expr.AnnStep (fun _ n => Ann.Fits n.2 n.1) b (x, xa)) ∨
    (fit = true ∧ c = .unknownDefinition ns ∧
      ∃ f m args, x = .apply f m args ∧ ¬ f < P.definitions.length) ∨
    (b = true ∧ c = .applicationOpen ns ∧ ∃ f m args, x = .apply f m args ∧ ¬ P.Closed f args) ∨
    (fit = true ∧ ∃ Γ x', nameFollow P ns ⟨dl, []⟩ e0 = some (Γ, x') ∧
      ((c = .unresolvedName ns ∧ ¬ P.NameOk Γ x ∧ ∀ f m args, x ≠ .apply f m args) ∨
       (c = .duplicateArgument ns ∧ ∃ f m args, x = .apply f m args ∧
          ¬ (args.map Prod.fst).Nodup) ∨
       (c = .argumentNotGiven ns ∧ ∃ f m args, x = .apply f m args ∧
          ¬ ∀ a ∈ args, ((P.definitions[f]?).bind (·.member a.1)).any (·.expr.IsGiven))))

theorem path_vec_spec (path : alloc.vec.Vec Usize) (ns : List Nat) (hp : IndexPathRep path ns) :
    alloc.slice.Slice.to_vec core.clone.CloneUsize (alloc.vec.Vec.deref path) ⦃ v =>
      IndexPathRep v ns ⦄ := by
  refine spec_mono (to_vec_usize_spec (alloc.vec.Vec.deref path)) ?_
  intro v hv
  unfold IndexPathRep
  rw [hv]
  simpa [IndexPathRep, alloc.vec.Vec.deref] using hp


theorem misfit_gate {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hin : PlanInputs rp ra P A) (fit : Bool) (x : Expr) (xa : Ann) (b : Bool)
    (hHEx : P.HasExpr x) (pos : plan.scope_reasons.AnnPos)
    (hpE : ExprRep rp.exprs.nodes.val pos.expr.val x) (hpA : AnnRefRep ra pos.ann xa)
    (hpb : pos.in_body = b) :
    (if fit = true then ok false else plan.scope_reasons.innermost_misfit rp ra pos) ⦃ b1 =>
      b1 = true ↔ (fit = false ∧
        Walk.Innermost Expr.AnnStep (fun _ n => Ann.Fits n.2 n.1) b (x, xa)) ⦄ := by
  cases fit
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine spec_mono (innermost_misfit_spec hin (x, xa, b) hHEx pos hpE hpA hpb) ?_
    intro r hr
    rw [hr]
    simp
  · simp only [↓reduceIte, spec_ok]
    simp

theorem unknown_gate {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P) (fit : Bool)
    {i : Nat} {x : Expr} {n : ir.program.Node} (hE : ExprRep rp.exprs.nodes.val i x)
    (hn : rp.exprs.nodes.val[i]? = some n) :
    (if fit = true then plan.scope_reasons.unknown_application rp n else ok false) ⦃ b1 =>
      b1 = true ↔ (fit = true ∧ ∃ f m args, x = .apply f m args ∧
        ¬ f < P.definitions.length) ⦄ := by
  cases fit
  · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    simp
  · simp only [↓reduceIte, true_and]
    exact unknown_application_spec hP hE hn

theorem open_gate {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P) (inb : Bool)
    {i : Nat} {x : Expr} {n : ir.program.Node} (hE : ExprRep rp.exprs.nodes.val i x)
    (hn : rp.exprs.nodes.val[i]? = some n) :
    (if inb = true then plan.scope_reasons.open_application rp n else ok false) ⦃ b1 =>
      b1 = true ↔ (inb = true ∧ ∃ f m args, x = .apply f m args ∧ ¬ P.Closed f args) ⦄ := by
  cases inb
  · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    simp
  · simp only [↓reduceIte, true_and]
    exact open_application_spec hP hE hn

theorem position_reasons_spec (hL : Decide.leastType) (hCT : TypesCloneTy)
    {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (e0 : Expr) (a0 : Ann) (hHE : P.HasExpr e0) (fit : Bool)
    (hfit : fit = true → Ann.Fits a0 e0) (hsz : Ann.size a0 < nameLimit) (d expr : Usize)
    (dl : Nat) (hd : NatRep d dl) (hE : ExprRep rp.exprs.nodes.val expr.val e0)
    (pos : plan.scope_reasons.AnnPos) (it : Nd × List Nat) (hpos : PosRep rp ra pos it)
    (hmem : follow kidsB it.2 (e0, a0, false) = some it.1) (hnl : it.2.length < nameLimit)
    (spot : plan.reports.Spot) (start : Usize) (out : alloc.vec.Vec plan.reports.Report)
    (out0 new0 : List plan.reports.Report) (hout : out.val = out0 ++ new0)
    (hs : start.val = out0.length) (Q0 : Reason → Prop) (hnew0 : ScAre spot new0 Q0)
    (hroom : out0.length + new0.length + 6 ≤ Usize.max) :
    plan.scope_reasons.position_reasons rp ra (d, expr) (spot, start) fit pos out ⦃ out' =>
      ∃ new, out'.val = out0 ++ new ∧ new.length ≤ new0.length + 6 ∧
        ScAre spot new (fun c => Q0 c ∨ PosQ P dl e0 fit it c) ⦄ := by
  unfold plan.scope_reasons.position_reasons
  obtain ⟨⟨x, xa, b⟩, ns⟩ := it
  obtain ⟨hpE, hpA, hpb, hpp⟩ := hpos
  simp only at hpE hpA hpb hpp hmem
  have hsubx : x.Sub e0 := follow_sub _ _ _ hmem
  have hHEx : P.HasExpr x := hasExpr_of_sub hHE hsubx
  obtain ⟨n, hn⟩ := occ_exprrep_node hpE
  simp only [alloc.vec.Vec.index_slice_index]
  rw [vec_idx pos.expr hn]
  simp only [bind_ok]
  have hP := hin.1
  have hlen0 : out.val.length = out0.length + new0.length := by rw [hout]; simp
  step with misfit_gate hin fit x xa b hHEx pos hpE hpA hpb as ⟨b1, hb1⟩
  step with path_vec_spec pos.path ns hpp as ⟨v1, hv1⟩
  step with add_spec out spot start b1 (plan.reports.Reason.AnnotationShape v1)
    (Reason.annotationShape ns) hv1 (by simp [IsPathReason]) out0 new0 hout hs Q0 hnew0
    (fun _ _ => by omega) as ⟨out1, new1, hout1, hl1, hS1⟩
  step with unknown_gate hP fit hpE hn as ⟨b2, hb2⟩
  step with path_vec_spec pos.path ns hpp as ⟨v2, hv2⟩
  step with add_spec out1 spot start b2 (plan.reports.Reason.UnknownDefinition v2)
    (Reason.unknownDefinition ns) hv2 (by simp [IsPathReason]) out0 new1 hout1 hs _ hS1
    (fun _ _ => by rw [hout1]; simp; omega) as ⟨out2, new2, hout2, hl2, hS2⟩
  step with open_gate hP pos.in_body hpE hn as ⟨b3, hb3⟩
  step with path_vec_spec pos.path ns hpp as ⟨v3, hv3⟩
  step with add_spec out2 spot start b3 (plan.reports.Reason.ApplicationOpen v3)
    (Reason.applicationOpen ns) hv3 (by simp [IsPathReason]) out0 new2 hout2 hs _ hS2
    (fun _ _ => by rw [hout2]; simp; omega) as ⟨out3, new3, hout3, hl3, hS3⟩
  cases fit
  · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    refine ⟨new3, hout3, by omega, hS3.congr (fun c => ?_)⟩
    simp only [PosQ]
    constructor
    · rintro (((h | ⟨h1, rfl⟩) | ⟨h2, rfl⟩) | ⟨h3, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨trivial, rfl, (hb1.mp h1).2⟩)
      · exact absurd (hb2.mp h2).1 (by simp)
      · obtain ⟨hib, ex⟩ := hb3.mp h3
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [← hpb]; exact hib, rfl, ex⟩)))
    · rintro (h | ⟨-, rfl, hin'⟩ | ⟨hfalse, -⟩ | ⟨hbb, rfl, ex⟩ | ⟨hfalse, -⟩)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr ⟨hb1.mpr ⟨rfl, hin'⟩, rfl⟩))
      · exact absurd hfalse (by simp)
      · exact Or.inr ⟨hb3.mpr ⟨by rw [hpb]; exact hbb, ex⟩, rfl⟩
      · exact absurd hfalse (by simp)
  · simp only [↓reduceIte]
    have hfit0 : Ann.Fits a0 e0 := hfit rfl
    have hpp' : List.Forall₂ NatRep (alloc.vec.Vec.deref pos.path).val ns := by
      simpa [IndexPathRep, alloc.vec.Vec.deref] using hpp
    have hdec : ((alloc.vec.Vec.deref pos.path).val = pos.path.val) := scopeA_deref_val _
    step with scope_at_spec hL hCT hin e0 hHE a0 d dl hd expr hE ns (alloc.vec.Vec.deref pos.path)
      hpp' hfit0 hsz hnl _ hmem as ⟨o, ho⟩
    cases o with
    | none =>
      simp only [spec_ok]
      refine ⟨new3, hout3, by omega, hS3.congr (fun c => ?_)⟩
      simp only [PosQ]
      have ho' : nameFollow P ns ⟨dl, []⟩ e0 = none := ho
      constructor
      · rintro (((h | ⟨h1, rfl⟩) | ⟨h2, rfl⟩) | ⟨h3, rfl⟩)
        · exact Or.inl h
        · exact absurd (hb1.mp h1).1 (by simp)
        · obtain ⟨-, ex⟩ := hb2.mp h2
          exact Or.inr (Or.inr (Or.inl ⟨trivial, rfl, ex⟩))
        · obtain ⟨hib, ex⟩ := hb3.mp h3
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [← hpb]; exact hib, rfl, ex⟩)))
      · rintro (h | ⟨hfalse, -⟩ | ⟨-, rfl, ex⟩ | ⟨hbb, rfl, ex⟩ | ⟨-, Γ', x'', hnf', -⟩)
        · exact Or.inl (Or.inl (Or.inl h))
        · exact absurd hfalse (by simp)
        · exact Or.inl (Or.inr ⟨hb2.mpr ⟨rfl, ex⟩, rfl⟩)
        · exact Or.inr ⟨hb3.mpr ⟨by rw [hpb]; exact hbb, ex⟩, rfl⟩
        · rw [hnf'] at ho'; simp at ho'
    | some scope =>
      obtain ⟨Γ, x', hnf, hrep, hwf, hbl⟩ := ho
      have hx' : x' = x := by
        obtain ⟨xa', b', hf'⟩ := nameFollow_follow P ns _ e0 Γ x' hfit0 false hnf
        rw [hmem] at hf'
        simp only [Option.some.injEq, Prod.mk.injEq] at hf'
        exact hf'.1.symm
      subst hx'
      have hnl' : ns.length < nameLimit := hnl
      have env : scopeA_Env rp ra P A scope Γ := ⟨hin, hwf, hrep, by unfold nameLimit at hnl' ⊢; omega⟩
      have hsfit := fitE_of_follow hfit0 hsz hmem
      step with unresolved_name_spec hL env hpE hn hsfit as ⟨b4, hb4⟩
      step with path_vec_spec pos.path ns hpp as ⟨v4, hv4⟩
      step with add_spec out3 spot start b4 (plan.reports.Reason.UnresolvedName v4)
        (Reason.unresolvedName ns) hv4 (by simp [IsPathReason]) out0 new3 hout3 hs _ hS3
        (fun _ _ => by rw [hout3]; simp; omega) as ⟨out4, new4, hout4, hl4, hS4⟩
      step with duplicate_arguments_spec hpE hn as ⟨b5, hb5⟩
      step with path_vec_spec pos.path ns hpp as ⟨v5, hv5⟩
      step with add_spec out4 spot start b5 (plan.reports.Reason.DuplicateArgument v5)
        (Reason.duplicateArgument ns) hv5 (by simp [IsPathReason]) out0 new4 hout4 hs _ hS4
        (fun _ _ => by rw [hout4]; simp; omega) as ⟨out5, new5, hout5, hl5, hS5⟩
      step with ungiven_arguments_spec hP hpE hn as ⟨b6, hb6⟩
      step with path_vec_spec pos.path ns hpp as ⟨v6, hv6⟩
      step with add_spec out5 spot start b6 (plan.reports.Reason.ArgumentNotGiven v6)
        (Reason.argumentNotGiven ns) hv6 (by simp [IsPathReason]) out0 new5 hout5 hs _ hS5
        (fun _ _ => by rw [hout5]; simp; omega) as ⟨out6, new6, hout6, hl6, hS6⟩
      refine ⟨new6, hout6, by omega, hS6.congr (fun c => ?_)⟩
      simp only [PosQ]
      constructor
      · rintro ((((((h | ⟨h1, rfl⟩) | ⟨h2, rfl⟩) | ⟨h3, rfl⟩) | ⟨h4, rfl⟩) | ⟨h5, rfl⟩) | ⟨h6, rfl⟩)
        · exact Or.inl h
        · exact absurd (hb1.mp h1).1 (by simp)
        · obtain ⟨-, ex⟩ := hb2.mp h2
          exact Or.inr (Or.inr (Or.inl ⟨trivial, rfl, ex⟩))
        · obtain ⟨hib, ex⟩ := hb3.mp h3
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [← hpb]; exact hib, rfl, ex⟩)))
        · obtain ⟨hno, hall⟩ := hb4.mp h4
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, Γ, x', hnf, Or.inl ⟨rfl, hno, hall⟩⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, Γ, x', hnf, Or.inr (Or.inl ⟨rfl, hb5.mp h5⟩)⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, Γ, x', hnf, Or.inr (Or.inr ⟨rfl, hb6.mp h6⟩)⟩)))
      · rintro (h | ⟨hfalse, -⟩ | ⟨-, rfl, ex⟩ | ⟨hbb, rfl, ex⟩ | ⟨-, Γ', x'', hnf', hcase⟩)
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
        · exact absurd hfalse (by simp)
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hb2.mpr ⟨rfl, ex⟩, rfl⟩))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hb3.mpr ⟨by rw [hpb]; exact hbb, ex⟩, rfl⟩)))
        · rw [hnf] at hnf'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hnf')
          rcases hcase with ⟨rfl, hno, hall⟩ | ⟨rfl, ex⟩ | ⟨rfl, ex⟩
          · exact Or.inl (Or.inl (Or.inr ⟨hb4.mpr ⟨hno, hall⟩, rfl⟩))
          · exact Or.inl (Or.inr ⟨hb5.mpr ex, rfl⟩)
          · exact Or.inr ⟨hb6.mpr ex, rfl⟩

end Lemma.Link.SC
