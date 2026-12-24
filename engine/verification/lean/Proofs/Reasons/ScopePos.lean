module
public import Proofs.Reasons.ScopeFollow
public import Proofs.Reasons.ScopeAdd

/-! `position_reasons` of `engine/src/core/plan/scope_reasons.rs`: the reasons of one position of the walk
of the evidence. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.SC

open Classical

/-- The reasons that `position_reasons` finds at a position of the walk of the evidence: the node
`x` with its evidence and whether it is in a body, at the path `ns`; `fit` says that the evidence of
the spot fits its expression `e0` of the definition `dl`. -/
def PosN (P : Program) (dl : Nat) (e0 : Expr) (fit : Bool) (it : Nd × List Nat) (c : Reason) :
    Prop :=
  match it with
  | ((x, xa, b), ns) =>
    (fit = false ∧ c = .annotationShape ns ∧
      Walk.Innermost Expr.AnnStep (fun _ n => Ann.Fits n.2 n.1) b (x, xa)) ∨
    (fit = true ∧ c = .unknownDefinition ns ∧
      ∃ f m args, x = .apply f m args ∧ ¬ f < P.definitions.length) ∨
    (fit = true ∧ ∃ Γ x', nameFollow P ns ⟨dl, []⟩ e0 = some (Γ, x') ∧
      ((c = .unresolvedName ns ∧ ¬ P.NameOk Γ x ∧ ∀ f m args, x ≠ .apply f m args) ∨
       (c = .duplicateArgument ns ∧ ∃ f m args, x = .apply f m args ∧
          ¬ (args.map Prod.fst).Nodup) ∨
       (c = .argumentNotGiven ns ∧ ∃ f m args, x = .apply f m args ∧
          ¬ ∀ a ∈ args, ((P.definitions[f]?).bind (·.member a.1)).any (·.expr.IsGiven))))

/-- The reason `ApplicationOpen` at a position of the walk of the evidence (`expression_reasons`
adds it after `position_reasons`). -/
def PosO (P : Program) (A : Annotations) (it : Nd × List Nat) (c : Reason) : Prop :=
  match it with
  | ((x, _, b), ns) =>
    b = true ∧ c = .applicationOpen ns ∧ ∃ f m args, x = .apply f m args ∧ ¬ P.ClosedBelow A f args

/-- The reasons that hold at a position of the walk of the evidence. -/
def PosQ (P : Program) (A : Annotations) (dl : Nat) (e0 : Expr) (fit : Bool) (it : Nd × List Nat)
    (c : Reason) : Prop :=
  PosN P dl e0 fit it c ∨ PosO P A it c

/-- The reasons of a position are at its path, and an open application is the last of them. -/
theorem posN_slot {P : Program} {dl : Nat} {e0 : Expr} {fit : Bool} {it : Nd × List Nat} {c : Reason}
    (h : PosN P dl e0 fit it c) : c.slot.1 = 0 ∧ c.slot.2.1 = it.2 ∧ c.slot.2.2 < 5 := by
  obtain ⟨⟨x,xa,b⟩,ns⟩ := it
  rcases h with ⟨-,rfl,-⟩ | ⟨-,rfl,-⟩ | ⟨-,Γ,x',-,⟨rfl,-⟩ | ⟨rfl,-⟩ | ⟨rfl,-⟩⟩ <;>
    exact ⟨rfl,rfl,by simp [Reason.slot]⟩

theorem posQ_slot {P : Program} {A : Annotations} {dl : Nat} {e0 : Expr} {fit : Bool}
    {it : Nd × List Nat} {c : Reason} (h : PosQ P A dl e0 fit it c) :
    c.slot.1 = 0 ∧ c.slot.2.1 = it.2 := by
  rcases h with h | h
  · exact ⟨(posN_slot h).1,(posN_slot h).2.1⟩
  · obtain ⟨⟨x,xa,b⟩,ns⟩ := it
    obtain ⟨-,rfl,-⟩ := h
    exact ⟨rfl,rfl⟩

variable {R : Reason → Reason → Prop}

theorem misfit_gate {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hin : PlanInputs rp ra P A) (fit : Bool) (x : Expr) (xa : Ann) (b : Bool)
    (hHEx : P.HasExpr x) (pos : plan.scope_reasons.AnnPos)
    (path : List Nat) (rep : PosRep rp ra pos ((x,xa,b),path))
    (marked : fit = false → Marked pos (x,xa,b)) :
    (if fit = true then ok false else plan.scope_reasons.innermost_misfit rp ra pos) ⦃ b1 =>
      b1 = true ↔ (fit = false ∧
        Walk.Innermost Expr.AnnStep (fun _ n => Ann.Fits n.2 n.1) b (x, xa)) ⦄ := by
  cases fit
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine spec_mono (innermost_misfit_spec hin (x, xa, b) hHEx pos path rep (marked rfl)) ?_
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

theorem open_gate {rp : ir.program.Program} {P : Program} {A : Annotations} (hP : ProgramRep rp P)
    (sh : plan.Shared) (hS : SealedRep sh.facts.sealed.val P A) (inb : Bool)
    {i : Nat} {x : Expr} {n : ir.program.Node} (hE : ExprRep rp.exprs.nodes.val i x)
    (hn : rp.exprs.nodes.val[i]? = some n) :
    (if inb = true then do
      let b ← plan.scope_reasons.open_application rp (alloc.vec.Vec.deref sh.facts.sealed) n
      ok (sh.facts, b)
    else ok (sh.facts, false)) ⦃ r =>
      r.1 = sh.facts ∧ (r.2 = true ↔
        (inb = true ∧ ∃ f m args, x = .apply f m args ∧ ¬ P.ClosedBelow A f args)) ⦄ := by
  cases inb
  · simp
  · simp only [↓reduceIte, true_and]
    step with open_application_spec hP (alloc.vec.Vec.deref sh.facts.sealed)
      (by simpa using hS) hE hn as ⟨b, hb⟩
    exact hb

theorem position_reasons_spec (hL : Decide.leastType)
    {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A)
    {members : eval.table.KeyTable} (hidx : KeyTableRep members (onTwo (memberAt rp))) (e0 : Expr) (a0 : Ann) (hHE : P.HasExpr e0) (fit : Bool)
    (hfit : fit = true → Ann.Fits a0 e0) (hsz : Ann.size a0 < nodeLimit) (d expr : Usize)
    (dl : Nat) (hd : NatRep d dl) (hE : ExprRep rp.exprs.nodes.val expr.val e0)
    (pos : plan.scope_reasons.AnnPos) (it : Nd × List Nat) (hpos : PosRep rp ra pos it)
    (marked : fit = false → Marked pos it.1)
    (hmem : follow kidsB it.2 (e0, a0, false) = some it.1) (hnl : it.2.length < nodeLimit)
    (spot : plan.reports.Spot) (start : Usize) (out : alloc.vec.Vec plan.reports.Report)
    (out0 new0 : List plan.reports.Report) (hout : out.val = out0 ++ new0)
    (hs : start.val = out0.length) (Q0 : Reason → Prop) (hnew0 : ScAre R spot new0 Q0)
    (hroom : out0.length + new0.length + 6 ≤ Usize.max)
    (hord : ∀ y c, PosN P dl e0 fit it y → ¬ Q0 y →
      (Q0 c ∨ (PosN P dl e0 fit it c ∧ c.slot.2.2 < y.slot.2.2)) → R c y) :
    plan.scope_reasons.position_reasons directReports members rp ra (d, expr, fit) (spot, start) pos ((),out) ⦃ r =>
      ∃ out', r = (.Ok out',()) ∧
      ∃ new, out'.val = out0 ++ new ∧ new.length ≤ new0.length + 5 ∧
        ScAre R spot new (fun c => Q0 c ∨ PosN P dl e0 fit it c) ⦄ := by
  unfold plan.scope_reasons.position_reasons
  obtain ⟨⟨x, xa, b⟩, ns⟩ := it
  have whole := hpos
  obtain ⟨hpE, hpA, hpb, hpp⟩ := hpos
  simp only at hpE hpA hpb hpp hmem
  have hsubx : x.Sub e0 := follow_sub _ _ _ hmem
  have hHEx : P.HasExpr x := hasExpr_of_sub hHE hsubx
  obtain ⟨n, hn⟩ := Lemma.Link.ExprRep.node hpE
  simp only [alloc.vec.Vec.index_slice_index]
  rw [vec_idx pos.expr hn]
  simp only [bind_ok]
  have hP := hin.1
  have hlen0 : out.val.length = out0.length + new0.length := by rw [hout]; simp
  step with misfit_gate hin fit x xa b hHEx pos _ whole marked as ⟨b1, hb1⟩
  have p1 : b1 = true → PosN P dl e0 fit ((x,xa,b),ns) (.annotationShape ns) :=
    fun h => .inl ⟨(hb1.mp h).1,rfl,(hb1.mp h).2⟩
  obtain ⟨_,call,out1,rfl,new1, hout1, hl1, hS1⟩ := Lemma.Proofs.spec_imp_exists
    (add_spec out spot start b1 .AnnotationShape pos.path (.AnnotationShape pos.path) rfl
    (Reason.annotationShape ns) hpp (by simp [IsPathReason]) out0 new0 hout hs Q0 hnew0
    (fun _ _ => by omega) (fun h fresh c hc => hord _ c (p1 h) fresh (.inl hc)))
  rw [call]
  simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  step with unknown_gate hP fit hpE hn as ⟨b2, hb2⟩
  have p2 : b2 = true → PosN P dl e0 fit ((x,xa,b),ns) (.unknownDefinition ns) :=
    fun h => .inr (.inl ⟨(hb2.mp h).1,rfl,(hb2.mp h).2⟩)
  obtain ⟨_,call,out2,rfl,new2, hout2, hl2, hS2⟩ := Lemma.Proofs.spec_imp_exists
    (add_spec out1 spot start b2 .UnknownDefinition pos.path (.UnknownDefinition pos.path) rfl
    (Reason.unknownDefinition ns) hpp (by simp [IsPathReason]) out0 new1 hout1 hs _ hS1
    (fun _ _ => by rw [hout1]; simp; omega) (fun h fresh c hc => hord _ c (p2 h) (fun q => fresh (.inl q)) (by
      rcases hc with q | ⟨h1,rfl⟩
      · exact .inl q
      · exact .inr ⟨p1 h1,by simp [Reason.slot]⟩)))
  rw [call]
  simp only [bind_ok,uncurry]
  cases fit
  · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    refine ⟨out2, rfl, new2, hout2, by omega, hS2.congr (fun c => ?_)⟩
    simp only [PosN]
    constructor
    · rintro ((h | ⟨h1, rfl⟩) | ⟨h2, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨trivial, rfl, (hb1.mp h1).2⟩)
      · exact absurd (hb2.mp h2).1 (by simp)
    · rintro (h | ⟨-, rfl, hin'⟩ | ⟨hfalse, -⟩ | ⟨hfalse, -⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨hb1.mpr ⟨rfl, hin'⟩, rfl⟩)
      · exact absurd hfalse (by simp)
      · exact absurd hfalse (by simp)
  · simp only [↓reduceIte]
    have hfit0 : Ann.Fits a0 e0 := hfit rfl
    have hpp' : List.Forall₂ NatRep (alloc.vec.Vec.deref pos.path).val ns := by
      simpa [IndexPathRep, alloc.vec.Vec.deref] using hpp
    have hdec : ((alloc.vec.Vec.deref pos.path).val = pos.path.val) := Lemma.Proofs.deref_val _
    step with scope_at_spec hL hidx hin e0 hHE a0 d dl hd expr hE ns (alloc.vec.Vec.deref pos.path)
      hpp' hfit0 hsz hnl _ hmem as ⟨result,o,returned,ho⟩
    simp only [returned,bind_ok]
    cases o with
    | none =>
      simp only [spec_ok]
      refine ⟨out2, rfl, new2, hout2, by omega, hS2.congr (fun c => ?_)⟩
      simp only [PosN]
      have ho' : nameFollow P ns ⟨dl, []⟩ e0 = none := ho
      constructor
      · rintro ((h | ⟨h1, rfl⟩) | ⟨h2, rfl⟩)
        · exact Or.inl h
        · exact absurd (hb1.mp h1).1 (by simp)
        · obtain ⟨-, ex⟩ := hb2.mp h2
          exact Or.inr (Or.inr (Or.inl ⟨trivial, rfl, ex⟩))
      · rintro (h | ⟨hfalse, -⟩ | ⟨-, rfl, ex⟩ | ⟨-, Γ', x'', hnf', -⟩)
        · exact Or.inl (Or.inl h)
        · exact absurd hfalse (by simp)
        · exact Or.inr ⟨hb2.mpr ⟨rfl, ex⟩, rfl⟩
        · rw [hnf'] at ho'; simp at ho'
    | some scope =>
      obtain ⟨Γ, x', hnf, hrep, hwf, hbl⟩ := ho
      have hx' : x' = x := by
        obtain ⟨xa', b', hf'⟩ := nameFollow_follow P ns _ e0 Γ x' hfit0 false hnf
        rw [hmem] at hf'
        simp only [Option.some.injEq, Prod.mk.injEq] at hf'
        exact hf'.1.symm
      subst hx'
      have hnl' : ns.length < nodeLimit := hnl
      have env : scopeA_Env rp ra P A scope Γ := ⟨hin, hwf, hrep, by have hnr := nodeLimit_room; have hnl := nodeLimit_large; omega⟩
      have hsfit := fitE_of_follow hfit0 hsz hmem
      obtain ⟨b4,checked,hb4⟩ := unresolved_name_spec hidx env hpE hn hsfit
      simp only [checked.1,uncurry,bind_ok]
      have p4 : b4 = true → PosN P dl e0 true ((x',xa,b),ns) (.unresolvedName ns) :=
        fun h => .inr (.inr ⟨rfl,Γ,x',hnf,.inl ⟨rfl,(hb4.mp h).1,(hb4.mp h).2⟩⟩)
      obtain ⟨_,call,out4,rfl,new4, hout4, hl4, hS4⟩ := Lemma.Proofs.spec_imp_exists
        (add_spec out2 spot start b4 .UnresolvedName pos.path (.UnresolvedName pos.path) rfl
        (Reason.unresolvedName ns) hpp (by simp [IsPathReason]) out0 new2 hout2 hs _ hS2
        (fun _ _ => by rw [hout2]; simp; omega) (fun h fresh c hc => hord _ c (p4 h) (fun q => fresh (.inl (.inl q))) (by
          rcases hc with (q | ⟨h1,rfl⟩) | ⟨h2,rfl⟩
          · exact .inl q
          · exact .inr ⟨p1 h1,by simp [Reason.slot]⟩
          · exact .inr ⟨p2 h2,by simp [Reason.slot]⟩)))
      rw [call]
      simp only [bind_ok,uncurry]
      step with duplicate_arguments_spec hpE hn as ⟨b5, hb5⟩
      have p5 : b5 = true → PosN P dl e0 true ((x',xa,b),ns) (.duplicateArgument ns) :=
        fun h => .inr (.inr ⟨rfl,Γ,x',hnf,.inr (.inl ⟨rfl,hb5.mp h⟩)⟩)
      obtain ⟨_,call,out5,rfl,new5, hout5, hl5, hS5⟩ := Lemma.Proofs.spec_imp_exists
        (add_spec out4 spot start b5 .DuplicateArgument pos.path (.DuplicateArgument pos.path) rfl
        (Reason.duplicateArgument ns) hpp (by simp [IsPathReason]) out0 new4 hout4 hs _ hS4
        (fun _ _ => by rw [hout4]; simp; omega) (fun h fresh c hc => hord _ c (p5 h) (fun q => fresh (.inl (.inl (.inl q)))) (by
          rcases hc with ((q | ⟨h1,rfl⟩) | ⟨h2,rfl⟩) | ⟨h4,rfl⟩
          · exact .inl q
          · exact .inr ⟨p1 h1,by simp [Reason.slot]⟩
          · exact .inr ⟨p2 h2,by simp [Reason.slot]⟩
          · exact .inr ⟨p4 h4,by simp [Reason.slot]⟩)))
      rw [call]
      simp only [bind_ok,uncurry]
      step with ungiven_arguments_spec hP hidx hpE hn as ⟨b6, hb6⟩
      have p6 : b6 = true → PosN P dl e0 true ((x',xa,b),ns) (.argumentNotGiven ns) :=
        fun h => .inr (.inr ⟨rfl,Γ,x',hnf,.inr (.inr ⟨rfl,hb6.mp h⟩)⟩)
      obtain ⟨_,call,out6,rfl,new6, hout6, hl6, hS6⟩ := Lemma.Proofs.spec_imp_exists
        (add_spec out5 spot start b6 .ArgumentNotGiven pos.path (.ArgumentNotGiven pos.path) rfl
        (Reason.argumentNotGiven ns) hpp (by simp [IsPathReason]) out0 new5 hout5 hs _ hS5
        (fun _ _ => by rw [hout5]; simp; omega) (fun h fresh c hc => hord _ c (p6 h) (fun q => fresh (.inl (.inl (.inl (.inl q))))) (by
          rcases hc with (((q | ⟨h1,rfl⟩) | ⟨h2,rfl⟩) | ⟨h4,rfl⟩) | ⟨h5,rfl⟩
          · exact .inl q
          · exact .inr ⟨p1 h1,by simp [Reason.slot]⟩
          · exact .inr ⟨p2 h2,by simp [Reason.slot]⟩
          · exact .inr ⟨p4 h4,by simp [Reason.slot]⟩
          · exact .inr ⟨p5 h5,by simp [Reason.slot]⟩)))
      rw [call]
      simp only [bind_ok,uncurry,spec_ok]
      refine ⟨out6, rfl, new6, hout6, by omega, hS6.congr (fun c => ?_)⟩
      simp only [PosN]
      constructor
      · rintro (((((h | ⟨h1, rfl⟩) | ⟨h2, rfl⟩) | ⟨h4, rfl⟩) | ⟨h5, rfl⟩) | ⟨h6, rfl⟩)
        · exact Or.inl h
        · exact absurd (hb1.mp h1).1 (by simp)
        · obtain ⟨-, ex⟩ := hb2.mp h2
          exact Or.inr (Or.inr (Or.inl ⟨trivial, rfl, ex⟩))
        · obtain ⟨hno, hall⟩ := hb4.mp h4
          exact Or.inr (Or.inr (Or.inr ⟨trivial, Γ, x', hnf, Or.inl ⟨rfl, hno, hall⟩⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨trivial, Γ, x', hnf, Or.inr (Or.inl ⟨rfl, hb5.mp h5⟩)⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨trivial, Γ, x', hnf, Or.inr (Or.inr ⟨rfl, hb6.mp h6⟩)⟩))
      · rintro (h | ⟨hfalse, -⟩ | ⟨-, rfl, ex⟩ | ⟨-, Γ', x'', hnf', hcase⟩)
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
        · exact absurd hfalse (by simp)
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hb2.mpr ⟨rfl, ex⟩, rfl⟩)))
        · rw [hnf] at hnf'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hnf')
          rcases hcase with ⟨rfl, hno, hall⟩ | ⟨rfl, ex⟩ | ⟨rfl, ex⟩
          · exact Or.inl (Or.inl (Or.inr ⟨hb4.mpr ⟨hno, hall⟩, rfl⟩))
          · exact Or.inl (Or.inr ⟨hb5.mpr ex, rfl⟩)
          · exact Or.inr ⟨hb6.mpr ex, rfl⟩

end Lemma.Link.SC
