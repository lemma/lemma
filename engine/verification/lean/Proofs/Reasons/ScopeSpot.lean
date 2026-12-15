module
public import Proofs.Reasons.ScopeSize
public import Proofs.Plan.BoundSum

/-! `scope_failures` of `engine/src/core/plan/scope_reasons.rs`: the reasons of the scope at a spot. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.SC

open Classical

/-- The occurrences of every definition, as the Rust holds them. -/
theorem sh_occs_at' (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (hprog : ProgramRep rp P)
    (occs : alloc.vec.Vec (alloc.vec.Vec plan.occurrences.Occurrence))
    (hocc : List.Forall₂
      (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) occs.val P.definitions.zipIdx) :
    ∀ q, q < rp.definitions.val.length → ∃ v2, occs.val[q]? = some v2 ∧
      List.Forall₂ (OccurrenceRep rp ra) v2.val (occsAt P A q) := by
  intro q hq
  have hpl : rp.definitions.val.length = P.definitions.length := hprog.1.length_eq
  have hq' : q < P.definitions.length := by omega
  obtain ⟨D, hD⟩ : ∃ D, P.definitions[q]? = some D := ⟨P.definitions[q], by simp [hq']⟩
  have hz : P.definitions.zipIdx[q]? = some (D, q) := by simp [hD]
  obtain ⟨v2, hv2, hr⟩ := forall₂_getElem?' hocc hz
  refine ⟨v2, hv2, ?_⟩
  unfold occsAt
  rw [hD]
  exact hr

theorem too_many_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (hprog : ProgramRep rp P) (sh : plan.Shared)
    (hocc : List.Forall₂
      (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) sh.occs.val
      P.definitions.zipIdx) :
    plan.scope_reasons.too_many_occurrences rp sh ⦃ r => r = true ↔ P.TooManyOccurrences A ⦄ := by
  unfold plan.scope_reasons.too_many_occurrences
  have hpl : rp.definitions.val.length = P.definitions.length := hprog.1.length_eq
  have h := RS.counts_spec rp ra (alloc.vec.Vec.deref sh.occs) (occsAt P A) (by
    simpa using sh_occs_at' rp ra P A hprog sh.occs hocc)
  step with h as ⟨expressions, scopes, hex, hsc⟩
  simp only [lift, bind_ok]
  have hcast : ∀ x : Usize, (UScalar.cast .U128 x).val = x.val := cast_usize_u128
  have hL := RS.LARGEST_val
  have hlc : largest < planCap := by unfold largest planCap; omega
  have hex' : expressions.val = min (((P.definitions.zipIdx).map fun p => (p.1.occs A p.2 0).length).sum) planCap := by
    rw [hex, hpl]
    have := RS.sum_zipIdx_occs P A (fun l => l.length)
    unfold RS.tlCount
    rw [this]
  have hsc' : scopes.val = min (((P.definitions.zipIdx).map fun p =>
      ((p.1.occs A p.2 0).filter fun o => o.1.bodyOp?.isSome).length).sum) planCap := by
    rw [hsc, hpl]
    have := RS.sum_zipIdx_occs P A (fun l => (l.filter fun x => x.1.bodyOp?.isSome).length)
    unfold RS.tlBodies
    rw [this]
  have hpo : (expressions > UScalar.cast .U128 plan.bound.LARGEST) ↔
      P.TooLargeFails A .tooManyOccurrences := by
    have : (expressions > UScalar.cast .U128 plan.bound.LARGEST) ↔
        expressions.val > (UScalar.cast .U128 plan.bound.LARGEST).val := Iff.rfl
    rw [this, hex', hcast, hL]
    simp only [Program.TooLargeFails]
    omega
  have hpb : (scopes > UScalar.cast .U128 plan.bound.LARGEST) ↔
      P.TooLargeFails A .tooManyBodyOccurrences := by
    have : (scopes > UScalar.cast .U128 plan.bound.LARGEST) ↔
        scopes.val > (UScalar.cast .U128 plan.bound.LARGEST).val := Iff.rfl
    rw [this, hsc', hcast, hL]
    simp only [Program.TooLargeFails]
    omega
  by_cases hp : expressions > UScalar.cast .U128 plan.bound.LARGEST
  · simp only [hp, ↓reduceIte, spec_ok]
    exact ⟨fun _ => Or.inl (hpo.mp hp), fun _ => trivial⟩
  · simp only [hp, ↓reduceIte, spec_ok]
    unfold Program.TooManyOccurrences
    constructor
    · intro h; exact Or.inr (hpb.mp (by simpa using h))
    · rintro (h | h)
      · exact absurd (hpo.mpr h) hp
      · simpa using hpb.mpr h


theorem member_mem' {D : Definition} {l : Nat} {m : MemberDecl} (h : D.member l = some m) :
    m ∈ D.members ∧ m.label = l := by
  unfold Definition.member at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- The reports of the kind scope that `Reports` holds at the spot, by their reasons. -/
def QScope (P : Program) (A : Annotations) (L : Limits) (s : Spot) (c : Reason) : Prop :=
  Spot.Fails P A L .scope s c ∧ (c.InExpression → ¬ P.TooManyOccurrences A) ∧
    (c.WalksExpression → Spot.RootFits P A s)

/-- The reports `new` are of the kind scope at the spot, none is secondary, and their reasons are
exactly those that stand for a reason that `Q` holds of, each once. -/
def ScOut (sp : plan.reports.Spot) (new : List plan.reports.Report) (Q : Reason → Prop) : Prop :=
  (∀ r ∈ new, r.spot = sp ∧ r.rejection = plan.reports.Rejection.Scope ∧ r.secondary = false ∧
    ∃ c, Q c ∧ ReasonRep r.reason c) ∧
  (∀ c, Q c → ∃ r ∈ new, ReasonRep r.reason c) ∧
  new.Pairwise (fun r r' => ∀ c, ReasonRep r.reason c → ¬ ReasonRep r'.reason c)

theorem ScAre.out {sp : plan.reports.Spot} {new : List plan.reports.Report} {Q : Reason → Prop}
    (h : ScAre sp new Q) : ScOut sp new Q := ⟨h.2.1, h.2.2.1, h.2.2.2⟩

theorem ScOut.congr {sp : plan.reports.Spot} {new : List plan.reports.Report} {Q Q' : Reason → Prop}
    (h : ScOut sp new Q) (hQ : ∀ c, Q c ↔ Q' c) : ScOut sp new Q' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun r hr => ?_, fun c hc => h2 c ((hQ c).mpr hc), h3⟩
  obtain ⟨a, b, c, d, hd, hrep⟩ := h1 r hr
  exact ⟨a, b, c, d, (hQ d).mp hd, hrep⟩

/-- The report of the scope with the reason at the spot. -/
abbrev scopeReport (sp : plan.reports.Spot) (r : plan.reports.Reason) : plan.reports.Report :=
  { spot := sp, rejection := plan.reports.Rejection.Scope, reason := r, secondary := false }

theorem scope_failures_program (P : Program) (A : Annotations) (L : Limits)
    (out : alloc.vec.Vec plan.reports.Report) (hout0 : out.val.length ≤ 2 ^ 62)
    (hmax : Usize.max = 2 ^ 64 - 1) (hnH : ¬ Spot.Holds P A L .scope .program) :
    alloc.vec.Vec.push out (scopeReport plan.reports.Spot.Program plan.reports.Reason.Cycle) ⦃ out' =>
      ∃ new, out'.val = out.val ++ new ∧ ScOut plan.reports.Spot.Program new
        (QScope P A L .program) ⦄ := by
  have hl : out.val.length < Usize.max := by omega
  step with alloc.vec.Vec.push_spec out (scopeReport plan.reports.Spot.Program plan.reports.Reason.Cycle) hl as ⟨out', hout'⟩
  refine ⟨[scopeReport plan.reports.Spot.Program plan.reports.Reason.Cycle], hout', ?_, ?_, ?_⟩
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    refine ⟨rfl, rfl, rfl, .cycle, ⟨⟨rfl, ?_⟩, fun h => h.elim, fun h => h.elim⟩, trivial⟩
    simpa [Spot.Holds] using hnH
  · rintro c ⟨⟨hc, -⟩, -, -⟩
    subst hc
    exact ⟨_, List.mem_singleton.mpr rfl, trivial⟩
  · exact List.pairwise_singleton _ _


theorem member_Q_iff (P : Program) (A : Annotations) (L : Limits) (dl ll : Nat) (D : Definition)
    (m : MemberDecl) (hDl : P.definitions[dl]? = some D) (hmem : D.member ll = some m)
    (hT : ¬ P.TooManyOccurrences A) (c : Reason) :
    QScope P A L (.member dl ll) c ↔
      P.ScopeFails A dl m.expr (A.member dl ll) c ∧
        (c.WalksExpression → Ann.Fits (A.member dl ll) m.expr) := by
  constructor
  · rintro ⟨⟨D', m', hD', hm', hsf⟩, -, hrf⟩
    rw [hDl] at hD'
    cases hD'
    rw [hmem] at hm'
    cases hm'
    exact ⟨hsf, fun hw => hrf hw D _ hDl hmem⟩
  · rintro ⟨hsf, hw⟩
    refine ⟨⟨D, m, hDl, hmem, hsf⟩, fun _ => hT, fun hW D' m' hD' hm' => ?_⟩
    rw [hDl] at hD'
    cases hD'
    rw [hmem] at hm'
    cases hm'
    exact hw hW

theorem size_Q_iff (P : Program) (A : Annotations) (L : Limits) (dl ml ul : Nat) (D : Definition)
    (hDl : P.definitions[dl]? = some D) (hT : ¬ P.TooManyOccurrences A) (c : Reason) :
    QScope P A L (.size dl ml ul) c ↔
      (∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul ∧
        P.ScopeFails A dl rw.size (A.size dl ml ul) c) ∧
        (c.WalksExpression → FitAll D ml ul (A.size dl ml ul)) := by
  constructor
  · rintro ⟨⟨D', tb, rw, hD', htb, hm, hrw, hn, hsf⟩, -, hrf⟩
    rw [hDl] at hD'
    cases hD'
    exact ⟨⟨tb, htb, hm, rw, hrw, hn, hsf⟩, fun hw tb' htb' hm' rw' hrw' hn' =>
      hrf hw D tb' rw' hDl htb' hm' hrw' hn'⟩
  · rintro ⟨⟨tb, htb, hm, rw, hrw, hn, hsf⟩, hw⟩
    refine ⟨⟨D, tb, rw, hDl, htb, hm, hrw, hn, hsf⟩, fun _ => hT, fun hW D' tb' rw' hD' htb' hm' hrw' hn' => ?_⟩
    rw [hDl] at hD'
    cases hD'
    exact hw hW tb' htb' hm' rw' hrw' hn'

theorem scopeFails_inExpression {P : Program} {A : Annotations} {d : Nat} {e : Expr} {a : Ann} {c : Reason}
    (h : P.ScopeFails A d e a c) : c.InExpression := by
  cases c <;> simp_all [Program.ScopeFails, Reason.InExpression]

theorem scope_failures_member (hL : Decide.leastType) (hCT : TypesCloneTy)
    {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (L : Limits) (sh : plan.Shared)
    (hocc : List.Forall₂
      (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) sh.occs.val
      P.definitions.zipIdx) (hSe : SealedRep sh.facts.sealed.val P A)
    (d l : Usize) (dl ll : Nat) (hd : NatRep d dl) (hl : NatRep l ll)
    (out : alloc.vec.Vec plan.reports.Report) (hout0 : out.val.length ≤ 2 ^ 62)
    (hnH : ¬ Spot.Holds P A L .scope (.member dl ll)) :
    plan.scope_reasons.scope_failures rp ra sh (plan.reports.Spot.Member d l) out ⦃ out' =>
      ∃ new, out'.val = out.val ++ new ∧
        ScOut (plan.reports.Spot.Member d l) new (QScope P A L (.member dl ll)) ⦄ := by
  unfold plan.scope_reasons.scope_failures
  dsimp only
  have hmax := pl2_usize_max_64 hin.2.2.2.2.1.1
  step with too_many_spec rp ra P A hin.1 sh hocc as ⟨b, hb⟩
  simp only [Spot.Holds, not_forall] at hnH
  obtain ⟨D, m, hDl, hmem, hnok⟩ := hnH
  by_cases hbT : b = true
  · simp only [hbT, ↓reduceIte, spec_ok]
    have hT : P.TooManyOccurrences A := hb.mp hbT
    refine ⟨[], by simp, ?_, ?_, List.Pairwise.nil⟩
    · intro r hr; exact absurd hr (by simp)
    · rintro c ⟨⟨D', m', -, -, hsf⟩, hie, -⟩
      exact absurd hT (hie (scopeFails_inExpression hsf))
  · have hbF : b = false := by simpa using hbT
    simp only [hbF, Bool.false_eq_true, ↓reduceIte]
    have hT : ¬ P.TooManyOccurrences A := fun h => hbT (hb.mpr h)
    obtain ⟨rd, hrd, hdr⟩ := forall₂_getElem?' hin.1.1 hDl
    have hrd' : rp.definitions.val[d.val]? = some rd := by rw [hd.1]; exact hrd
    rw [vec_idx d hrd']
    simp only [bind_ok]
    step with scopeA_find_member hdr l as ⟨o, ho⟩
    cases o with
    | none =>
      rw [hl.1, hmem] at ho
      cases ho
    | some mi =>
      simp only []
      obtain ⟨m', hm', hmm'⟩ := ho
      rw [hl.1, hmem] at hmm'
      cases hmm'
      obtain ⟨rm, hrm, hmrep⟩ := forall₂_getElem?' hdr.1 hm'
      rw [vec_idx mi hrm]
      simp only [bind_ok]
      have hmmem := (member_mem' hmem)
      step with member_ann_rep hin hDl hmmem.1 d l hd.1 (by rw [hl.1]; exact hmmem.2.symm)
        as ⟨ann, hann⟩
      rw [hmmem.2] at hann
      have hHE : P.HasExpr m.expr :=
        ⟨D, List.mem_of_getElem? hDl, Or.inl ⟨m, hmmem.1, Relation.ReflTransGen.refl⟩⟩
      obtain ⟨fit, hfitc, hfiti⟩ := Decide.fits_proof rp ra P A rm.expr ann m.expr
        (A.member dl ll) hin hHE hmrep.2.2.2 hann
      rw [hfitc]
      simp only [bind_ok]
      step with expression_reasons_spec hL hCT hin (alloc.vec.Vec.deref sh.facts.sealed)
        (by rw [scopeA_deref_val]; exact hSe) m.expr (A.member dl ll) hHE fit
        (fun h => hfiti.mp h) d rm.expr dl hd hmrep.2.2.2 ann hann (plan.reports.Spot.Member d l)
        out.len out out.val [] (by simp) (by simp) (fun _ => False)
        (by simpa using ScAre.nil (plan.reports.Spot.Member d l)) (by simp; omega) as ⟨out', new, hq, hl', hS⟩
      refine ⟨new, hq, (hS.out).congr (fun c => ?_)⟩
      rw [member_Q_iff P A L dl ll D m hDl hmem hT c]
      have := exprQ_iff P A dl m.expr (A.member dl ll) fit (Ann.Fits (A.member dl ll) m.expr) hfiti
        id c
      constructor
      · rintro (h | h)
        · exact h.elim
        · exact (this.mp h)
      · intro h
        exact Or.inr (this.mpr h)


theorem scope_failures_size (hL : Decide.leastType) (hCT : TypesCloneTy)
    {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (L : Limits) (sh : plan.Shared)
    (hocc : List.Forall₂
      (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) sh.occs.val
      P.definitions.zipIdx) (hSe : SealedRep sh.facts.sealed.val P A)
    (d m u : Usize) (dl ml ul : Nat) (hd : NatRep d dl) (hm : NatRep m ml) (hu : NatRep u ul)
    (out : alloc.vec.Vec plan.reports.Report) (hout0 : out.val.length ≤ 2 ^ 62)
    (hnH : ¬ Spot.Holds P A L .scope (.size dl ml ul)) :
    plan.scope_reasons.scope_failures rp ra sh (plan.reports.Spot.Size d m u) out ⦃ out' =>
      ∃ new, out'.val = out.val ++ new ∧
        ScOut (plan.reports.Spot.Size d m u) new (QScope P A L (.size dl ml ul)) ⦄ := by
  unfold plan.scope_reasons.scope_failures
  dsimp only
  step with too_many_spec rp ra P A hin.1 sh hocc as ⟨b, hb⟩
  simp only [Spot.Holds, not_forall] at hnH
  obtain ⟨D, tb, rw, hDl, htb, hmt, hrw, hn, hnok⟩ := hnH
  by_cases hbT : b = true
  · simp only [hbT, ↓reduceIte, spec_ok]
    have hT : P.TooManyOccurrences A := hb.mp hbT
    refine ⟨[], by simp, ?_, ?_, List.Pairwise.nil⟩
    · intro r hr; exact absurd hr (by simp)
    · rintro c ⟨⟨D', t', r', -, -, -, -, -, hsf⟩, hie, -⟩
      exact absurd hT (hie (scopeFails_inExpression hsf))
  · have hbF : b = false := by simpa using hbT
    simp only [hbF, Bool.false_eq_true, ↓reduceIte]
    have hT : ¬ P.TooManyOccurrences A := fun h => hbT (hb.mpr h)
    step with size_reasons_of_spec hL hCT hin (alloc.vec.Vec.deref sh.facts.sealed)
      (by rw [scopeA_deref_val]; exact hSe) d m u dl ml ul hd hm hu D hDl
      (plan.reports.Spot.Size d m u) out.len out out.val hout0 rfl (by simp) as ⟨out', new, hq, hS⟩
    refine ⟨new, hq, (hS.out).congr (fun c => ?_)⟩
    rw [size_Q_iff P A L dl ml ul D hDl hT c]

theorem scope_failures_definition (P : Program) (A : Annotations) (L : Limits) (d : Usize)
    (dl : Nat) (out : alloc.vec.Vec plan.reports.Report)
    (hout0 : out.val.length ≤ 2 ^ 62) (hmax : Usize.max = 2 ^ 64 - 1)
    (hnH : ¬ Spot.Holds P A L .scope (.definition dl)) :
    alloc.vec.Vec.push out (scopeReport (plan.reports.Spot.Definition d)
      plan.reports.Reason.DuplicateName) ⦃ out' =>
      ∃ new, out'.val = out.val ++ new ∧ ScOut (plan.reports.Spot.Definition d) new
        (QScope P A L (.definition dl)) ⦄ := by
  have hl : out.val.length < Usize.max := by omega
  step with alloc.vec.Vec.push_spec out (scopeReport (plan.reports.Spot.Definition d)
    plan.reports.Reason.DuplicateName) hl as ⟨out', hout'⟩
  refine ⟨[scopeReport (plan.reports.Spot.Definition d) plan.reports.Reason.DuplicateName], hout', ?_, ?_, ?_⟩
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    refine ⟨rfl, rfl, rfl, .duplicateName, ⟨⟨rfl, ?_⟩, fun h => h.elim, fun h => h.elim⟩, trivial⟩
    simpa [Spot.Holds] using hnH
  · rintro c ⟨⟨hc, -⟩, -, -⟩
    subst hc
    exact ⟨_, List.mem_singleton.mpr rfl, trivial⟩
  · exact List.pairwise_singleton _ _

end Lemma.Link.SC
