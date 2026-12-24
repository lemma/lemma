module
public import Proofs.Plan.ScopeShape
public import Proofs.Plan.ReportsSpots
public import Proofs.Plan.Pl2Roots
public import Proofs.Reasons.ScopeSize
public import Proofs.Common

/-! `scope_failures` of `engine/src/core/plan/scope_reasons.rs`: the reasons of the scope at a spot. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.SC

open Classical

/-- The reports of the kind scope that `Reports` holds at the spot, by their reasons. -/
def QScope (P : Program) (A : Annotations) (s : Spot) (c : Reason) : Prop :=
  Spot.Fails P A .scope s c ∧ (c.WalksExpression → Spot.RootFits P A s)

/-- The reports `new` are of the kind scope at the spot, none is secondary, and their reasons are
exactly those that stand for a reason that `Q` holds of, in the order `R`. -/
def ScOut (R : Reason → Reason → Prop) (sp : plan.reports.Spot) (new : List plan.reports.Report) (Q : Reason → Prop) : Prop :=
  (∀ r ∈ new, r.spot = sp ∧ r.rejection = plan.reports.Rejection.Scope ∧ r.secondary = false ∧
    ∃ c, Q c ∧ ReasonRep r.reason c) ∧
  (∀ c, Q c → ∃ r ∈ new, ReasonRep r.reason c) ∧
  new.Pairwise (fun r r' => ∀ c c', ReasonRep r.reason c → ReasonRep r'.reason c' → R c c')

theorem ScAre.out {R : Reason → Reason → Prop} {sp : plan.reports.Spot} {new : List plan.reports.Report} {Q : Reason → Prop}
    (h : ScAre R sp new Q) : ScOut R sp new Q := ⟨h.2.1, h.2.2.1, h.2.2.2⟩

theorem ScOut.congr {R : Reason → Reason → Prop} {sp : plan.reports.Spot} {new : List plan.reports.Report} {Q Q' : Reason → Prop}
    (h : ScOut R sp new Q) (hQ : ∀ c, Q c ↔ Q' c) : ScOut R sp new Q' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun r hr => ?_, fun c hc => h2 c ((hQ c).mpr hc), h3⟩
  obtain ⟨a, b, c, d, hd, hrep⟩ := h1 r hr
  exact ⟨a, b, c, d, (hQ d).mp hd, hrep⟩

/-- The report of the scope with the reason at the spot. -/
abbrev scopeReport (sp : plan.reports.Spot) (r : plan.reports.Reason) : plan.reports.Report :=
  { spot := sp, rejection := plan.reports.Rejection.Scope, reason := r, secondary := false }

theorem scope_failures_program (P : Program) (A : Annotations)
    (out : alloc.vec.Vec plan.reports.Report) (hout0 : out.val.length ≤ Usize.max / 2)
    (hnH : ¬ Spot.Holds P A .scope .program) :
    alloc.vec.Vec.push out (scopeReport plan.reports.Spot.Program plan.reports.Reason.Cycle) ⦃ out' =>
      ∃ new, out'.val = out.val ++ new ∧ ScOut (RLt (rowAt P A .scope .program)) plan.reports.Spot.Program new
        (QScope P A .program) ⦄ := by
  have limit := nodeLimit_room.1
  have large := nodeLimit_large
  have hl : out.val.length < Usize.max := by omega
  step with alloc.vec.Vec.push_spec out (scopeReport plan.reports.Spot.Program plan.reports.Reason.Cycle) hl as ⟨out', hout'⟩
  refine ⟨[scopeReport plan.reports.Spot.Program plan.reports.Reason.Cycle], hout', ?_, ?_, ?_⟩
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    refine ⟨rfl, rfl, rfl, .cycle, ⟨⟨rfl, ?_⟩, fun h => h.elim⟩, trivial⟩
    simpa [Spot.Holds] using hnH
  · rintro c ⟨⟨hc, -⟩, -⟩
    subst hc
    exact ⟨_, List.mem_singleton.mpr rfl, trivial⟩
  · exact List.pairwise_singleton _ _


theorem member_Q_iff (P : Program) (A : Annotations) (dl ll : Nat) (D : Definition)
    (m : MemberDecl) (hDl : P.definitions[dl]? = some D) (hmem : D.member ll = some m)
    (c : Reason) :
    QScope P A (.member dl ll) c ↔
      P.ScopeFails A dl m.expr (A.member dl ll) c ∧
        (c.WalksExpression → Ann.Fits (A.member dl ll) m.expr) := by
  constructor
  · rintro ⟨⟨D', m', hD', hm', hsf⟩, hrf⟩
    rw [hDl] at hD'
    cases hD'
    rw [hmem] at hm'
    cases hm'
    exact ⟨hsf, fun hw => hrf hw D _ hDl hmem⟩
  · rintro ⟨hsf, hw⟩
    refine ⟨⟨D, m, hDl, hmem, hsf⟩, fun hW D' m' hD' hm' => ?_⟩
    rw [hDl] at hD'
    cases hD'
    rw [hmem] at hm'
    cases hm'
    exact hw hW

theorem size_Q_iff (P : Program) (A : Annotations) (dl ml ul : Nat) (D : Definition)
    (hDl : P.definitions[dl]? = some D) (c : Reason) :
    QScope P A (.size dl ml ul) c ↔
      (∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul ∧
        P.ScopeFails A dl rw.size (A.size dl ml ul) c) ∧
        (c.WalksExpression → FitAll D ml ul (A.size dl ml ul)) := by
  constructor
  · rintro ⟨⟨D', tb, rw, hD', htb, hm, hrw, hn, hsf⟩, hrf⟩
    rw [hDl] at hD'
    cases hD'
    exact ⟨⟨tb, htb, hm, rw, hrw, hn, hsf⟩, fun hw tb' htb' hm' rw' hrw' hn' =>
      hrf hw D tb' rw' hDl htb' hm' hrw' hn'⟩
  · rintro ⟨⟨tb, htb, hm, rw, hrw, hn, hsf⟩, hw⟩
    refine ⟨⟨D, tb, rw, hDl, htb, hm, hrw, hn, hsf⟩, fun hW D' tb' rw' hD' htb' hm' hrw' hn' => ?_⟩
    rw [hDl] at hD'
    cases hD'
    exact hw hW tb' htb' hm' rw' hrw' hn'

theorem scope_failures_member (hL : Decide.leastType)
    {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (sh : plan.Shared)
    (hSe : SealedRep sh.facts.sealed.val P A) (indexes : ReportIndexes rp ra P A sh)
    (d l : Usize) (dl ll : Nat) (hd : NatRep d dl) (hl : NatRep l ll)
    (out : alloc.vec.Vec plan.reports.Report) (hout0 : out.val.length ≤ Usize.max / 2)
    (hnH : ¬ Spot.Holds P A .scope (.member dl ll)) :
    plan.scope_reasons.scope_failures directReports rp ra sh (plan.reports.Spot.Member d l) ((),out) ⦃ result =>
      ∃ out', result = (.Ok out',()) ∧
      ∃ new, out'.val = out.val ++ new ∧
        ScOut (RLt (rowAt P A .scope (.member dl ll))) (plan.reports.Spot.Member d l) new (QScope P A (.member dl ll)) ⦄ := by
  unfold plan.scope_reasons.scope_failures
  dsimp only
  have hmax := nodeLimit_room
  simp only [Spot.Holds, not_forall] at hnH
  obtain ⟨D, m, hDl, hmem, hnok⟩ := hnH
  · obtain ⟨rd, hrd, hdr⟩ := forall₂_getElem?' hin.1.1 hDl
    have hrd' : rp.definitions.val[d.val]? = some rd := by rw [hd.1]; exact hrd
    rw [declaration_lookup_eq indexes.members d l hrd']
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
      simp only [vec_idx d hrd', bind_ok]
      rw [vec_idx mi hrm]
      simp only [bind_ok]
      have hmmem := (Lemma.Ir.member_mem_label hmem)
      rw [root_annotation_eq indexes.roots]
      step with member_ann_rep hin.2.2.1 hin.2.2.2.2.2.1 hDl hmmem.1 d l hd.1 (by rw [hl.1]; exact hmmem.2.symm)
        as ⟨ann, hann⟩
      rw [hmmem.2] at hann
      have hHE : P.HasExpr m.expr :=
        ⟨D, List.mem_of_getElem? hDl, Or.inl ⟨m, hmmem.1, Relation.ReflTransGen.refl⟩⟩
      obtain ⟨fit, hfitc, hfiti⟩ := member_fits_spec hin indexes hd hDl hm'
      rw [hmmem.2] at hfiti
      rw [hfitc]
      simp only [bind_ok]
      have ordered : ∀ y c, ExprQ P A dl m.expr (A.member dl ll) fit y → ¬ False →
          (False ∨ (ExprQ P A dl m.expr (A.member dl ll) fit c ∧ SlotBefore c y)) →
          RLt (rowAt P A .scope (.member dl ll)) c y := by
        rintro y c ⟨_,_,_,hy⟩ - (h | ⟨⟨_,_,_,hc⟩,slot⟩)
        · exact h.elim
        · exact .inr ⟨(posQ_slot hc).1.trans (posQ_slot hy).1.symm,.inr ⟨rfl,slot⟩⟩
      step with expression_reasons_spec hL hin sh indexes hSe m.expr (A.member dl ll) hHE fit
        (fun h => hfiti.mp h) d rm.expr dl hd hmrep.2.2.2.1 ann hann (plan.reports.Spot.Member d l)
        out.len out out.val [] (by simp) (by simp) (fun _ => False)
        (by simpa using ScAre.nil _ (plan.reports.Spot.Member d l)) (by simp; omega) ordered as ⟨result, out', same, new, hq, hl', hS⟩
      subst result
      simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
      refine ⟨out', rfl, new, hq, (hS.out).congr (fun c => ?_)⟩
      rw [member_Q_iff P A dl ll D m hDl hmem c]
      have := exprQ_iff P A dl m.expr (A.member dl ll) fit (Ann.Fits (A.member dl ll) m.expr) hfiti
        id c
      constructor
      · rintro (h | h)
        · exact h.elim
        · exact (this.mp h)
      · intro h
        exact Or.inr (this.mpr h)


theorem scope_failures_size (hL : Decide.leastType)
    {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (sh : plan.Shared)
    (hSe : SealedRep sh.facts.sealed.val P A) (indexes : ReportIndexes rp ra P A sh)
    (d m u : Usize) (dl ml ul : Nat) (hd : NatRep d dl) (hm : NatRep m ml) (hu : NatRep u ul)
    (out : alloc.vec.Vec plan.reports.Report) (hout0 : out.val.length ≤ Usize.max / 2)
    (hnH : ¬ Spot.Holds P A .scope (.size dl ml ul)) :
    plan.scope_reasons.scope_failures directReports rp ra sh (plan.reports.Spot.Size d m u) ((),out) ⦃ result =>
      ∃ out', result = (.Ok out',()) ∧
      ∃ new, out'.val = out.val ++ new ∧
        ScOut (RLt (rowAt P A .scope (.size dl ml ul))) (plan.reports.Spot.Size d m u) new (QScope P A (.size dl ml ul)) ⦄ := by
  unfold plan.scope_reasons.scope_failures
  dsimp only
  simp only [Spot.Holds, not_forall] at hnH
  obtain ⟨D, tb, rw, hDl, htb, hmt, hrw, hn, hnok⟩ := hnH
  · step with size_reasons_of_spec hL hin sh indexes hSe d m u dl ml ul hd hm hu D hDl
      (plan.reports.Spot.Size d m u) out.len out out.val hout0 rfl (by simp) as ⟨result, out', same, new, hq, hS⟩
    subst result
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
    refine ⟨out', rfl, new, hq, (hS.out).congr (fun c => ?_)⟩
    rw [size_Q_iff P A dl ml ul D hDl c]

theorem scope_failures_definition (P : Program) (A : Annotations) (d : Usize)
    (dl : Nat) (out : alloc.vec.Vec plan.reports.Report)
    (hout0 : out.val.length ≤ Usize.max / 2)
    (hnH : ¬ Spot.Holds P A .scope (.definition dl)) :
    alloc.vec.Vec.push out (scopeReport (plan.reports.Spot.Definition d)
      plan.reports.Reason.DuplicateName) ⦃ out' =>
      ∃ new, out'.val = out.val ++ new ∧ ScOut (RLt (rowAt P A .scope (.definition dl))) (plan.reports.Spot.Definition d) new
        (QScope P A (.definition dl)) ⦄ := by
  have limit := nodeLimit_room.1
  have large := nodeLimit_large
  have hl : out.val.length < Usize.max := by omega
  step with alloc.vec.Vec.push_spec out (scopeReport (plan.reports.Spot.Definition d)
    plan.reports.Reason.DuplicateName) hl as ⟨out', hout'⟩
  refine ⟨[scopeReport (plan.reports.Spot.Definition d) plan.reports.Reason.DuplicateName], hout', ?_, ?_, ?_⟩
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    refine ⟨rfl, rfl, rfl, .duplicateName, ⟨⟨rfl, ?_⟩, fun h => h.elim⟩, trivial⟩
    simpa [Spot.Holds] using hnH
  · rintro c ⟨⟨hc, -⟩, -⟩
    subst hc
    exact ⟨_, List.mem_singleton.mpr rfl, trivial⟩
  · exact List.pairwise_singleton _ _

end Lemma.Link.SC
