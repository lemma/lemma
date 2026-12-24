module
public import Proofs.Plan.ScopeShape
public import Proofs.Reasons.RankingScan
public import Proofs.Plan.ReportsSpots
public import Proofs.Plan.Pl2Roots
public import Proofs.Reasons.RankingAddRust
public import Proofs.Reasons.ScopeSpot
public import Proofs.Reasons.ScopeRows
public import Proofs.Reasons.TypingSizeSpot

/-! `member_reasons` and `size_reasons_of` of `engine/src/core/plan/ranking_reasons.rs` against the
failures of the ranking at the spot. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

open Classical

/-- The report of the ranking of a failure that the walk found. -/
def mkRankReport (sp : plan.reports.Spot) (g : plan.ranking_reasons.Found) : plan.reports.Report :=
  { spot := sp, rejection := plan.reports.Rejection.Ranking, reason := plan.reports.Reason.Rank g.path,
    secondary := g.secondary }

/-- The report of the ranking of a unit that is not below its rank. -/
def unitRankReport (sp : plan.reports.Spot) : plan.reports.Report :=
  { spot := sp, rejection := plan.reports.Rejection.Ranking, reason := plan.reports.Reason.UnitRank,
    secondary := false }

/-- The new reports of the ranking at the spot: the report of the rank of the unit when `U`, and the
failures `fl` that stand for `fs`, whose paths have indices below `nameLimit`. -/
def RkOut (sp : plan.reports.Spot) (new : List plan.reports.Report) (U : Bool)
    (fs : List (List Nat × Bool)) : Prop :=
  ∃ fl : List plan.ranking_reasons.Found, FoundRep fl fs ∧
    (∀ g ∈ fl, ∀ i ∈ g.path.val, i.val < nameLimit) ∧
    new = (if U then [unitRankReport sp] else []) ++ fl.map (mkRankReport sp)

/-- The evidence of the size of the unit fits the size of every row of the unit (`Spot.RootFits`). -/
def RkFit (A : Annotations) (D : Definition) (dl ml ul : Nat) : Prop :=
  ∀ tb ∈ D.tables, tb.measure = ml → ∀ rw ∈ tb.rows, rw.name = ul → Ann.Fits (A.size dl ml ul) rw.size

/-- `member_reasons`. -/
theorem rr_member_reasons (hTy : Decide.typedAs)
    {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A)
    (sh : plan.Shared) (indexes : ReportIndexes rp ra P A sh)
    (d l : Usize) (dl ll : Nat) (hd : NatRep d dl) (hl : NatRep l ll) (D : Definition)
    (hDl : P.definitions[dl]? = some D)
    (out : alloc.vec.Vec plan.reports.Report) (hout : out.val.length ≤ Usize.max / 2) :
    plan.ranking_reasons.member_reasons SC.directReports sh rp ra d l out () ⦃ result =>
      ∃ out', result = (.Ok out',()) ∧
      ∃ new, out'.val = out.val ++ new ∧ ∃ fs, RkOut (plan.reports.Spot.Member d l) new false fs ∧
        ((∃ m, D.member ll = some m ∧ Ann.Fits (A.member dl ll) m.expr ∧
          RankOut P A dl m.expr (A.member dl ll) fs) ∨
          (fs = [] ∧ (D.member ll = none ∨
            ∃ m, D.member ll = some m ∧ ¬ Ann.Fits (A.member dl ll) m.expr))) ⦄ := by
  have hmax := nodeLimit_room
  unfold plan.ranking_reasons.member_reasons
  obtain ⟨rd, hrd, hdr⟩ := forall₂_getElem?' hin.1.1 hDl
  have hrd' : rp.definitions.val[d.val]? = some rd := by rw [hd.1]; exact hrd
  rw [declaration_lookup_eq indexes.members d l hrd']
  step with scopeA_find_member hdr l as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok]
    refine ⟨out, rfl, [], by simp, [], ⟨[], rfl, by simp, by simp⟩, Or.inr ⟨rfl, Or.inl ?_⟩⟩
    rw [← hl.1]; exact ho
  | some mi =>
    simp only []
    obtain ⟨m, hm', hmem⟩ := ho
    rw [hl.1] at hmem
    · obtain ⟨rm, hrm, hmrep⟩ := forall₂_getElem?' hdr.1 hm'
      have hmmem := Lemma.Ir.member_mem_label hmem
      rw [root_annotation_eq indexes.roots]
      step with Lemma.Link.member_ann_rep hin.2.2.1 hin.2.2.2.2.2.1 hDl hmmem.1 d l hd.1 (by rw [hl.1]; exact hmmem.2.symm)
        as ⟨ann, hann⟩
      rw [hmmem.2] at hann
      simp only [vec_idx d hrd', bind_ok]
      rw [vec_idx mi hrm]
      simp only [bind_ok]
      obtain ⟨fit, hfitc, hfiti⟩ := member_fits_spec hin indexes hd hDl hm'
      rw [hmmem.2] at hfiti
      rw [hfitc]
      simp only [bind_ok]
      by_cases hfb : fit = true
      · have hFit : Ann.Fits (A.member dl ll) m.expr := hfiti.mp hfb
        have hts : (A.member dl ll).size < nodeLimit := by
          have := annSize_ref_lt hann
          have eq := ty_annSize_eq _ (A.member dl ll) le_rfl
          omega
        simp only [hfb, ↓reduceIte]
        obtain ⟨found,run,_,fs,hfs,hout',hidx,hflen⟩ :=
          rr_rank_paths hTy hin hAll indexes.members indexes.roots hd hmrep.2.2.2.1 hann hFit hts
        simp only [run,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        have hcap : out.val.length + (found.deref.val.length - (0#usize).val) < Usize.max := by
          rw [Lemma.Proofs.deref_val]; simp
          omega
        unfold plan.ranking_reasons.push_found
        step with rr_push_found_loop (plan.reports.Spot.Member d l) found.deref out 0#usize (by simp) hcap
          as ⟨result, out', eq, hout''⟩
        refine ⟨out', eq, _, hout'', fs, ⟨found.val, hfs, ?_, ?_⟩, Or.inl ⟨m, hmem, hFit, hout'⟩⟩
        · intro g hg i hi
          have hmem' : (g.path.val.map (·.val), g.secondary) ∈ fs := by
            rw [← hfs]; exact List.mem_map.mpr ⟨g, hg, rfl⟩
          exact lt_of_lt_of_le (hidx _ hmem' i.val (List.mem_map.mpr ⟨i, hi, rfl⟩)) nodeLimit_room.2
        · rw [Lemma.Proofs.deref_val]; simp [mkRankReport]
      · have hfb' : fit = false := by simpa using hfb
        simp only [hfb', Bool.false_eq_true, ↓reduceIte, spec_ok]
        exact ⟨out, rfl, [], by simp, [], ⟨[], rfl, by simp, by simp⟩,
          Or.inr ⟨rfl, Or.inr ⟨m, hmem, fun h => by simp [hfiti.mpr h] at hfb'⟩⟩⟩

/-- The report of the rank of a unit that is not below. -/
theorem rr_unit_step {ra : ir.annotations.Annotations} {A : Annotations} (hAll : AnnRepAll ra A)
    (d m u : Usize) (dl ml ul : Nat) (hd : NatRep d dl) (hm : NatRep m ml) (hu : NatRep u ul)
    (ann : plan.AnnRef) (a : Ann) (any : Bool) (hA : any = true → AnnRefRep ra ann a)
    (out : alloc.vec.Vec plan.reports.Report)
    (hcap : out.val.length < Usize.max) :
    (if any = true then do
          let i ← plan.ann_rank ra ann
          let i1 ← plan.unit_rank ra d m u
          if i >= i1 then
            alloc.vec.Vec.push out
              ({ spot := plan.reports.Spot.Size d m u, rejection := plan.reports.Rejection.Ranking,
                 reason := plan.reports.Reason.UnitRank, secondary := false } : plan.reports.Report)
          else ok out
        else ok out : Result (alloc.vec.Vec plan.reports.Report)) ⦃ out1 =>
      ∃ U : Bool, out1.val = out.val ++ (if U then [unitRankReport (plan.reports.Spot.Size d m u)]
          else []) ∧ (U = true ↔ any = true ∧ ¬ a.rank < A.unitRank dl ml ul) ⦄ := by
  by_cases hany : any = true
  · simp only [hany, ↓reduceIte]
    obtain ⟨rk, hrk, hrkv⟩ := (hA hany).rank
    rw [hrk]
    simp only [bind_ok]
    step with rk_unit_rank hAll d m u as ⟨i1, hi1⟩
    rw [hd.1, hm.1, hu.1] at hi1
    by_cases hge : rk >= i1
    · simp only [hge, ↓reduceIte]
      have hc : out.val.length < Usize.max := hcap
      step with alloc.vec.Vec.push_spec out _ hc as ⟨out1, hout1⟩
      refine ⟨true, by rw [hout1]; simp [unitRankReport], ?_⟩
      have : i1.val ≤ rk.val := hge
      simp only [true_iff]
      omega
    · simp only [hge, ↓reduceIte, spec_ok]
      refine ⟨false, by simp, ?_⟩
      have : ¬ i1.val ≤ rk.val := fun h => hge h
      simp only [Bool.false_eq_true, false_iff]
      omega
  · simp only [hany, Bool.false_eq_true, ↓reduceIte, spec_ok]
    exact ⟨false, by simp, by simp⟩


theorem rr_follow_idx : ∀ (ns : List Nat) (a : Ann), (SC.follow SC.annKids ns a).isSome →
    ∀ i ∈ ns, i < annSize a
  | [], a, _, i, hi => by simp at hi
  | j :: ns, a, h, i, hi => by
    simp only [SC.follow, SC.annKids] at h
    cases hp : a.parts[j]? with
    | none => rw [hp] at h; simp at h
    | some p =>
      rw [hp] at h
      simp only [Option.bind_some] at h
      have hpl : j < a.parts.length := (List.getElem?_eq_some_iff.mp hp).1
      have hmem : p ∈ a.parts := List.mem_of_getElem? hp
      have hsz : annSize p ≤ (a.parts.map annSize).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨p, hmem, rfl⟩)
      have hlen : a.parts.length ≤ (a.parts.map annSize).sum := by
        have key : ∀ l : List Ann, l.length ≤ (l.map annSize).sum := by
          intro l
          induction l with
          | nil => simp
          | cons x l ih =>
            have := annSize_pos x
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            omega
        exact key _
      have he := annSize_eq a
      rcases List.mem_cons.mp hi with rfl | hi'
      · omega
      · have := rr_follow_idx ns p h i hi'
        omega

/-- `size_reasons_of`. -/
theorem rr_size_reasons_of (hTy : Decide.typedAs)
    {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A)
    (sh : plan.Shared) (indexes : ReportIndexes rp ra P A sh)
    (d m u : Usize) (dl ml ul : Nat) (hd : NatRep d dl) (hm : NatRep m ml) (hu : NatRep u ul)
    (D : Definition) (hDl : P.definitions[dl]? = some D)
    (out : alloc.vec.Vec plan.reports.Report) (hout : out.val.length ≤ Usize.max / 2) :
    plan.ranking_reasons.size_reasons_of SC.directReports sh rp ra (d, m, u) ((),out) ⦃ result =>
      ∃ out', result = (.Ok out',()) ∧
      ∃ new, out'.val = out.val ++ new ∧ ∃ (U : Bool) (fs : List (List Nat × Bool)),
        RkOut (plan.reports.Spot.Size d m u) new U fs ∧
        (U = true ↔ (∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul) ∧
          ¬ (A.size dl ml ul).rank < A.unitRank dl ml ul) ∧
        Agg (RankRowBefore P A dl ml ul) fs (fun ns => RkFit A D dl ml ul ∧ ∃ tb ∈ D.tables,
            tb.measure = ml ∧
            ∃ rw ∈ tb.rows, rw.name = ul ∧ Ranked.FailsAt P A ⟨dl, []⟩ rw.size (A.size dl ml ul) ns)
          (fun ns => RkFit A D dl ml ul ∧ ∃ tb ∈ D.tables,
            tb.measure = ml ∧
            ∃ rw ∈ tb.rows, rw.name = ul ∧ Ranked.SecondaryAt P A ⟨dl, []⟩ rw.size (A.size dl ml ul) ns) ⦄ := by
  have hmax := nodeLimit_room
  unfold plan.ranking_reasons.size_reasons_of
  simp only
  obtain ⟨rd, hrd, hdr⟩ := forall₂_getElem?' hin.1.1 hDl
  have hrd' : rp.definitions.val[d.val]? = some rd := by rw [hd.1]; exact hrd
  step with SC.size_evidence hin d m u dl ml ul hd hm hu D hDl as ⟨ann, hann⟩
  have hann0 : (∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul) →
      AnnRefRep ra ann (A.size dl ml ul) := fun ⟨tb, htb, hmt, rw, hrw, hn⟩ => hann tb htb hmt rw hrw hn
  obtain ⟨pb, hpbE, hpaths⟩ : ∃ pb : Bool,
      plan.scope_reasons.sizes_fit rp ra (d, m, u) sh = ok pb ∧
      (pb = true ↔ RkFit A D dl ml ul) :=
    Lemma.Proofs.spec_imp_exists (SC.sizes_fit_spec hin d m u dl ml ul hd hm hu D hDl indexes)
  rw [hpbE]
  simp only [bind_ok]
  obtain ⟨_,run,found,any,fs,rfl,hfs,hAgg,hanyx⟩ :=
    rr_rank_rows hTy hin hAll indexes.members indexes.roots hd hm hu hDl hann0 (paths := pb) hpaths.mp
  simp only [run,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  have hAgg' : Agg (RankRowBefore P A dl ml ul) fs (fun ns => RkFit A D dl ml ul ∧ ∃ tb ∈ D.tables,
      tb.measure = ml ∧
      ∃ rw ∈ tb.rows, rw.name = ul ∧ Ranked.FailsAt P A ⟨dl, []⟩ rw.size (A.size dl ml ul) ns)
      (fun ns => RkFit A D dl ml ul ∧ ∃ tb ∈ D.tables,
      tb.measure = ml ∧
      ∃ rw ∈ tb.rows, rw.name = ul ∧ Ranked.SecondaryAt P A ⟨dl, []⟩ rw.size (A.size dl ml ul) ns) := by
    refine hAgg.congr (fun ns => ?_) (fun ns => ?_)
    all_goals
      constructor
      · rintro ⟨tb,htb,hmt,rw,hrw,hn,hp,hf⟩
        exact ⟨hpaths.mp hp,tb,htb,hmt,rw,hrw,hn,hf⟩
      · rintro ⟨valid,tb,htb,hmt,rw,hrw,hn,hf⟩
        exact ⟨tb,htb,hmt,rw,hrw,hn,hpaths.mpr valid,hf⟩
  have hann' : any = true → AnnRefRep ra ann (A.size dl ml ul) := fun h => hann0 (hanyx.mp h)
  have hidx : ∀ g ∈ fs, ∀ i ∈ g.1, i < nodeLimit := by
    intro g hg i hi
    have hay : any = true := by
      obtain ⟨-, tb, htb, hmt, rw, hrw, hn, -⟩ := (hAgg'.2.1 g hg).1
      exact hanyx.mpr ⟨tb, htb, hmt, rw, hrw, hn⟩
    have hsz := annSize_ref_lt (hann' hay)
    obtain ⟨-, tb, -, -, rw, -, -, hf⟩ := (hAgg'.2.1 g hg).1
    have := rr_follow_idx g.1 _ (rr_failsAt_follow hf) i hi
    omega
  have hflen : found.val.length < nodeLimit := by
    have hlen := congrArg List.length hfs
    simp only [List.length_map] at hlen
    by_cases hay : any = true
    · have hsz := annSize_ref_lt (hann' hay)
      have hnd : (fs.map (·.1)).Nodup := by
        refine ordered_nodup (O := RankRowBefore P A dl ml ul) (fun _ => RLt.irrefl _ _) ?_
        rw [List.pairwise_map]; exact hAgg'.1
      have := SC.paths_le (A.size dl ml ul) (fs.map (·.1)) hnd (fun q hq => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hq
        obtain ⟨-, tb, -, -, rw, -, -, hf⟩ := (hAgg'.2.1 g hg).1
        exact rr_failsAt_follow hf)
      simp only [List.length_map] at this
      omega
    · have : fs = [] := by
        rcases fs with _ | ⟨g, fs'⟩
        · rfl
        · exfalso
          obtain ⟨-, tb, htb, hmt, rw, hrw, hn, -⟩ := (hAgg'.2.1 g (by simp)).1
          exact hay (hanyx.mpr ⟨tb, htb, hmt, rw, hrw, hn⟩)
      subst this
      simp only [List.length_nil] at hlen
      have := nodeLimit_large
      omega
  obtain ⟨out1,issued,U,hU1,hU2⟩ := spec_imp_exists
    (rr_unit_step hAll d m u dl ml ul hd hm hu ann (A.size dl ml ul) any hann' out
      (by have := nodeLimit_large; omega))
  suffices next : plan.ranking_reasons.push_found SC.directReports (.Size d m u)
      found.deref out1 () ⦃ result =>
      ∃ out', result = (.Ok out',()) ∧
      ∃ new, out'.val = out.val ++ new ∧ ∃ (U : Bool) (fs : List (List Nat × Bool)),
        RkOut (plan.reports.Spot.Size d m u) new U fs ∧
        (U = true ↔ (∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul) ∧
          ¬ (A.size dl ml ul).rank < A.unitRank dl ml ul) ∧
        Agg (RankRowBefore P A dl ml ul) fs (fun ns => RkFit A D dl ml ul ∧ ∃ tb ∈ D.tables,
            tb.measure = ml ∧
            ∃ rw ∈ tb.rows, rw.name = ul ∧ Ranked.FailsAt P A ⟨dl, []⟩ rw.size (A.size dl ml ul) ns)
          (fun ns => RkFit A D dl ml ul ∧ ∃ tb ∈ D.tables,
            tb.measure = ml ∧
            ∃ rw ∈ tb.rows, rw.name = ul ∧ Ranked.SecondaryAt P A ⟨dl, []⟩ rw.size (A.size dl ml ul) ns) ⦄ by
    by_cases present : any = true
    · simp only [present,ite_true] at issued ⊢
      obtain ⟨rank,ranked,more⟩ := (HeapSpec.bind_eq_ok ..).mp issued
      obtain ⟨bound,bounded,select⟩ := (HeapSpec.bind_eq_ok ..).mp more
      simp only [ranked,bounded,bind_ok]
      by_cases fail : rank >= bound
      · simp only [fail,ite_true] at select ⊢
        simpa only [plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.report,
          select,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch] using next
      · simp only [fail,ite_false,ok.injEq] at select
        subst out1
        simpa only [fail,ite_false] using next
    · simp only [present,Bool.false_eq_true,ite_false,ok.injEq] at issued
      subst out1
      simpa only [present,Bool.false_eq_true,ite_false] using next
  have hcap : out1.val.length + (found.deref.val.length - (0#usize).val) < Usize.max := by
    rw [hU1, Lemma.Proofs.deref_val]
    have h4 : (0#usize).val = 0 := rfl
    rw [h4]
    have hU : (if U then [unitRankReport (plan.reports.Spot.Size d m u)] else []).length ≤ 1 := by
      split <;> simp
    simp only [List.length_append, Nat.sub_zero]
    omega
  unfold plan.ranking_reasons.push_found
  step with rr_push_found_loop (plan.reports.Spot.Size d m u) found.deref out1 0#usize (by simp) hcap
    as ⟨result, out', eq, hout'⟩
  have hout2 : out'.val = out.val ++ ((if U then [unitRankReport (plan.reports.Spot.Size d m u)]
      else []) ++ found.val.map (mkRankReport (plan.reports.Spot.Size d m u))) := by
    rw [hout', hU1, List.append_assoc, List.drop_zero, Lemma.Proofs.deref_val]
    rfl
  refine ⟨out', eq, _, hout2, U, fs, ⟨found.val, hfs, ?_, rfl⟩, ?_, hAgg'⟩
  · intro g hg i hi
    have hmem' : (g.path.val.map (·.val), g.secondary) ∈ fs := by
      rw [← hfs]; exact List.mem_map.mpr ⟨g, hg, rfl⟩
    exact lt_of_lt_of_le (hidx _ hmem' i.val (List.mem_map.mpr ⟨i, hi, rfl⟩)) nodeLimit_room.2
  · rw [hU2, hanyx]

end Lemma.Link
