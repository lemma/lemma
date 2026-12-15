module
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

/-- `too_many_occurrences` of the ranking is `Program.TooManyOccurrences`. -/
theorem rr_too_many (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (hprog : ProgramRep rp P) (sh : plan.Shared)
    (hocc : List.Forall₂
      (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) sh.occs.val
      P.definitions.zipIdx) :
    plan.ranking_reasons.too_many_occurrences rp (alloc.vec.Vec.deref sh.occs) ⦃ r =>
      r = true ↔ P.TooManyOccurrences A ⦄ := by
  have h := SC.too_many_spec rp ra P A hprog sh hocc
  unfold plan.scope_reasons.too_many_occurrences at h
  unfold plan.ranking_reasons.too_many_occurrences
  exact h

/-- `member_reasons`. -/
theorem rr_member_reasons (hL : Decide.leastType) (hTy : Decide.typedAs)
    {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A) (sh : plan.Shared)
    (hocc : List.Forall₂
      (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) sh.occs.val
      P.definitions.zipIdx)
    (d l : Usize) (dl ll : Nat) (hd : NatRep d dl) (hl : NatRep l ll) (D : Definition)
    (hDl : P.definitions[dl]? = some D)
    (out : alloc.vec.Vec plan.reports.Report) (hout : out.val.length < 2 ^ 40) :
    plan.ranking_reasons.member_reasons rp ra (alloc.vec.Vec.deref sh.occs) d l out ⦃ out' =>
      ∃ new, out'.val = out.val ++ new ∧ ∃ fs, RkOut (plan.reports.Spot.Member d l) new false fs ∧
        ((∃ m, D.member ll = some m ∧ ¬ P.TooManyOccurrences A ∧ Ann.Fits (A.member dl ll) m.expr ∧
          RankOut P A dl m.expr (A.member dl ll) fs) ∨
          (fs = [] ∧ (D.member ll = none ∨ P.TooManyOccurrences A ∨
            ∃ m, D.member ll = some m ∧ ¬ Ann.Fits (A.member dl ll) m.expr))) ⦄ := by
  have hbig := rk_nameLimit_lt hin
  have hmax := pl2_usize_max_64 hin.2.2.2.2.1.1
  unfold plan.ranking_reasons.member_reasons
  obtain ⟨rd, hrd, hdr⟩ := forall₂_getElem?' hin.1.1 hDl
  have hrd' : rp.definitions.val[d.val]? = some rd := by rw [hd.1]; exact hrd
  rw [alloc.vec.Vec.index_slice_index, vec_idx d hrd']
  simp only [bind_ok]
  step with scopeA_find_member hdr l as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok]
    refine ⟨[], by simp, [], ⟨[], rfl, by simp, by simp⟩, Or.inr ⟨rfl, Or.inl ?_⟩⟩
    rw [← hl.1]; exact ho
  | some mi =>
    simp only []
    obtain ⟨m, hm', hmem⟩ := ho
    rw [hl.1] at hmem
    step with rr_too_many rp ra P A hin.1 sh hocc as ⟨b, hb⟩
    by_cases hbT : b = true
    · simp only [hbT, ↓reduceIte, spec_ok]
      exact ⟨[], by simp, [], ⟨[], rfl, by simp, by simp⟩, Or.inr ⟨rfl, Or.inr (Or.inl (hb.mp hbT))⟩⟩
    · have hbF : b = false := by simpa using hbT
      subst hbF
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hT : ¬ P.TooManyOccurrences A := fun h => hbT (hb.mpr h)
      obtain ⟨rm, hrm, hmrep⟩ := forall₂_getElem?' hdr.1 hm'
      rw [vec_idx mi hrm]
      simp only [bind_ok]
      have hmmem := SC.member_mem' hmem
      step with SC.member_ann_rep hin hDl hmmem.1 d l hd.1 (by rw [hl.1]; exact hmmem.2.symm)
        as ⟨ann, hann⟩
      rw [hmmem.2] at hann
      have hHE : P.HasExpr m.expr :=
        ⟨D, List.mem_of_getElem? hDl, Or.inl ⟨m, hmmem.1, Relation.ReflTransGen.refl⟩⟩
      obtain ⟨fit, hfitc, hfiti⟩ := Decide.fits_proof rp ra P A rm.expr ann m.expr
        (A.member dl ll) hin hHE hmrep.2.2.2 hann
      rw [hfitc]
      simp only [bind_ok]
      by_cases hfb : fit = true
      · have hFit : Ann.Fits (A.member dl ll) m.expr := hfiti.mp hfb
        obtain ⟨t, ht, hts⟩ : ∃ t : Ann, Ann.Fits t m.expr ∧ t.size < nameLimit :=
          ⟨A.member dl ll, hFit, by
            have := annSize_ref_le hin.2.2.2.1 hann
            have h2 := ty_annSize_eq _ (A.member dl ll) le_rfl
            unfold nameLimit; omega⟩
        simp only [hfb, ↓reduceIte]
        step with rr_rank_paths hL hTy hin hAll hd hmrep.2.2.2 hann hHE ht hts as
          ⟨found, fs, hfs, hout', hidx, hflen⟩
        have hcap : out.val.length + (found.deref.val.length - (0#usize).val) < Usize.max := by
          rw [scopeA_deref_val]; simp
          have : nameLimit = 4294967296 := rfl
          omega
        unfold plan.ranking_reasons.push_found
        step with rr_push_found_loop (plan.reports.Spot.Member d l) found.deref out 0#usize (by simp) hcap
          as ⟨out', hout''⟩
        refine ⟨_, hout'', fs, ⟨found.val, hfs, ?_, ?_⟩, Or.inl ⟨m, hmem, hT, hFit, hout'⟩⟩
        · intro g hg i hi
          have hmem' : (g.path.val.map (·.val), g.secondary) ∈ fs := by
            rw [← hfs]; exact List.mem_map.mpr ⟨g, hg, rfl⟩
          exact hidx _ hmem' i.val (List.mem_map.mpr ⟨i, hi, rfl⟩)
        · rw [scopeA_deref_val]; simp [mkRankReport]
      · have hfb' : fit = false := by simpa using hfb
        simp only [hfb', Bool.false_eq_true, ↓reduceIte, spec_ok]
        exact ⟨[], by simp, [], ⟨[], rfl, by simp, by simp⟩,
          Or.inr ⟨rfl, Or.inr (Or.inr ⟨m, hmem, fun h => by simp [hfiti.mpr h] at hfb'⟩)⟩⟩

end Lemma.Link

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs Classical

theorem Agg.congr {fs : List (List Nat × Bool)} {F S F' S' : List Nat → Prop} (h : Agg fs F S)
    (hF : ∀ ns, F ns ↔ F' ns) (hS : ∀ ns, S ns ↔ S' ns) : Agg fs F' S' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, fun g hg => ⟨(hF _).mp (h2 g hg).1, (h2 g hg).2.trans (hS _)⟩,
    fun ns hns => h3 ns ((hF _).mpr hns), fun ns hns => (hF _).mp (h4 ns ((hS _).mpr hns))⟩

theorem secondaryAt_failsAt {P : Program} {A : Annotations} {Γ : Scope} {e : Expr} {a : Ann}
    {ns : List Nat} (h : Ranked.SecondaryAt P A Γ e a ns) : Ranked.FailsAt P A Γ e a ns := by
  rcases h with ⟨h0, c, n, hw, hin, -⟩ | ⟨h, -⟩
  · exact ⟨h0, c, n, hw, hin⟩
  · exact h

theorem length_addOne_le (fs : List (List Nat × Bool)) (f : List Nat × Bool) :
    (addOne fs f).length ≤ fs.length + 1 := by
  unfold addOne
  simp only [List.length_append, List.length_map]
  split <;> simp

theorem length_addFound_le (more fs : List (List Nat × Bool)) :
    (addFound fs more).length ≤ fs.length + more.length := by
  induction more generalizing fs with
  | nil => simp [addFound]
  | cons g more ih =>
    unfold addFound at ih ⊢
    simp only [List.foldl_cons, List.length_cons]
    have := ih (addOne fs g)
    have := length_addOne_le fs g
    omega

/-- The row predicates of the failures, for a row of the unit. -/
def RowF (P : Program) (A : Annotations) (dl ml ul : Nat) (paths : Bool) (rw : UnitRow)
    (ns : List Nat) : Prop :=
  paths = true ∧ Ranked.FailsAt P A ⟨dl, []⟩ rw.size (A.size dl ml ul) ns

def RowS (P : Program) (A : Annotations) (dl ml ul : Nat) (paths : Bool) (rw : UnitRow)
    (ns : List Nat) : Prop :=
  paths = true ∧ Ranked.SecondaryAt P A ⟨dl, []⟩ rw.size (A.size dl ml ul) ns

/-- One row joins the failures found. -/
theorem rr_row_join {P : Program} {A : Annotations} {dl ml ul : Nat} {paths : Bool} {rw : UnitRow}
    {fs fsr : List (List Nat × Bool)} {F S : List Nat → Prop} (h : Agg fs F S)
    (hr : paths = true → RankOut P A dl rw.size (A.size dl ml ul) fsr) (hnr : paths = false → fsr = []) :
    Agg (addFound fs fsr) (fun ns => F ns ∨ RowF P A dl ml ul paths rw ns)
      (fun ns => S ns ∨ RowS P A dl ml ul paths rw ns) := by
  have h1 := addFound_agg h fsr
  refine h1.congr (fun ns => ?_) (fun ns => ?_)
  · apply or_congr_right
    unfold RowF
    by_cases hp : paths = true
    · obtain ⟨-, hm, hc⟩ := hr hp
      simp only [hp, true_and]
      constructor
      · rintro ⟨g, hg, rfl⟩; exact (hm g hg).1
      · intro hf; obtain ⟨b, hb⟩ := hc ns hf; exact ⟨_, hb, rfl⟩
    · have : paths = false := by simpa using hp
      simp [this, hnr this]
  · apply or_congr_right
    unfold RowS
    by_cases hp : paths = true
    · obtain ⟨-, hm, hc⟩ := hr hp
      simp only [hp, true_and]
      constructor
      · rintro ⟨g, hg, rfl, hb⟩; exact ((hm g hg).2.mp hb)
      · intro hs
        obtain ⟨b, hb⟩ := hc ns (secondaryAt_failsAt hs)
        exact ⟨_, hb, rfl, ((hm _ hb).2.mpr hs)⟩
    · have : paths = false := by simpa using hp
      simp [this, hnr this]

/-- The loop over the rows of a table, for the size of a unit. -/
theorem rr_size_rows (hL : Decide.leastType) (hTy : Decide.typedAs) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A) (d u t : Usize) (dl ml ul : Nat)
    (hd : NatRep d dl) (hu : NatRep u ul) (rd : ir.program.Definition)
    (hrd : rp.definitions.val[d.val]? = some rd) (D : Definition)
    (hDl : P.definitions[dl]? = some D) (tb : Table) (htb : tb ∈ D.tables)
    (rt : ir.program.Table) (hrt : rd.tables.val[t.val]? = some rt)
    (hrep : TableRep rp.exprs.nodes.val rt tb) (ann : plan.AnnRef)
    (hA : (∃ rw ∈ tb.rows, rw.name = ul) → AnnRefRep ra ann (A.size dl ml ul))
    (paths : Bool) (hTB : paths = true → ∀ rw ∈ tb.rows, rw.name = ul →
      ∃ t : Ann, Ann.Fits t rw.size ∧ t.size < nameLimit) (F0 S0 : List Nat → Prop) (Rb RD : Nat) (hRb : Rb + tb.rows.length ≤ RD)
    (hRD : RD < nameLimit) (r0 : Usize) (hr0 : r0.val ≤ tb.rows.length)
    (found0 : alloc.vec.Vec plan.ranking_reasons.Found) (any0 : Bool)
    (fs0 : List (List Nat × Bool)) (hf0 : FoundRep found0.val fs0) (hAgg0 : Agg fs0 F0 S0)
    (hlen0 : found0.val.length ≤ (Rb + r0.val) * (nameLimit - 1)) :
    plan.ranking_reasons.size_reasons_of_loop0_loop0 rp.exprs rp.definitions rp.measures rp.root ra
      d u ann paths found0 any0 t r0 ⦃ r =>
      ∃ fs, FoundRep r.1.val fs ∧
        Agg fs (fun ns => F0 ns ∨ ∃ j, r0.val ≤ j ∧ ∃ rw, tb.rows[j]? = some rw ∧ rw.name = ul ∧
            RowF P A dl ml ul paths rw ns)
          (fun ns => S0 ns ∨ ∃ j, r0.val ≤ j ∧ ∃ rw, tb.rows[j]? = some rw ∧ rw.name = ul ∧
            RowS P A dl ml ul paths rw ns) ∧
        (r.2 = true ↔ any0 = true ∨ ∃ j, r0.val ≤ j ∧ ∃ rw, tb.rows[j]? = some rw ∧ rw.name = ul) ∧
        r.1.val.length ≤ (Rb + tb.rows.length) * (nameLimit - 1) ⦄ := by
  have hlen : rt.rows.val.length = tb.rows.length := hrep.2.length_eq
  have hDmem : D ∈ P.definitions := List.mem_of_getElem? hDl
  have hW : nameLimit = 4294967296 := rfl
  have hmax := pl2_usize_max_64 hin.2.2.2.2.1.1
  unfold plan.ranking_reasons.size_reasons_of_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.ranking_reasons.Found × Bool × Usize) =>
      tb.rows.length - q.2.2.val)
    (inv := fun q => r0.val ≤ q.2.2.val ∧ q.2.2.val ≤ tb.rows.length ∧
      ∃ fs, FoundRep q.1.val fs ∧
        Agg fs (fun ns => F0 ns ∨ ∃ j, r0.val ≤ j ∧ j < q.2.2.val ∧ ∃ rw, tb.rows[j]? = some rw ∧
            rw.name = ul ∧ RowF P A dl ml ul paths rw ns)
          (fun ns => S0 ns ∨ ∃ j, r0.val ≤ j ∧ j < q.2.2.val ∧ ∃ rw, tb.rows[j]? = some rw ∧
            rw.name = ul ∧ RowS P A dl ml ul paths rw ns) ∧
        (q.2.1 = true ↔ any0 = true ∨ ∃ j, r0.val ≤ j ∧ j < q.2.2.val ∧ ∃ rw, tb.rows[j]? = some rw ∧
          rw.name = ul) ∧
        q.1.val.length ≤ (Rb + q.2.2.val) * (nameLimit - 1))
  · rintro ⟨found, any, r⟩ ⟨hr1, hr2, fs, hfs, hAgg, hany, hfl⟩
    simp only at hr1 hr2 hfs hAgg hany hfl ⊢
    unfold plan.ranking_reasons.size_reasons_of_loop0_loop0.body
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hrd]
    simp only [bind_ok]
    rw [vec_idx t hrt]
    simp only [bind_ok]
    by_cases hlt : r.val < tb.rows.length
    · have hlt' : r < alloc.vec.Vec.len rt.rows := (vec_len_lt rt.rows r).mpr (by omega)
      simp only [hlt', ↓reduceIte]
      obtain ⟨rw, hrw⟩ : ∃ rw, tb.rows[r.val]? = some rw :=
        ⟨tb.rows[r.val], List.getElem?_eq_getElem hlt⟩
      obtain ⟨rr, hrr, hrow⟩ := PremRow_of_rep hrep hrw
      rw [vec_idx r hrr]
      simp only [bind_ok]
      have hrmem : rw ∈ tb.rows := List.mem_of_getElem? hrw
      have hnm : rr.name = u ↔ rw.name = ul := by
        constructor
        · intro h; have := hrow.1.1; have := hu.1; rw [h] at *; omega
        · intro h; apply UScalar.eq_of_val_eq; have := hrow.1.1; have := hu.1; omega
      by_cases hname : rr.name = u
      · simp only [hname, ↓reduceIte]
        have hnmr : rw.name = ul := hnm.mp hname
        have hr0r : r0.val ≤ r.val := hr1
        have hsucc : ∀ (Q : UnitRow → Prop),
            (∃ j, r0.val ≤ j ∧ j < r.val + 1 ∧ ∃ rw', tb.rows[j]? = some rw' ∧ rw'.name = ul ∧ Q rw') ↔
            ((∃ j, r0.val ≤ j ∧ j < r.val ∧ ∃ rw', tb.rows[j]? = some rw' ∧ rw'.name = ul ∧ Q rw') ∨
              Q rw) := by
          intro Q
          constructor
          · rintro ⟨j, hj1, hj2, rw', hrw', hn', hq⟩
            by_cases hjr : j = r.val
            · subst hjr
              rw [hrw] at hrw'; cases hrw'
              exact Or.inr hq
            · exact Or.inl ⟨j, hj1, by omega, rw', hrw', hn', hq⟩
          · rintro (⟨j, hj1, hj2, rw', hrw', hn', hq⟩ | hq)
            · exact ⟨j, hj1, by omega, rw', hrw', hn', hq⟩
            · exact ⟨r.val, hr0r, by omega, rw, hrw, hnmr, hq⟩
        have hRr : Rb + r.val + 1 ≤ RD := by omega
        have hb : (Rb + r.val) * (nameLimit - 1) ≤ (nameLimit - 2) * (nameLimit - 1) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [hW] at hb
        by_cases hp : paths = true
        · subst hp
          simp only [↓reduceIte]
          obtain ⟨tt, htt, htts⟩ := hTB rfl rw hrmem hnmr
          have hHE := SC.hasExpr_row hDmem htb hrmem
          step with rr_rank_paths hL hTy hin hAll hd hrow.2 (hA ⟨rw, hrmem, hnmr⟩) hHE htt htts as
            ⟨here, fsr, hfr, hRO, hidx, hl⟩
          have hcap : found.val.length + (here.deref.val.length - (0#usize).val) < Usize.max := by
            rw [scopeA_deref_val]
            have h4 : (0#usize).val = 0 := rfl
            rw [h4, hW] at *
            omega
          unfold plan.ranking_reasons.add_found
          step with rr_add_found_loop here.deref found 0#usize (by simp) hcap as ⟨found1, hf1⟩
          step as ⟨r1, hr1'⟩
          have hfs1 := hf1 fs hfs
          have hmapeq : (here.deref.val.drop (0#usize).val).map
              (fun g => (g.path.val.map (·.val), g.secondary)) = fsr := by
            have h4 : (0#usize).val = 0 := rfl
            rw [h4, List.drop_zero, scopeA_deref_val]
            exact hfr
          have hfs1' : FoundRep found1.val (addFound fs fsr) := by rw [← hmapeq]; exact hfs1
          have hagg := rr_row_join (dl := dl) (ml := ml) (ul := ul) (paths := true) (rw := rw) hAgg
            (fun _ => hRO) (fun h => absurd h (by decide))
          have hF : ∀ ns, ((F0 ns ∨ ∃ j, r0.val ≤ j ∧ j < r.val ∧ ∃ rw', tb.rows[j]? = some rw' ∧
              rw'.name = ul ∧ RowF P A dl ml ul true rw' ns) ∨ RowF P A dl ml ul true rw ns) ↔
              (F0 ns ∨ ∃ j, r0.val ≤ j ∧ j < r1.val ∧ ∃ rw', tb.rows[j]? = some rw' ∧
              rw'.name = ul ∧ RowF P A dl ml ul true rw' ns) := by
            intro ns
            rw [hr1', or_assoc, ← hsucc (fun rw' => RowF P A dl ml ul true rw' ns)]
          have hS : ∀ ns, ((S0 ns ∨ ∃ j, r0.val ≤ j ∧ j < r.val ∧ ∃ rw', tb.rows[j]? = some rw' ∧
              rw'.name = ul ∧ RowS P A dl ml ul true rw' ns) ∨ RowS P A dl ml ul true rw ns) ↔
              (S0 ns ∨ ∃ j, r0.val ≤ j ∧ j < r1.val ∧ ∃ rw', tb.rows[j]? = some rw' ∧
              rw'.name = ul ∧ RowS P A dl ml ul true rw' ns) := by
            intro ns
            rw [hr1', or_assoc, ← hsucc (fun rw' => RowS P A dl ml ul true rw' ns)]
          have hAny : (true = true ↔ any0 = true ∨ ∃ j, r0.val ≤ j ∧ j < r1.val ∧
              ∃ rw', tb.rows[j]? = some rw' ∧ rw'.name = ul) :=
            ⟨fun _ => Or.inr ⟨r.val, hr0r, by omega, rw, hrw, hnmr⟩, fun _ => rfl⟩
          have hLen : found1.val.length ≤ (Rb + r1.val) * (nameLimit - 1) := by
            have h1 := congrArg List.length hfs1'
            simp only [List.length_map] at h1
            have h2 := length_addFound_le fsr fs
            have h3 := congrArg List.length hfs
            have h4 := congrArg List.length hfr
            simp only [List.length_map] at h3 h4
            have h5 : (Rb + r1.val) * (nameLimit - 1) =
                (Rb + r.val) * (nameLimit - 1) + (nameLimit - 1) := by
              rw [hr1', ← Nat.succ_mul]; congr 1
            have h6 : here.val.length < nameLimit := hl
            have h7 : (nameLimit - 1) ≥ fsr.length := by omega
            omega
          exact ⟨by omega, by omega, ⟨_, hfs1', hagg.congr hF hS, by simpa using hAny, hLen⟩, by omega⟩
        · have hpf : paths = false := by simpa using hp
          subst hpf
          simp only [Bool.false_eq_true, ↓reduceIte]
          step as ⟨r1, hr1'⟩
          have hRF : ∀ (rw' : UnitRow) (ns : List Nat), ¬ RowF P A dl ml ul false rw' ns :=
            fun _ _ h => by cases h.1
          have hRS : ∀ (rw' : UnitRow) (ns : List Nat), ¬ RowS P A dl ml ul false rw' ns :=
            fun _ _ h => by cases h.1
          have hF : ∀ ns, (F0 ns ∨ ∃ j, r0.val ≤ j ∧ j < r.val ∧ ∃ rw', tb.rows[j]? = some rw' ∧
              rw'.name = ul ∧ RowF P A dl ml ul false rw' ns) ↔
              (F0 ns ∨ ∃ j, r0.val ≤ j ∧ j < r1.val ∧ ∃ rw', tb.rows[j]? = some rw' ∧
              rw'.name = ul ∧ RowF P A dl ml ul false rw' ns) := by
            intro ns
            rw [hr1', hsucc (fun rw' => RowF P A dl ml ul false rw' ns), ← or_assoc]
            exact ⟨fun h => Or.inl h, fun h => h.elim id (fun h => absurd h (hRF _ _))⟩
          have hS : ∀ ns, (S0 ns ∨ ∃ j, r0.val ≤ j ∧ j < r.val ∧ ∃ rw', tb.rows[j]? = some rw' ∧
              rw'.name = ul ∧ RowS P A dl ml ul false rw' ns) ↔
              (S0 ns ∨ ∃ j, r0.val ≤ j ∧ j < r1.val ∧ ∃ rw', tb.rows[j]? = some rw' ∧
              rw'.name = ul ∧ RowS P A dl ml ul false rw' ns) := by
            intro ns
            rw [hr1', hsucc (fun rw' => RowS P A dl ml ul false rw' ns), ← or_assoc]
            exact ⟨fun h => Or.inl h, fun h => h.elim id (fun h => absurd h (hRS _ _))⟩
          have hAny : (true = true ↔ any0 = true ∨ ∃ j, r0.val ≤ j ∧ j < r1.val ∧
              ∃ rw', tb.rows[j]? = some rw' ∧ rw'.name = ul) :=
            ⟨fun _ => Or.inr ⟨r.val, hr0r, by omega, rw, hrw, hnmr⟩, fun _ => rfl⟩
          have hLen : (Rb + r.val) * (nameLimit - 1) ≤ (Rb + r1.val) * (nameLimit - 1) :=
            Nat.mul_le_mul_right _ (by omega)
          exact ⟨by omega, by omega, ⟨fs, hfs, hAgg.congr hF hS, by simpa using hAny, by omega⟩, by omega⟩
      · simp only [hname, ↓reduceIte]
        step as ⟨r1, hr1'⟩
        refine ⟨by omega, by omega, ⟨fs, hfs, hAgg.congr (fun ns => ?_) (fun ns => ?_), ?_, ?_⟩, by omega⟩
        · constructor
          · rintro (h | ⟨j, hj1, hj2, rw', hrw', hn', hE⟩)
            · exact Or.inl h
            · exact Or.inr ⟨j, hj1, by omega, rw', hrw', hn', hE⟩
          · rintro (h | ⟨j, hj1, hj2, rw', hrw', hn', hE⟩)
            · exact Or.inl h
            · by_cases hjr : j = r.val
              · subst hjr
                rw [hrw] at hrw'; cases hrw'
                exact absurd (hnm.mpr hn') hname
              · exact Or.inr ⟨j, hj1, by omega, rw', hrw', hn', hE⟩
        · constructor
          · rintro (h | ⟨j, hj1, hj2, rw', hrw', hn', hE⟩)
            · exact Or.inl h
            · exact Or.inr ⟨j, hj1, by omega, rw', hrw', hn', hE⟩
          · rintro (h | ⟨j, hj1, hj2, rw', hrw', hn', hE⟩)
            · exact Or.inl h
            · by_cases hjr : j = r.val
              · subst hjr
                rw [hrw] at hrw'; cases hrw'
                exact absurd (hnm.mpr hn') hname
              · exact Or.inr ⟨j, hj1, by omega, rw', hrw', hn', hE⟩
        · rw [hany]
          constructor
          · rintro (h | ⟨j, hj1, hj2, rw', hrw', hn'⟩)
            · exact Or.inl h
            · exact Or.inr ⟨j, hj1, by omega, rw', hrw', hn'⟩
          · rintro (h | ⟨j, hj1, hj2, rw', hrw', hn'⟩)
            · exact Or.inl h
            · by_cases hjr : j = r.val
              · subst hjr
                rw [hrw] at hrw'; cases hrw'
                exact absurd (hnm.mpr hn') hname
              · exact Or.inr ⟨j, hj1, by omega, rw', hrw', hn'⟩
        · have : (Rb + r.val) * (nameLimit - 1) ≤ (Rb + r1.val) * (nameLimit - 1) := by
            apply Nat.mul_le_mul_right; omega
          omega
    · have hlt' : ¬ r < alloc.vec.Vec.len rt.rows := fun h => hlt (by
        have := (vec_len_lt rt.rows r).mp h; omega)
      simp only [hlt', ↓reduceIte, spec_ok]
      have hrl : r.val = tb.rows.length := by omega
      refine ⟨fs, hfs, hAgg.congr (fun ns => ?_) (fun ns => ?_), ?_, by rw [← hrl]; exact hfl⟩
      · constructor
        · rintro (h | ⟨j, hj1, hj2, rw', hrw', hn', hE⟩)
          · exact Or.inl h
          · exact Or.inr ⟨j, hj1, rw', hrw', hn', hE⟩
        · rintro (h | ⟨j, hj1, rw', hrw', hn', hE⟩)
          · exact Or.inl h
          · exact Or.inr ⟨j, hj1, by rw [hrl]; exact (List.getElem?_eq_some_iff.mp hrw').1, rw',
              hrw', hn', hE⟩
      · constructor
        · rintro (h | ⟨j, hj1, hj2, rw', hrw', hn', hE⟩)
          · exact Or.inl h
          · exact Or.inr ⟨j, hj1, rw', hrw', hn', hE⟩
        · rintro (h | ⟨j, hj1, rw', hrw', hn', hE⟩)
          · exact Or.inl h
          · exact Or.inr ⟨j, hj1, by rw [hrl]; exact (List.getElem?_eq_some_iff.mp hrw').1, rw',
              hrw', hn', hE⟩
      · rw [hany]
        constructor
        · rintro (h | ⟨j, hj1, hj2, rw', hrw', hn'⟩)
          · exact Or.inl h
          · exact Or.inr ⟨j, hj1, rw', hrw', hn'⟩
        · rintro (h | ⟨j, hj1, rw', hrw', hn'⟩)
          · exact Or.inl h
          · exact Or.inr ⟨j, hj1, by rw [hrl]; exact (List.getElem?_eq_some_iff.mp hrw').1, rw',
              hrw', hn'⟩
  · refine ⟨le_refl _, hr0, fs0, hf0, hAgg0.congr (fun ns => ?_) (fun ns => ?_), ?_, hlen0⟩
    · constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨j, hj1, hj2, -⟩)
        · exact h
        · exact absurd hj2 (by dsimp only; omega)
    · constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨j, hj1, hj2, -⟩)
        · exact h
        · exact absurd hj2 (by dsimp only; omega)
    · constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨j, hj1, hj2, -⟩)
        · exact h
        · exact absurd hj2 (by dsimp only; omega)


/-- The rows of the tables before `t`. -/
def rowsBefore (D : Definition) (t : Nat) : Nat := ((D.tables.take t).map fun tb => tb.rows.length).sum

theorem rowsBefore_succ {D : Definition} {t : Nat} {tb : Table} (h : D.tables[t]? = some tb) :
    rowsBefore D (t + 1) = rowsBefore D t + tb.rows.length := by
  unfold rowsBefore
  rw [List.take_add_one, h]
  simp

theorem rowsBefore_le (D : Definition) (t : Nat) :
    rowsBefore D t ≤ (D.tables.map fun tb => tb.rows.length).sum := by
  unfold rowsBefore
  conv_rhs => rw [← List.take_append_drop t D.tables]
  rw [List.map_append, List.sum_append]
  omega

/-- The loop over the tables of the definition, for the size of a unit. -/
theorem rr_size_tables (hL : Decide.leastType) (hTy : Decide.typedAs) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A) (d m u : Usize) (dl ml ul : Nat)
    (hd : NatRep d dl) (hm : NatRep m ml) (hu : NatRep u ul) (rd : ir.program.Definition)
    (hrd : rp.definitions.val[d.val]? = some rd) (D : Definition)
    (hDl : P.definitions[dl]? = some D) (hdr : DefRep rp.exprs.nodes.val rd D) (ann : plan.AnnRef)
    (hA : (∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul) →
      AnnRefRep ra ann (A.size dl ml ul))
    (hRD : (D.tables.map fun tb => tb.rows.length).sum < nameLimit)
    (paths : Bool) (hTB : paths = true → ∀ tb ∈ D.tables, tb.measure = ml → ∀ rw ∈ tb.rows,
      rw.name = ul → ∃ t : Ann, Ann.Fits t rw.size ∧ t.size < nameLimit) (F0 S0 : List Nat → Prop) (t0 : Usize) (ht0 : t0.val ≤ D.tables.length)
    (found0 : alloc.vec.Vec plan.ranking_reasons.Found) (any0 : Bool)
    (fs0 : List (List Nat × Bool)) (hf0 : FoundRep found0.val fs0) (hAgg0 : Agg fs0 F0 S0)
    (hlen0 : found0.val.length ≤ rowsBefore D t0.val * (nameLimit - 1)) :
    plan.ranking_reasons.size_reasons_of_loop0 rp ra d m u ann paths found0 any0 t0 ⦃ r =>
      ∃ fs, FoundRep r.1.val fs ∧
        Agg fs (fun ns => F0 ns ∨ ∃ i, t0.val ≤ i ∧ ∃ tb, D.tables[i]? = some tb ∧
            tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul ∧ RowF P A dl ml ul paths rw ns)
          (fun ns => S0 ns ∨ ∃ i, t0.val ≤ i ∧ ∃ tb, D.tables[i]? = some tb ∧
            tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul ∧ RowS P A dl ml ul paths rw ns) ∧
        (r.2 = true ↔ any0 = true ∨ ∃ i, t0.val ≤ i ∧ ∃ tb, D.tables[i]? = some tb ∧
            tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul) ⦄ := by
  have hlen : rd.tables.val.length = D.tables.length := hdr.2.2.length_eq
  have hDmem : D ∈ P.definitions := List.mem_of_getElem? hDl
  unfold plan.ranking_reasons.size_reasons_of_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.ranking_reasons.Found × Bool × Usize) =>
      D.tables.length - q.2.2.val)
    (inv := fun q => t0.val ≤ q.2.2.val ∧ q.2.2.val ≤ D.tables.length ∧
      ∃ fs, FoundRep q.1.val fs ∧
        Agg fs (fun ns => F0 ns ∨ ∃ i, t0.val ≤ i ∧ i < q.2.2.val ∧ ∃ tb, D.tables[i]? = some tb ∧
            tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul ∧ RowF P A dl ml ul paths rw ns)
          (fun ns => S0 ns ∨ ∃ i, t0.val ≤ i ∧ i < q.2.2.val ∧ ∃ tb, D.tables[i]? = some tb ∧
            tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul ∧ RowS P A dl ml ul paths rw ns) ∧
        (q.2.1 = true ↔ any0 = true ∨ ∃ i, t0.val ≤ i ∧ i < q.2.2.val ∧ ∃ tb, D.tables[i]? = some tb ∧
            tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul) ∧
        q.1.val.length ≤ rowsBefore D q.2.2.val * (nameLimit - 1))
  · rintro ⟨found, any, t⟩ ⟨ht1, ht2, fs, hfs, hAgg, hany, hfl⟩
    simp only at ht1 ht2 hfs hAgg hany hfl ⊢
    unfold plan.ranking_reasons.size_reasons_of_loop0.body
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hrd]
    simp only [bind_ok]
    by_cases hlt : t.val < D.tables.length
    · have hlt' : t < alloc.vec.Vec.len rd.tables := (vec_len_lt rd.tables t).mpr (by omega)
      simp only [hlt', ↓reduceIte]
      obtain ⟨tb, htb⟩ : ∃ tb, D.tables[t.val]? = some tb :=
        ⟨D.tables[t.val], List.getElem?_eq_getElem hlt⟩
      obtain ⟨rt, hrt, hrep⟩ := PremTable_of_rep hdr htb
      rw [vec_idx t hrt]
      simp only [bind_ok]
      have htmem : tb ∈ D.tables := List.mem_of_getElem? htb
      have hmeq : rt.measure = m ↔ tb.measure = ml := by
        constructor
        · intro h; have := hrep.1.1; have := hm.1; rw [h] at *; omega
        · intro h; apply UScalar.eq_of_val_eq; have := hrep.1.1; have := hm.1; omega
      have hrb := rowsBefore_succ htb
      have hrb2 := rowsBefore_le D (t.val + 1)
      have hW : nameLimit = 4294967296 := rfl
      by_cases hmm : rt.measure = m
      · simp only [hmm, ↓reduceIte]
        have hmt := hmeq.mp hmm
        have hrows := rr_size_rows hL hTy hin hAll d u t dl ml ul hd hu rd hrd D hDl tb htmem rt hrt
          hrep ann (fun h => hA ⟨tb, htmem, hmt, h⟩)
          paths (fun hp rw hrw hn => hTB hp tb htmem hmt rw hrw hn) _ _
          (RD := (D.tables.map fun tb => tb.rows.length).sum) (Rb := rowsBefore D t.val)
          (by omega) hRD 0#usize (by simp) found any fs hfs hAgg (by simp; omega)
        step with hrows as ⟨found1, any1, fs1, hfs1, hAgg1, hany1, hlen1⟩
        step as ⟨t1, ht1'⟩
        have hrowsEx : ∀ (Q : UnitRow → Prop),
            (∃ j, (0#usize).val ≤ j ∧ ∃ rw', tb.rows[j]? = some rw' ∧ rw'.name = ul ∧ Q rw') ↔
            ∃ rw ∈ tb.rows, rw.name = ul ∧ Q rw := by
          intro Q
          constructor
          · rintro ⟨j, -, rw', hrw', hn', hq⟩
            exact ⟨rw', List.mem_of_getElem? hrw', hn', hq⟩
          · rintro ⟨rw', hrw', hn', hq⟩
            obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hrw'
            exact ⟨j, by simp, rw', hj, hn', hq⟩
        have hsuccT : ∀ (Q : Table → Prop),
            (∃ i, t0.val ≤ i ∧ i < t1.val ∧ ∃ tb', D.tables[i]? = some tb' ∧ tb'.measure = ml ∧ Q tb') ↔
            ((∃ i, t0.val ≤ i ∧ i < t.val ∧ ∃ tb', D.tables[i]? = some tb' ∧ tb'.measure = ml ∧
              Q tb') ∨ Q tb) := by
          intro Q
          constructor
          · rintro ⟨i, hi1, hi2, tb', htb', hm', hq⟩
            by_cases hit : i = t.val
            · subst hit
              rw [htb] at htb'; cases htb'
              exact Or.inr hq
            · exact Or.inl ⟨i, hi1, by omega, tb', htb', hm', hq⟩
          · rintro (⟨i, hi1, hi2, tb', htb', hm', hq⟩ | hq)
            · exact ⟨i, hi1, by omega, tb', htb', hm', hq⟩
            · exact ⟨t.val, ht1, by omega, tb, htb, hmt, hq⟩
        have hF : ∀ ns, ((F0 ns ∨ ∃ i, t0.val ≤ i ∧ i < t.val ∧ ∃ tb', D.tables[i]? = some tb' ∧
            tb'.measure = ml ∧ ∃ rw ∈ tb'.rows, rw.name = ul ∧ RowF P A dl ml ul paths rw ns) ∨
            ∃ j, (0#usize).val ≤ j ∧ ∃ rw', tb.rows[j]? = some rw' ∧ rw'.name = ul ∧
              RowF P A dl ml ul paths rw' ns) ↔
            (F0 ns ∨ ∃ i, t0.val ≤ i ∧ i < t1.val ∧ ∃ tb', D.tables[i]? = some tb' ∧
            tb'.measure = ml ∧ ∃ rw ∈ tb'.rows, rw.name = ul ∧ RowF P A dl ml ul paths rw ns) := by
          intro ns
          constructor
          · rintro ((h | ⟨i, hi1, hi2, tb', htb', hm', rw', hrw', hn', hq⟩) | ⟨j, -, rw', hrw', hn', hq⟩)
            · exact Or.inl h
            · exact Or.inr ⟨i, hi1, by omega, tb', htb', hm', rw', hrw', hn', hq⟩
            · exact Or.inr ⟨t.val, ht1, by omega, tb, htb, hmt, rw', List.mem_of_getElem? hrw', hn', hq⟩
          · rintro (h | ⟨i, hi1, hi2, tb', htb', hm', rw', hrw', hn', hq⟩)
            · exact Or.inl (Or.inl h)
            · by_cases hit : i = t.val
              · subst hit
                rw [htb] at htb'; cases htb'
                obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hrw'
                exact Or.inr ⟨j, by simp, rw', hj, hn', hq⟩
              · exact Or.inl (Or.inr ⟨i, hi1, by omega, tb', htb', hm', rw', hrw', hn', hq⟩)
        have hS : ∀ ns, ((S0 ns ∨ ∃ i, t0.val ≤ i ∧ i < t.val ∧ ∃ tb', D.tables[i]? = some tb' ∧
            tb'.measure = ml ∧ ∃ rw ∈ tb'.rows, rw.name = ul ∧ RowS P A dl ml ul paths rw ns) ∨
            ∃ j, (0#usize).val ≤ j ∧ ∃ rw', tb.rows[j]? = some rw' ∧ rw'.name = ul ∧
              RowS P A dl ml ul paths rw' ns) ↔
            (S0 ns ∨ ∃ i, t0.val ≤ i ∧ i < t1.val ∧ ∃ tb', D.tables[i]? = some tb' ∧
            tb'.measure = ml ∧ ∃ rw ∈ tb'.rows, rw.name = ul ∧ RowS P A dl ml ul paths rw ns) := by
          intro ns
          constructor
          · rintro ((h | ⟨i, hi1, hi2, tb', htb', hm', rw', hrw', hn', hq⟩) | ⟨j, -, rw', hrw', hn', hq⟩)
            · exact Or.inl h
            · exact Or.inr ⟨i, hi1, by omega, tb', htb', hm', rw', hrw', hn', hq⟩
            · exact Or.inr ⟨t.val, ht1, by omega, tb, htb, hmt, rw', List.mem_of_getElem? hrw', hn', hq⟩
          · rintro (h | ⟨i, hi1, hi2, tb', htb', hm', rw', hrw', hn', hq⟩)
            · exact Or.inl (Or.inl h)
            · by_cases hit : i = t.val
              · subst hit
                rw [htb] at htb'; cases htb'
                obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hrw'
                exact Or.inr ⟨j, by simp, rw', hj, hn', hq⟩
              · exact Or.inl (Or.inr ⟨i, hi1, by omega, tb', htb', hm', rw', hrw', hn', hq⟩)
        have hAny : (any1 = true ↔ any0 = true ∨ ∃ i, t0.val ≤ i ∧ i < t1.val ∧ ∃ tb', D.tables[i]? = some tb' ∧
            tb'.measure = ml ∧ ∃ rw ∈ tb'.rows, rw.name = ul) := by
          constructor
          · intro h
            rcases hany1.mp h with h | ⟨j, -, rw', hrw', hn'⟩
            · rcases hany.mp h with h | ⟨i, hi1, hi2, hi3⟩
              · exact Or.inl h
              · exact Or.inr ⟨i, hi1, by omega, hi3⟩
            · exact Or.inr ⟨t.val, ht1, by omega, tb, htb, hmt, rw', List.mem_of_getElem? hrw', hn'⟩
          · rintro (h | ⟨i, hi1, hi2, tb', htb', hm', rw', hrw', hn'⟩)
            · exact hany1.mpr (Or.inl (hany.mpr (Or.inl h)))
            · by_cases hit : i = t.val
              · subst hit
                rw [htb] at htb'; cases htb'
                obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hrw'
                exact hany1.mpr (Or.inr ⟨j, by simp, rw', hj, hn'⟩)
              · exact hany1.mpr (Or.inl (hany.mpr (Or.inr ⟨i, hi1, by omega, tb', htb', hm', rw', hrw', hn'⟩)))
        refine ⟨by omega, by omega, ⟨fs1, hfs1, hAgg1.congr hF hS, hAny, ?_⟩, by omega⟩
        have h1 : rowsBefore D t1.val = rowsBefore D t.val + tb.rows.length := by
          rw [ht1']; exact hrb
        rw [h1]
        exact hlen1
      · simp only [hmm, ↓reduceIte]
        step as ⟨t1, ht1'⟩
        have hnmt : tb.measure ≠ ml := fun h => hmm (hmeq.mpr h)
        have hX : ∀ (Q : Table → Prop),
            (∃ i, t0.val ≤ i ∧ i < t.val ∧ ∃ tb', D.tables[i]? = some tb' ∧ tb'.measure = ml ∧ Q tb') ↔
            (∃ i, t0.val ≤ i ∧ i < t1.val ∧ ∃ tb', D.tables[i]? = some tb' ∧ tb'.measure = ml ∧ Q tb') := by
          intro Q
          constructor
          · rintro ⟨i, hi1, hi2, r⟩; exact ⟨i, hi1, by omega, r⟩
          · rintro ⟨i, hi1, hi2, tb', htb', hm', hq⟩
            by_cases hit : i = t.val
            · subst hit
              rw [htb] at htb'; cases htb'
              exact absurd hm' hnmt
            · exact ⟨i, hi1, by omega, tb', htb', hm', hq⟩
        have h1 : rowsBefore D t1.val = rowsBefore D t.val + tb.rows.length := by
          rw [ht1']; exact hrb
        refine ⟨by omega, by omega, ⟨fs, hfs, hAgg.congr (fun ns => ?_) (fun ns => ?_), ?_, ?_⟩, by omega⟩
        · rw [hX (fun tb' => ∃ rw ∈ tb'.rows, rw.name = ul ∧ RowF P A dl ml ul paths rw ns)]
        · rw [hX (fun tb' => ∃ rw ∈ tb'.rows, rw.name = ul ∧ RowS P A dl ml ul paths rw ns)]
        · rw [hany, hX (fun tb' => ∃ rw ∈ tb'.rows, rw.name = ul)]
        · rw [h1]
          have : rowsBefore D t.val * (nameLimit - 1) ≤
              (rowsBefore D t.val + tb.rows.length) * (nameLimit - 1) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
    · have hlt' : ¬ t < alloc.vec.Vec.len rd.tables := fun h => hlt (by
        have := (vec_len_lt rd.tables t).mp h; omega)
      simp only [hlt', ↓reduceIte, spec_ok]
      have htl : t.val = D.tables.length := by omega
      have hY : ∀ (Q : Table → Prop),
          (∃ i, t0.val ≤ i ∧ i < t.val ∧ ∃ tb', D.tables[i]? = some tb' ∧ tb'.measure = ml ∧ Q tb') ↔
          (∃ i, t0.val ≤ i ∧ ∃ tb', D.tables[i]? = some tb' ∧ tb'.measure = ml ∧ Q tb') := by
        intro Q
        constructor
        · rintro ⟨i, hi1, -, r⟩; exact ⟨i, hi1, r⟩
        · rintro ⟨i, hi1, tb', htb', hm', hq⟩
          exact ⟨i, hi1, by rw [htl]; exact (List.getElem?_eq_some_iff.mp htb').1, tb', htb', hm', hq⟩
      refine ⟨fs, hfs, hAgg.congr (fun ns => ?_) (fun ns => ?_), ?_⟩
      · rw [hY (fun tb' => ∃ rw ∈ tb'.rows, rw.name = ul ∧ RowF P A dl ml ul paths rw ns)]
      · rw [hY (fun tb' => ∃ rw ∈ tb'.rows, rw.name = ul ∧ RowS P A dl ml ul paths rw ns)]
      · rw [hany, hY (fun tb' => ∃ rw ∈ tb'.rows, rw.name = ul)]
  · refine ⟨le_refl _, ht0, fs0, hf0, hAgg0.congr (fun ns => ?_) (fun ns => ?_), ?_, hlen0⟩
    · constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨i, hi1, hi2, -⟩)
        · exact h
        · exact absurd hi2 (by dsimp only; omega)
    · constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨i, hi1, hi2, -⟩)
        · exact h
        · exact absurd hi2 (by dsimp only; omega)
    · constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨i, hi1, hi2, -⟩)
        · exact h
        · exact absurd hi2 (by dsimp only; omega)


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


/-- `size_ann`, at a spot that has a row. -/
theorem rr_size_ann {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hin : PlanInputs rp ra P A) (d m u : Usize) (dl ml ul : Nat)
    (hd : NatRep d dl) (hm : NatRep m ml) (hu : NatRep u ul) (D : Definition)
    (hDl : P.definitions[dl]? = some D) :
    plan.size_ann ra d m u ⦃ ann => (∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows,
      rw.name = ul) → AnnRefRep ra ann (A.size dl ml ul) ⦄ := by
  by_cases hex : ∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul
  · obtain ⟨tb, htb, hmt, rw', hrw', hn⟩ := hex
    refine spec_mono (SC.size_ann_rep hin hDl htb hrw' d m u hd.1 (by rw [hm.1, hmt])
      (by rw [hu.1, hn])) ?_
    intro ann hann _
    rw [hmt, hn] at hann
    exact hann
  · exact spec_mono (PremSizeAnn_spec ra d m u) (fun r _ h => absurd h hex)

/-- The path of a failure is a path of the evidence. -/
theorem rr_walk_follow {P : Program} :
    ∀ (ns : List Nat) (c : Scope × List (Nat × Nat)) (n : Expr × Ann) (c' : Scope × List (Nat × Nat))
      (n' : Expr × Ann), Walk P.RankStep ns c n c' n' → SC.follow SC.annKids ns n.2 = some n'.2
  | [], c, n, c', n', h => by obtain ⟨rfl, rfl⟩ := h; rfl
  | i :: ns, c, n, c', n', h => by
    obtain ⟨c1, n1, hs, hw⟩ := h
    have := rr_walk_follow ns c1 n1 c' n' hw
    simp only [SC.follow, SC.annKids, hs.2.1, Option.bind_some]
    exact this

theorem rr_failsAt_follow {P : Program} {A : Annotations} {Γ : Scope} {e : Expr} {a : Ann}
    {ns : List Nat} (h : Ranked.FailsAt P A Γ e a ns) : (SC.follow SC.annKids ns a).isSome := by
  obtain ⟨-, c, n, hw, -⟩ := h
  rw [rr_walk_follow ns _ _ _ _ hw]
  rfl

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

theorem rr_found_idx {fs : List (List Nat × Bool)} {F S : List Nat → Prop} {g : List Nat × Bool}
    (h : Agg fs F S) (hg : g ∈ fs) : F g.1 := (h.2.1 g hg).1

/-- `size_reasons_of`. -/
theorem rr_size_reasons_of (hL : Decide.leastType) (hTy : Decide.typedAs)
    {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A) (sh : plan.Shared)
    (hocc : List.Forall₂
      (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) sh.occs.val
      P.definitions.zipIdx)
    (d m u : Usize) (dl ml ul : Nat) (hd : NatRep d dl) (hm : NatRep m ml) (hu : NatRep u ul)
    (D : Definition) (hDl : P.definitions[dl]? = some D)
    (hRD : (D.tables.map fun tb => tb.rows.length).sum < nameLimit)
    (out : alloc.vec.Vec plan.reports.Report) (hout : out.val.length < 2 ^ 40) :
    plan.ranking_reasons.size_reasons_of rp ra (alloc.vec.Vec.deref sh.occs) (d, m, u) out ⦃ out' =>
      ∃ new, out'.val = out.val ++ new ∧ ∃ (U : Bool) (fs : List (List Nat × Bool)),
        RkOut (plan.reports.Spot.Size d m u) new U fs ∧
        (U = true ↔ (∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul) ∧
          ¬ (A.size dl ml ul).rank < A.unitRank dl ml ul) ∧
        Agg fs (fun ns => ¬ P.TooManyOccurrences A ∧ RkFit A D dl ml ul ∧ ∃ tb ∈ D.tables,
            tb.measure = ml ∧
            ∃ rw ∈ tb.rows, rw.name = ul ∧ Ranked.FailsAt P A ⟨dl, []⟩ rw.size (A.size dl ml ul) ns)
          (fun ns => ¬ P.TooManyOccurrences A ∧ RkFit A D dl ml ul ∧ ∃ tb ∈ D.tables,
            tb.measure = ml ∧
            ∃ rw ∈ tb.rows, rw.name = ul ∧ Ranked.SecondaryAt P A ⟨dl, []⟩ rw.size (A.size dl ml ul) ns) ⦄ := by
  have hbig := rk_nameLimit_lt hin
  have hmax := pl2_usize_max_64 hin.2.2.2.2.1.1
  unfold plan.ranking_reasons.size_reasons_of
  simp only
  obtain ⟨rd, hrd, hdr⟩ := forall₂_getElem?' hin.1.1 hDl
  have hrd' : rp.definitions.val[d.val]? = some rd := by rw [hd.1]; exact hrd
  step with rr_size_ann hin d m u dl ml ul hd hm hu D hDl as ⟨ann, hann⟩
  have hrcap : (rowPairsIn D ml ul).length < nameLimit := by
    have := rowPairsIn_length_le D ml ul
    omega
  obtain ⟨rows, hrowsE, hrows⟩ := PremSpec_ok (matching_rows_spec rp d m u rd D hrd' hdr
    (by rw [hm.1, hu.1]; unfold nameLimit at hrcap; omega))
  rw [hrowsE]
  simp only [bind_ok]
  rw [hm.1, hu.1] at hrows
  have hdrow : (alloc.vec.Vec.deref rows).val.map (fun p => (p.1.val, p.2.val)) =
      rowPairsIn D ml ul := by rw [deref_val]; exact hrows
  step with rr_too_many rp ra P A hin.1 sh hocc as ⟨b, hb⟩
  have hann0 : (∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul) →
      AnnRefRep ra ann (A.size dl ml ul) := fun ⟨tb, htb, hmt, rw, hrw, hn⟩ => hann tb htb hmt rw hrw hn
  obtain ⟨pb, hpbE, hpaths⟩ : ∃ pb : Bool, (if b = true then ok false else
      plan.typing_reasons.rows_fit rp ra d m u (alloc.vec.Vec.deref rows)) = ok pb ∧
      (pb = true ↔ ¬ P.TooManyOccurrences A ∧ RkFit A D dl ml ul) := by
    by_cases hbT : b = true
    · exact ⟨false, by simp [hbT], by simp [hb.mp hbT]⟩
    · obtain ⟨pb, hpb, hpbi⟩ := PremSpec_ok (rows_fit_spec hin d m u dl ml ul hd hm hu hDl hrd' hdr
        (alloc.vec.Vec.deref rows) hdrow)
      refine ⟨pb, by simp [hbT, hpb], ?_⟩
      rw [hpbi]
      exact ⟨fun h => ⟨fun hT => hbT (hb.mpr hT), h⟩, fun h => h.2⟩
  rw [hpbE]
  simp only [bind_ok]
  step with rr_size_tables hL hTy hin hAll d m u dl ml ul hd hm hu rd hrd' D hDl hdr ann hann0 hRD
    pb (fun hp tb htb hmt rw hrw hn => ⟨A.size dl ml ul, (hpaths.mp hp).2 tb htb hmt rw hrw hn, by
      have := annSize_ref_le hin.2.2.2.1 (hann0 ⟨tb, htb, hmt, rw, hrw, hn⟩)
      have h2 := ty_annSize_eq _ (A.size dl ml ul) le_rfl
      unfold nameLimit; omega⟩)
    (fun _ => False) (fun _ => False) 0#usize (by simp)
    (alloc.vec.Vec.new plan.ranking_reasons.Found) false [] (by simp [FoundRep, alloc.vec.Vec.new])
    ⟨List.Pairwise.nil, by simp, fun _ h => h.elim, fun _ h => h⟩ (by simp [alloc.vec.Vec.new])
    as ⟨found, any, fs, hfs, hAgg, hany⟩
  have hAgg' : Agg fs (fun ns => ¬ P.TooManyOccurrences A ∧ RkFit A D dl ml ul ∧ ∃ tb ∈ D.tables,
      tb.measure = ml ∧
      ∃ rw ∈ tb.rows, rw.name = ul ∧ Ranked.FailsAt P A ⟨dl, []⟩ rw.size (A.size dl ml ul) ns)
      (fun ns => ¬ P.TooManyOccurrences A ∧ RkFit A D dl ml ul ∧ ∃ tb ∈ D.tables,
      tb.measure = ml ∧
      ∃ rw ∈ tb.rows, rw.name = ul ∧ Ranked.SecondaryAt P A ⟨dl, []⟩ rw.size (A.size dl ml ul) ns) := by
    refine hAgg.congr (fun ns => ?_) (fun ns => ?_)
    · constructor
      · rintro (h | ⟨i, -, tb, htb, hmt, rw, hrw, hn, hp, hf⟩)
        · exact h.elim
        · exact ⟨(hpaths.mp hp).1, (hpaths.mp hp).2, tb, List.mem_of_getElem? htb, hmt, rw, hrw, hn, hf⟩
      · rintro ⟨hT, hFit, tb, htb, hmt, rw, hrw, hn, hf⟩
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp htb
        exact Or.inr ⟨i, by simp, tb, hi, hmt, rw, hrw, hn, hpaths.mpr ⟨hT, hFit⟩, hf⟩
    · constructor
      · rintro (h | ⟨i, -, tb, htb, hmt, rw, hrw, hn, hp, hf⟩)
        · exact h.elim
        · exact ⟨(hpaths.mp hp).1, (hpaths.mp hp).2, tb, List.mem_of_getElem? htb, hmt, rw, hrw, hn, hf⟩
      · rintro ⟨hT, hFit, tb, htb, hmt, rw, hrw, hn, hf⟩
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp htb
        exact Or.inr ⟨i, by simp, tb, hi, hmt, rw, hrw, hn, hpaths.mpr ⟨hT, hFit⟩, hf⟩
  have hanyx : any = true ↔ ∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul := by
    rw [hany]
    constructor
    · rintro (h | ⟨i, -, tb, htb, hmt, rw, hrw, hn⟩)
      · exact absurd h (by simp)
      · exact ⟨tb, List.mem_of_getElem? htb, hmt, rw, hrw, hn⟩
    · rintro ⟨tb, htb, hmt, rw, hrw, hn⟩
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp htb
      exact Or.inr ⟨i, by simp, tb, hi, hmt, rw, hrw, hn⟩
  have hann' : any = true → AnnRefRep ra ann (A.size dl ml ul) := fun h => hann0 (hanyx.mp h)
  have hidx : ∀ g ∈ fs, ∀ i ∈ g.1, i < nameLimit := by
    intro g hg i hi
    have hay : any = true := by
      obtain ⟨-, -, tb, htb, hmt, rw, hrw, hn, -⟩ := (hAgg'.2.1 g hg).1
      exact hanyx.mpr ⟨tb, htb, hmt, rw, hrw, hn⟩
    have hsz := annSize_ref_le hin.2.2.2.1 (hann' hay)
    obtain ⟨-, -, tb, -, -, rw, -, -, hf⟩ := (hAgg'.2.1 g hg).1
    have := rr_follow_idx g.1 _ (rr_failsAt_follow hf) i hi
    have hW : nameLimit = 4294967296 := rfl
    omega
  have hflen : found.val.length < nameLimit := by
    have hlen := congrArg List.length hfs
    simp only [List.length_map] at hlen
    by_cases hay : any = true
    · have hsz := annSize_ref_le hin.2.2.2.1 (hann' hay)
      have hnd : (fs.map (·.1)).Nodup := by
        rw [List.Nodup, List.pairwise_map]; exact hAgg'.1
      have := SC.paths_le (A.size dl ml ul) (fs.map (·.1)) hnd (fun q hq => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hq
        obtain ⟨-, -, tb, -, -, rw, -, -, hf⟩ := (hAgg'.2.1 g hg).1
        exact rr_failsAt_follow hf)
      simp only [List.length_map] at this
      have hW : nameLimit = 4294967296 := rfl
      omega
    · have : fs = [] := by
        rcases fs with _ | ⟨g, fs'⟩
        · rfl
        · exfalso
          obtain ⟨-, -, tb, htb, hmt, rw, hrw, hn, -⟩ := (hAgg'.2.1 g (by simp)).1
          exact hay (hanyx.mpr ⟨tb, htb, hmt, rw, hrw, hn⟩)
      subst this
      simp only [List.length_nil] at hlen
      have hW : nameLimit = 4294967296 := rfl
      omega
  step with rr_unit_step hAll d m u dl ml ul hd hm hu ann (A.size dl ml ul) any hann' out
    (by have : (2 : Nat) ^ 40 < Usize.max := by rw [hmax]; norm_num
        omega) as ⟨out1, U, hU1, hU2⟩
  have hcap : out1.val.length + (found.deref.val.length - (0#usize).val) < Usize.max := by
    rw [hU1, scopeA_deref_val]
    have h4 : (0#usize).val = 0 := rfl
    rw [h4]
    have hW : nameLimit = 4294967296 := rfl
    have hU : (if U then [unitRankReport (plan.reports.Spot.Size d m u)] else []).length ≤ 1 := by
      split <;> simp
    simp only [List.length_append, Nat.sub_zero]
    omega
  unfold plan.ranking_reasons.push_found
  step with rr_push_found_loop (plan.reports.Spot.Size d m u) found.deref out1 0#usize (by simp) hcap
    as ⟨out', hout'⟩
  have hout2 : out'.val = out.val ++ ((if U then [unitRankReport (plan.reports.Spot.Size d m u)]
      else []) ++ found.val.map (mkRankReport (plan.reports.Spot.Size d m u))) := by
    rw [hout', hU1, List.append_assoc, List.drop_zero, scopeA_deref_val]
    rfl
  refine ⟨_, hout2, U, fs, ⟨found.val, hfs, ?_, rfl⟩, ?_, hAgg'⟩
  · intro g hg i hi
    have hmem' : (g.path.val.map (·.val), g.secondary) ∈ fs := by
      rw [← hfs]; exact List.mem_map.mpr ⟨g, hg, rfl⟩
    exact hidx _ hmem' i.val (List.mem_map.mpr ⟨i, hi, rfl⟩)
  · rw [hU2, hanyx]

end Lemma.Link
