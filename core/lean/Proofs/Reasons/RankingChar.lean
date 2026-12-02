module
public import Proofs.Reasons.RankingReasons
public import Proofs.Reports.FailsComplete

/-! The reports of the kind ranking that `Reports` holds at a member or at the size of a unit, from
the failures that the walk finds. -/

@[expose] public section

namespace Lemma.Link

open Aeneas Aeneas.Std Lemma.Ir Lemma.Proofs Classical

theorem rk_member_char {P : Program} {A : Annotations} {L : Limits} {dl ll : Nat} {D : Definition}
    (hDl : P.definitions[dl]? = some D) {fs : List (List Nat × Bool)}
    (h : (∃ m, D.member ll = some m ∧ ¬ P.TooManyOccurrences A ∧ Ann.Fits (A.member dl ll) m.expr ∧
          RankOut P A dl m.expr (A.member dl ll) fs) ∨
        (fs = [] ∧ (D.member ll = none ∨ P.TooManyOccurrences A ∨
          ∃ m, D.member ll = some m ∧ ¬ Ann.Fits (A.member dl ll) m.expr))) (x : Report) :
    (x ∈ Reports P A L ∧ x.spot = .member dl ll ∧ x.kind = .ranking) ↔
      ∃ ns b, (ns, b) ∈ fs ∧ x = ⟨.member dl ll, .ranking, .rank ns, b⟩ := by
  obtain ⟨xs, xk, xr, xc⟩ := x
  simp only
  constructor
  · rintro ⟨⟨hf, hin, hw, hsec⟩, rfl, rfl⟩
    simp only [Spot.Fails] at hf
    obtain ⟨D', m, hD', hm, hrf⟩ := hf
    rw [hDl] at hD'; cases hD'
    cases xr with
    | rank ns =>
      simp only [Program.RankFails] at hrf
      have hT := hin trivial
      rcases h with ⟨m', hm', -, -, hRO⟩ | ⟨rfl, hnone | hT' | ⟨m', hm', hnf⟩⟩
      · rw [hm] at hm'; cases hm'
        obtain ⟨b, hb⟩ := hRO.2.2 ns hrf
        refine ⟨ns, b, hb, ?_⟩
        have hs := hRO.2.1 _ hb
        simp only [Spot.Secondary] at hsec
        have : xc = b := by
          cases xc <;> cases b <;> simp_all
        rw [this]
      · rw [hnone] at hm; cases hm
      · exact absurd hT' hT
      · rw [hm] at hm'; cases hm'
        exact absurd (hw trivial D m hDl hm) hnf
    | _ => simp [Program.RankFails] at hrf
  · rintro ⟨ns, b, hb, h'⟩
    cases h'
    rcases h with ⟨m, hm, hT, hFit, hRO⟩ | ⟨rfl, -⟩
    · refine ⟨⟨?_, fun _ => hT, fun _ D' m' hD' hm' => ?_, ?_⟩, rfl, rfl⟩
      · exact ⟨D, m, hDl, hm, (hRO.2.1 _ hb).1⟩
      · rw [hDl] at hD'; cases hD'
        rw [hm] at hm'; cases hm'
        exact hFit
      · simp only [Spot.Secondary]
        have := (hRO.2.1 _ hb).2
        constructor
        · intro hbt; exact ⟨D, m, hDl, hm, this.mp hbt⟩
        · rintro ⟨D', m', hD', hm', hs⟩
          rw [hDl] at hD'; cases hD'
          rw [hm] at hm'; cases hm'
          exact this.mpr hs
    · simp at hb


theorem rk_size_char {P : Program} {A : Annotations} {L : Limits} {dl ml ul : Nat} {D : Definition}
    (hDl : P.definitions[dl]? = some D) {fs : List (List Nat × Bool)} {U : Bool}
    (hU : U = true ↔ (∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul) ∧
      ¬ (A.size dl ml ul).rank < A.unitRank dl ml ul)
    (hAgg : Agg fs (fun ns => ¬ P.TooManyOccurrences A ∧ RkFit A D dl ml ul ∧ ∃ tb ∈ D.tables,
        tb.measure = ml ∧
        ∃ rw ∈ tb.rows, rw.name = ul ∧ Ranked.FailsAt P A ⟨dl, []⟩ rw.size (A.size dl ml ul) ns)
      (fun ns => ¬ P.TooManyOccurrences A ∧ RkFit A D dl ml ul ∧ ∃ tb ∈ D.tables,
        tb.measure = ml ∧
        ∃ rw ∈ tb.rows, rw.name = ul ∧ Ranked.SecondaryAt P A ⟨dl, []⟩ rw.size (A.size dl ml ul) ns))
    (x : Report) :
    (x ∈ Reports P A L ∧ x.spot = .size dl ml ul ∧ x.kind = .ranking) ↔
      ((∃ ns b, (ns, b) ∈ fs ∧ x = ⟨.size dl ml ul, .ranking, .rank ns, b⟩) ∨
        (U = true ∧ x = ⟨.size dl ml ul, .ranking, .unitRank, false⟩)) := by
  obtain ⟨xs, xk, xr, xc⟩ := x
  simp only
  constructor
  · rintro ⟨⟨hf, hin, hw, hsec⟩, rfl, rfl⟩
    simp only [Spot.Fails] at hf
    obtain ⟨D', tb, rw, hD', htb, hm, hrw, hn, hrf⟩ := hf
    rw [hDl] at hD'; cases hD'
    cases xr with
    | rank ns =>
      rcases hrf with hrf | ⟨h, -⟩
      · simp only [Program.RankFails] at hrf
        have hT := hin trivial
        have hFit : RkFit A D dl ml ul := fun t ht hmt r hr hnr => by
          have := hw trivial D t r hDl ht hmt hr hnr
          exact this
        have hF : (fun ns => ¬ P.TooManyOccurrences A ∧ RkFit A D dl ml ul ∧ ∃ tb ∈ D.tables,
            tb.measure = ml ∧
            ∃ rw ∈ tb.rows, rw.name = ul ∧
              Ranked.FailsAt P A ⟨dl, []⟩ rw.size (A.size dl ml ul) ns) ns :=
          ⟨hT, hFit, tb, htb, hm, rw, hrw, hn, hrf⟩
        obtain ⟨b, hb⟩ := hAgg.2.2.1 ns hF
        refine Or.inl ⟨ns, b, hb, ?_⟩
        have hs := (hAgg.2.1 _ hb).2
        simp only [Spot.Secondary] at hsec
        have : xc = b := by
          have h1 : xc = true ↔ ∃ D' t r, P.definitions[dl]? = some D' ∧ t ∈ D'.tables ∧
              t.measure = ml ∧ r ∈ t.rows ∧ r.name = ul ∧
              Ranked.SecondaryAt P A ⟨dl, []⟩ r.size (A.size dl ml ul) ns := hsec
          have h2 : b = true ↔ (¬ P.TooManyOccurrences A ∧ RkFit A D dl ml ul ∧ ∃ tb ∈ D.tables,
              tb.measure = ml ∧
              ∃ rw ∈ tb.rows, rw.name = ul ∧
                Ranked.SecondaryAt P A ⟨dl, []⟩ rw.size (A.size dl ml ul) ns) := hs
          have h3 : xc = true ↔ b = true := by
            rw [h1, h2]
            constructor
            · rintro ⟨D'', t, r, hD'', ht, hmt, hr, hnr, hS⟩
              rw [hDl] at hD''; cases hD''
              exact ⟨hT, hFit, t, ht, hmt, r, hr, hnr, hS⟩
            · rintro ⟨-, -, t, ht, hmt, r, hr, hnr, hS⟩
              exact ⟨D, t, r, hDl, ht, hmt, hr, hnr, hS⟩
          cases xc <;> cases b <;> simp_all
        rw [this]
      · simp at h
    | unitRank =>
      rcases hrf with hrf | ⟨-, h⟩
      · simp [Program.RankFails] at hrf
      · refine Or.inr ⟨hU.mpr ⟨⟨tb, htb, hm, rw, hrw, hn⟩, h⟩, ?_⟩
        simp only [Spot.Secondary] at hsec
        have : xc = false := by simpa using fun h => hsec.mp h
        rw [this]
    | _ => simp [Program.RankFails] at hrf
  · rintro (⟨ns, b, hb, h'⟩ | ⟨hu, h'⟩)
    · cases h'
      obtain ⟨hF, hS⟩ := hAgg.2.1 _ hb
      obtain ⟨hT, hFit, tb, htb, hm, rw, hrw, hn, hf⟩ := hF
      refine ⟨⟨?_, fun _ => hT, fun _ D' t r hD' ht hmt hr hnr => ?_, ?_⟩, rfl, rfl⟩
      · exact ⟨D, tb, rw, hDl, htb, hm, hrw, hn, Or.inl hf⟩
      · rw [hDl] at hD'; cases hD'
        exact hFit t ht hmt r hr hnr
      · simp only [Spot.Secondary]
        constructor
        · intro hbt
          obtain ⟨-, -, t, ht, hmt, r, hr, hnr, hS'⟩ := hS.mp hbt
          exact ⟨D, t, r, hDl, ht, hmt, hr, hnr, hS'⟩
        · rintro ⟨D', t, r, hD', ht, hmt, hr, hnr, hS'⟩
          rw [hDl] at hD'; cases hD'
          exact hS.mpr ⟨hT, hFit, t, ht, hmt, r, hr, hnr, hS'⟩
    · cases h'
      obtain ⟨⟨tb, htb, hm, rw, hrw, hn⟩, hr⟩ := hU.mp hu
      refine ⟨⟨?_, fun h => h.elim, fun h => h.elim, ?_⟩, rfl, rfl⟩
      · exact ⟨D, tb, rw, hDl, htb, hm, hrw, hn, Or.inr ⟨rfl, hr⟩⟩
      · simp [Spot.Secondary]


theorem indexPathRep_of {p : List Usize} {ns : List Nat} (h : p.map (·.val) = ns)
    (hb : ∀ i ∈ p, i.val < nameLimit) : List.Forall₂ NatRep p ns := by
  subst h
  induction p with
  | nil => exact .nil
  | cons a l ih =>
    exact .cons ⟨rfl, hb a List.mem_cons_self⟩ (ih (fun i hi => hb i (List.mem_cons_of_mem _ hi)))

theorem indexPathRep_map {p : List Usize} {ns : List Nat} (h : List.Forall₂ NatRep p ns) :
    p.map (·.val) = ns := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [h.1, ih]

theorem rk_final {P : Program} {A : Annotations} {L : Limits} {sp : plan.reports.Spot} {s : Spot}
    (hs : SpotRep sp s) {new : List plan.reports.Report} {U : Bool}
    {fs : List (List Nat × Bool)} (hout : RkOut sp new U fs)
    (hnd : fs.Pairwise (fun a b => a.1 ≠ b.1))
    (hchar : ∀ x : Report, (x ∈ Reports P A L ∧ x.spot = s ∧ x.kind = .ranking) ↔
      ((∃ ns b, (ns, b) ∈ fs ∧ x = ⟨s, .ranking, .rank ns, b⟩) ∨
        (U = true ∧ x = ⟨s, .ranking, .unitRank, false⟩))) :
    (∀ r ∈ new, ∃ x ∈ Reports P A L, x.spot = s ∧ x.kind = .ranking ∧ ReportRep r x) ∧
    (∀ x ∈ Reports P A L, x.spot = s → x.kind = .ranking → ∃ r ∈ new, ReportRep r x) ∧
    new.Pairwise (fun r r' => ∀ x, ReportRep r x → ¬ ReportRep r' x) := by
  obtain ⟨fl, hfl, hidx, rfl⟩ := hout
  have hmapfs : ∀ g ∈ fl, (g.path.val.map (·.val), g.secondary) ∈ fs := by
    intro g hg
    rw [← hfl]; exact List.mem_map.mpr ⟨g, hg, rfl⟩
  have hrep : ∀ g ∈ fl, ReportRep (mkRankReport sp g)
      ⟨s, .ranking, .rank (g.path.val.map (·.val)), g.secondary⟩ := by
    intro g hg
    exact ⟨hs, rfl, indexPathRep_of rfl (hidx g hg), rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · by_cases hU : U = true
      · simp only [hU, ↓reduceIte, List.mem_singleton] at hr
        subst hr
        refine ⟨⟨s, .ranking, .unitRank, false⟩, ((hchar _).mpr (Or.inr ⟨hU, rfl⟩)).1, rfl, rfl,
          hs, rfl, trivial, rfl⟩
      · have : U = false := by simpa using hU
        simp [this] at hr
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
      exact ⟨_, ((hchar _).mpr (Or.inl ⟨_, _, hmapfs g hg, rfl⟩)).1, rfl, rfl, hrep g hg⟩
  · intro x hx hsp hk
    rcases (hchar x).mp ⟨hx, hsp, hk⟩ with ⟨ns, b, hb, rfl⟩ | ⟨hU, rfl⟩
    · rw [← hfl] at hb
      obtain ⟨g, hg, hgb⟩ := List.mem_map.mp hb
      simp only [Prod.mk.injEq] at hgb
      obtain ⟨h1, h2⟩ := hgb
      refine ⟨mkRankReport sp g, List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨g, hg, rfl⟩)), ?_⟩
      have := hrep g hg
      rw [h1, h2] at this
      exact this
    · refine ⟨unitRankReport sp, List.mem_append.mpr (Or.inl (by simp [hU])), ?_⟩
      exact ⟨hs, rfl, trivial, rfl⟩
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · by_cases hU : U = true
      · simp [hU]
      · have : U = false := by simpa using hU
        simp [this]
    · rw [List.pairwise_map]
      have hpw : fl.Pairwise (fun g g' => (g.path.val.map (·.val)) ≠ (g'.path.val.map (·.val))) := by
        rw [← hfl, List.pairwise_map] at hnd
        exact hnd
      refine hpw.imp_of_mem (fun {g g'} hg hg' hne y hy hy' => ?_)
      obtain ⟨-, -, hr1, -⟩ := hy
      obtain ⟨-, -, hr2, -⟩ := hy'
      cases hyr : y.reason <;> simp only [hyr, mkRankReport, ReasonRep] at hr1 hr2
      rename_i ns
      have e1 : g.path.val.map (·.val) = ns := indexPathRep_map hr1
      have e2 : g'.path.val.map (·.val) = ns := indexPathRep_map hr2
      exact hne (e1.trans e2.symm)
    · intro a ha b hb y hy hy'
      by_cases hU : U = true
      · simp only [hU, ↓reduceIte, List.mem_singleton] at ha
        subst ha
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hb
        obtain ⟨-, -, hr1, -⟩ := hy
        obtain ⟨-, -, hr2, -⟩ := hy'
        cases hyr : y.reason <;> simp only [hyr, unitRankReport, mkRankReport, ReasonRep] at hr1 hr2
      · have : U = false := by simpa using hU
        simp [this] at ha

end Lemma.Link
