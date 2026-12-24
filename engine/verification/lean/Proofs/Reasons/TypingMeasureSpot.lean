module
public import Proofs.Reasons.TypingMeasureProgram
public import Proofs.Reasons.TypingMeasureLoop

/-! The spot of a measure: `measure_reasons`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs Lemma.Link.Meas

namespace Lemma.Link

theorem measure_tyQ (P : Program) (A : Annotations) (il : Nat) (c : Reason) :
    TyQ P A (.measure il) c ↔ P.MeasureFails il c := by
  constructor
  · rintro ⟨h, -⟩; exact h
  · intro h
    refine ⟨h, ?_⟩; intro hh
    cases c <;> simp_all [Program.MeasureFails, Reason.WalksExpression]

theorem measure_tyF (P : Program) (A : Annotations) (il : Nat) (c : Reason) :
    ¬ TyF P A (.measure il) c := by
  simp [TyF, Spot.Secondary]

theorem mf_none {P : Program} {il : Nat} (h : P.measures[il]? = none) (c : Reason) :
    ¬ P.MeasureFails il c := by
  cases c <;> simp [Program.MeasureFails, h, Program.Linked]

theorem mf_own {P : Program} {il : Nat} (h : P.measures[il]? = some .own) (c : Reason) :
    P.MeasureFails il c ↔ c = .ownNotLinked ∧ ¬ P.Linked il := by
  cases c <;> simp [Program.MeasureFails, h]

theorem mf_derived {P : Program} {il : Nat} {fs : List (Nat × Int)}
    (h : P.measures[il]? = some (.derived fs)) (c : Reason) :
    P.MeasureFails il c ↔
      (c = .factorOutOfRange ∧ ∃ f ∈ fs, ¬ f.1 < P.measures.length) ∨
      (c = .factorExponentZero ∧ ∃ f ∈ fs, f.2 = 0) ∨
      (c = .measureCycle ∧ Relation.TransGen P.MadeOf il il) ∨
      (c = .dimensionEmpty ∧ P.dim il = 0) ∨
      (c = .dimensionTooLarge ∧ ∃ m, ¬ ((P.dim il) m).natAbs ≤ 1024) := by
  cases c <;> simp [Program.MeasureFails, h]


/-- What `measure_reasons` does after the loop over the factors of a derived measure. -/
def mtail (i : Usize) (out : alloc.vec.Vec plan.reports.Report)
    (out_of_range zero : Bool) (d : alloc.vec.Vec (Usize × plan.measures.Wide)) (b1 : Bool) : Result (alloc.vec.Vec plan.reports.Report) := do
  let out1 ←
    if out_of_range then
      do
      let r ←
        plan.typing_reasons.report (plan.reports.Spot.Measure i)
          plan.reports.Reason.FactorOutOfRange false
      alloc.vec.Vec.push out r
    else ok out
  let out2 ←
    if zero then
      do
      let r ←
        plan.typing_reasons.report (plan.reports.Spot.Measure i)
          plan.reports.Reason.FactorExponentZero false
      alloc.vec.Vec.push out1 r
    else ok out1
  let out3 ←
    if b1 then
      do
      let r ←
        plan.typing_reasons.report (plan.reports.Spot.Measure i)
          plan.reports.Reason.MeasureCycle false
      alloc.vec.Vec.push out2 r
    else ok out2
  let b2 ← alloc.vec.Vec.is_empty d
  let out4 ←
    if b2 then
      do
      let r ←
        plan.typing_reasons.report (plan.reports.Spot.Measure i)
          plan.reports.Reason.DimensionEmpty false
      alloc.vec.Vec.push out3 r
    else ok out3
  let s := alloc.vec.Vec.deref d
  let b3 ← plan.measures.wide_within s 1024#i64
  if b3
  then ok out4
  else
    let r ←
      plan.typing_reasons.report (plan.reports.Spot.Measure i)
        plan.reports.Reason.DimensionTooLarge false
    alloc.vec.Vec.push out4 r

theorem measurePiece_proof : MeasurePiece := by
  intro dd P A rep hP hA i il hi out hout
  have hmax := nodeLimit_room.1
  have large := nodeLimit_large
  have hprog : ProgramRep dd.program P := rep.1
  obtain ⟨hp, hn, hC⟩ := rep_parts hP
  have hlen : (alloc.vec.Vec.len dd.program.measures).val = P.measures.length := by
    have := meas_len hprog; simpa using this
  have hroom0 : out.val.length + 5 < Usize.max := by
    unfold tyRoomIn at hout; omega
  have hNew : ∀ n : List plan.reports.Report, n.length ≤ 5 → n.length ≤ tyRoomNew := by
    intro n hn; unfold tyRoomNew; omega
  unfold plan.typing_reasons.measure_reasons
  simp only [plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.report,
    Std.bind_assoc,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
    SC.delivered_bind,SC.delivered_if,SC.delivered_value]
  by_cases hge : i < alloc.vec.Vec.len dd.program.measures
  · simp only [hge, ↓reduceIte]
    have hlt : il < P.measures.length := by
      have : i.val < (alloc.vec.Vec.len dd.program.measures).val := hge
      rw [hi.1] at this; omega
    obtain ⟨bo, hbo1, hbo⟩ := spec_imp_exists (is_own_spec hprog i)
    rw [hbo1]
    simp only [bind_ok]
    rw [hi.1] at hbo
    obtain ⟨pm, hpm⟩ : ∃ pm, P.measures[il]? = some pm := ⟨_, List.getElem?_eq_getElem hlt⟩
    by_cases hbot : bo = true
    · -- a measure with a dimension of its own
      simp only [hbot, ↓reduceIte]
      have hown := hbo.mp hbot
      obtain ⟨bl, checked, hbl⟩ := linked_proof hprog hP i
      have call := checked.1
      dsimp only at call
      simp only [call,bind_ok,SC.delivered_if,SC.delivered_bind,SC.delivered_value,Std.bind_pure]
      rw [hi.1] at hbl
      obtain ⟨o, ho, hv, hl⟩ := cond_push_not out (by omega) (plan.reports.Spot.Measure i)
        plan.reports.Reason.OwnNotLinked bl
      rw [ho]
      refine ⟨o, _, rfl, hv, ?_, ?_⟩
      · refine (tyAre_cond_not (plan.reports.Spot.Measure i) (TyF P A (.measure il))
          plan.reports.Reason.OwnNotLinked .ownNotLinked trivial (measure_tyF P A il _) bl
          (¬ P.Linked il) (by rw [hbl]; exact not_not.symm)).congr (fun c => ?_)
        rw [measure_tyQ, mf_own hown]
      · unfold tyRoomNew; split <;> simp; omega
    · -- a derived measure
      simp only [hbot, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨fs, hfs⟩ : ∃ fs, P.measures[il]? = some (.derived fs) := by
        cases pm with
        | own => exact absurd (hbo.mpr hpm) hbot
        | derived fs => exact ⟨fs, hpm⟩
      have hfc : fcount P il = fs.length := by simp [fcount, hfs]
      obtain ⟨⟨oor, zr⟩, hl, hlo, hlz⟩ := spec_imp_exists
        (measure_loop_spec hprog i false false 0#usize (by simp))
      rw [hi.1] at hlo hlz
      rw [hl]
      simp only [bind_ok]
      obtain ⟨ids,bm,walk,post⟩ := reachable_spec hprog hp hn i (by rw [hi.1]; exact hlt) true
      have call := walk.1
      dsimp only at call
      obtain ⟨w,tables,hw1,hw2⟩ := dimension_from_proof hprog hp hC i ids
        post.start post.distinct (post.closed (.inl rfl))
      have value := tables.1
      dsimp only at value
      simp only [call,value,bind_ok,uncurry,SC.delivered_bind,SC.report_then,SC.delivered_if,
        SC.delivered_value,Std.bind_pure]
      change ∃ out' new, mtail i out oor zr w bm = ok out' ∧ _
      unfold mtail
      have hoo : oor = true ↔ ∃ f ∈ fs, ¬ f.1 < P.measures.length := by
        simp only [hfc, Bool.false_eq_true, false_or] at hlo
        rw [hlo]
        constructor
        · rintro ⟨jj, -, hj, fs', y, hfs', hy, hn⟩
          have := derived_inj hfs hfs'
          subst this
          exact ⟨y, List.mem_of_getElem? hy, hn⟩
        · rintro ⟨y, hy, hn⟩
          obtain ⟨jj, hjj⟩ := List.mem_iff_getElem?.mp hy
          exact ⟨jj, Nat.zero_le _, by have := (List.getElem?_eq_some_iff.mp hjj).1; simpa using this,
            fs, y, hfs, hjj, hn⟩
      have hzz : zr = true ↔ ∃ f ∈ fs, f.2 = 0 := by
        simp only [hfc, Bool.false_eq_true, false_or] at hlz
        rw [hlz]
        constructor
        · rintro ⟨jj, -, hj, fs', y, hfs', hy, hn⟩
          have := derived_inj hfs hfs'
          subst this
          exact ⟨y, List.mem_of_getElem? hy, hn⟩
        · rintro ⟨y, hy, hn⟩
          obtain ⟨jj, hjj⟩ := List.mem_iff_getElem?.mp hy
          exact ⟨jj, Nat.zero_le _, by have := (List.getElem?_eq_some_iff.mp hjj).1; simpa using this,
            fs, y, hfs, hjj, hn⟩
      obtain ⟨o1, ho1, hv1, hl1⟩ := cond_push out (by omega) (plan.reports.Spot.Measure i)
        plan.reports.Reason.FactorOutOfRange oor
      rw [ho1]
      simp only [bind_ok]
      obtain ⟨o2, ho2, hv2, hl2⟩ := cond_push o1 (by omega) (plan.reports.Spot.Measure i)
        plan.reports.Reason.FactorExponentZero zr
      rw [ho2]
      simp only [bind_ok]
      have hbm := post.returns
      rw [hi.1] at hbm
      obtain ⟨o3, ho3, hv3, hl3⟩ := cond_push o2 (by omega) (plan.reports.Spot.Measure i)
        plan.reports.Reason.MeasureCycle bm
      rw [ho3]
      simp only [bind_ok]
      rw [hi.1] at hw2
      obtain ⟨be, hbe1, hbe⟩ : ∃ be : Bool, alloc.vec.Vec.is_empty w = ok be ∧
          (be = true ↔ w.val.length = 0) :=
        ⟨_, rfl, by simp [alloc.vec.Vec.length]⟩
      have hdim : P.dim il = 0 ↔ be = true := by
        rw [hbe]
        constructor
        · intro hd
          by_contra hne
          obtain ⟨p, hp0⟩ : ∃ p, p ∈ w.val := List.exists_mem_of_length_pos (by omega)
          have e1 := wval_key hw1.1 hp0
          have e2 := hw2 p.1.val
          rw [hd] at e2
          simp at e2
          exact (hw1.2 p hp0).2.2.1 (by rw [← e1, e2])
        · intro hz
          apply Finsupp.ext
          intro m'
          rw [← hw2 m']
          have : w.val = [] := List.length_eq_zero_iff.mp hz
          simp [this, wval]
      have hww : plan.measures.wide_within (alloc.vec.Vec.deref w) 1024#i64 ⦃ r =>
          r = true ↔ ∀ m, ((P.dim il) m).natAbs ≤ 1024 ⦄ := by
        have hs : ∀ p ∈ (alloc.vec.Vec.deref w).val, Small (Natural.value p.2.magnitude) := by
          intro p hpm; exact small_wide hp hw1 p (by simpa using hpm)
        have hsp := wide_within_loop_spec (alloc.vec.Vec.deref w) 1024#i64 (by scalar_tac)
          (by intro p hpm; exact (hw1.2 p (by simpa using hpm)).2.1) hs
        unfold plan.measures.wide_within
        refine spec_mono hsp ?_
        intro r hr
        simp only [Lemma.Proofs.deref_val] at hr
        rw [hr, within_iff_dim hw1 hw2]
      obtain ⟨bw, hbw1, hbw⟩ := spec_imp_exists hww
      rw [hbe1]
      simp only [bind_ok]
      obtain ⟨o4, ho4, hv4, hl4⟩ := cond_push o3 (by omega) (plan.reports.Spot.Measure i)
        plan.reports.Reason.DimensionEmpty be
      rw [ho4]
      simp only [bind_ok]
      rw [hbw1]
      simp only [bind_ok]
      obtain ⟨o5, ho5, hv5, hl5⟩ := cond_push_not o4 (by omega) (plan.reports.Spot.Measure i)
        plan.reports.Reason.DimensionTooLarge bw
      rw [ho5]
      have hF := measure_tyF P A il
      have t1 := tyAre_cond (R := RLt (rowAt P A .typing (.measure il))) (plan.reports.Spot.Measure i) (TyF P A (.measure il)) plan.reports.Reason.FactorOutOfRange
        .factorOutOfRange trivial (hF _) oor _ hoo
      have t2 := tyAre_cond (R := RLt (rowAt P A .typing (.measure il))) (plan.reports.Spot.Measure i) (TyF P A (.measure il)) plan.reports.Reason.FactorExponentZero
        .factorExponentZero trivial (hF _) zr _ hzz
      have t3 := tyAre_cond (R := RLt (rowAt P A .typing (.measure il))) (plan.reports.Spot.Measure i) (TyF P A (.measure il)) plan.reports.Reason.MeasureCycle
        .measureCycle trivial (hF _) bm _ hbm
      have t4 := tyAre_cond (R := RLt (rowAt P A .typing (.measure il))) (plan.reports.Spot.Measure i) (TyF P A (.measure il)) plan.reports.Reason.DimensionEmpty
        .dimensionEmpty trivial (hF _) be _ hdim.symm
      have t5 := tyAre_cond_not (R := RLt (rowAt P A .typing (.measure il))) (plan.reports.Spot.Measure i) (TyF P A (.measure il))
        plan.reports.Reason.DimensionTooLarge .dimensionTooLarge trivial (hF _) bw
        (∃ m, ¬ ((P.dim il) m).natAbs ≤ 1024) (by
          rw [hbw]; simp only [not_exists, not_not])
      have tt := ((((t1.append t2 (by rintro c c' ⟨h, -⟩ ⟨h', -⟩; subst h h'; exact RLt.clause (by simp [Reason.slot]))).append t3
        (by rintro c c' (⟨h, -⟩ | ⟨h, -⟩) ⟨h', -⟩ <;> subst h h' <;> exact RLt.clause (by simp [Reason.slot]))).append t4
        (by rintro c c' ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩) ⟨h', -⟩ <;> subst h h' <;> exact RLt.clause (by simp [Reason.slot]))).append t5
        (by rintro c c' (((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩) | ⟨h, -⟩) ⟨h', -⟩ <;> subst h h' <;> exact RLt.clause (by simp [Reason.slot])))
      refine ⟨o5, _, rfl, ?_, tt.congr (fun c => ?_), ?_⟩
      · rw [hv5, hv4, hv3, hv2, hv1]; simp only [List.append_assoc]
      · rw [measure_tyQ, mf_derived hfs]
        constructor
        · rintro ((((⟨h, hq⟩ | ⟨h, hq⟩) | ⟨h, hq⟩) | ⟨h, hq⟩) | ⟨h, hq⟩)
          · exact Or.inl ⟨h, hq⟩
          · exact Or.inr (Or.inl ⟨h, hq⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨h, hq⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hq⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hq⟩)))
        · rintro (⟨h, hq⟩ | ⟨h, hq⟩ | ⟨h, hq⟩ | ⟨h, hq⟩ | ⟨h, hq⟩)
          · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h, hq⟩)))
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h, hq⟩)))
          · exact Or.inl (Or.inl (Or.inr ⟨h, hq⟩))
          · exact Or.inl (Or.inr ⟨h, hq⟩)
          · exact Or.inr ⟨h, hq⟩
      · exact hNew _ (by simp only [List.length_append]; split_ifs <;> simp)
  · simp only [hge, ↓reduceIte]
    have hnone : P.measures[il]? = none := by
      apply List.getElem?_eq_none
      have : ¬ i.val < (alloc.vec.Vec.len dd.program.measures).val := hge
      rw [hi.1] at this; omega
    refine ⟨out, [], rfl, by simp, ?_, by unfold tyRoomNew; simp⟩
    refine (TyAre.nil _ _).congr (fun c => ?_)
    rw [measure_tyQ]
    exact ⟨False.elim, fun h => (mf_none hnone c h).elim⟩

end Lemma.Link
