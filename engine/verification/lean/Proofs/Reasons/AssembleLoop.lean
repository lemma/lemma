module
public import Specification.Link.Plan
public import Specification.Link.ReasonsRanking
public import Proofs.Reasons.AssembleKinds
public import Proofs.Reasons.LengthsCrowded
public import Proofs.Reports.FailsComplete
public import Proofs.Plan.ReportsBounds
public import Proofs.Plan.ReportsSpotsTop
public import Proofs.Plan.ReportsAnnAll
public import Proofs.Plan.ReportsLean

/-! The loop of `plan::reports`: at each spot of the program the six functions of the kinds append
the reports of their kind, so that the reports found are those of `Reports` at the spots done. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

/-- The ranking step at a spot of the program, given the shared data and the capacity. -/
def Decide.rankingStep : Prop :=
  ∀ (d : PlanData) (P : Program) (A : Annotations) (L : Limits) (sh : plan.Shared),
    AsmEnv d P A L sh → ∀ (crowded : Bool), (crowded = true ↔ P.TooManyOccurrences A) →
    ∀ (s : plan.reports.Spot) (S : Spot), SpotRep s S → InProg P S →
    ∀ out : alloc.vec.Vec plan.reports.Report, out.val.length < 2 ^ 40 →
      KindStep P A L S .ranking out
        (plan.reasons.ranking_reasons d.program d.annotations crowded s out)

theorem inProgram_of_inProg {P : Program} {S : Spot} (h : InProg P S) : Lemma.Link.Spot.InProgram P S := by
  cases S with
  | program => trivial
  | measure m => trivial
  | definition d => trivial
  | member d l =>
    obtain ⟨D, hD, -⟩ := h
    exact (List.getElem?_eq_some_iff.mp hD).1
  | size d m u =>
    obtain ⟨D, hD, -⟩ := h
    exact (List.getElem?_eq_some_iff.mp hD).1

/-- `Decide.reasonsRanking` is the ranking step of the loop. -/
theorem rankingStep_of (hR : Decide.reasonsRanking) : Decide.rankingStep := by
  intro d P A L sh X crowded hcr s S hs hin out hout
  obtain ⟨out', hout', new, hnew, h1, h2, h3⟩ := hR d P A L X.rep X.prog X.ann X.lim crowded hcr s S out
    hs (inProgram_of_inProg hin) hout
  exact ⟨out', new, hout', hnew, h1, fun x hx hxs hxk => h2 x hx hxs hxk, h3⟩

/-- The reports at the spots before the place `i`, and at the spot `S` of the kinds `ks`. -/
def DoneAt (ss : List Spot) (i : Nat) (S : Spot) (ks : List Rejection) (x : Report) : Prop :=
  x.spot ∈ ss.take i ∨ (x.spot = S ∧ x.kind ∈ ks)

theorem doneAt_cons (ss : List Spot) (i : Nat) (S : Spot) (ks : List Rejection) (k : Rejection)
    (x : Report) :
    (DoneAt ss i S ks x ∨ (x.spot = S ∧ x.kind = k)) ↔ DoneAt ss i S (k :: ks) x := by
  unfold DoneAt
  simp only [List.mem_cons]
  constructor
  · rintro ((h | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, Or.inr h2⟩
    · exact Or.inr ⟨h1, Or.inl h2⟩
  · rintro (h | ⟨h1, h2 | h2⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl (Or.inr ⟨h1, h2⟩)

theorem doneAt_new (ss : List Spot) (i : Nat) (S : Spot) (ks : List Rejection) (k : Rejection)
    (hS : S ∉ ss.take i) (hk : k ∉ ks) (x : Report) (hs : x.spot = S) (hx : x.kind = k) :
    ¬ DoneAt ss i S ks x := by
  rintro (h | ⟨-, h⟩)
  · exact hS (hs ▸ h)
  · exact hk (hx ▸ h)

theorem doneAt_all (ss : List Spot) (i : Nat) (S : Spot) (hi : ss[i]? = some S) (x : Report) :
    DoneAt ss i S [.steps, .size, .lengths, .ranking, .typing, .scope] x ↔
      x.spot ∈ ss.take (i + 1) := by
  rw [List.take_add_one, hi]
  unfold DoneAt
  simp only [List.mem_append, Option.toList_some, List.mem_singleton]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      cases x.kind <;> simp

theorem take_not_mem (ss : List Spot) (hnd : ss.Nodup) (i : Nat) (S : Spot) (hi : ss[i]? = some S) :
    S ∉ ss.take i := by
  intro h
  obtain ⟨j, hj, hjS⟩ := List.getElem_of_mem h
  rw [List.getElem_take] at hjS
  have hjl : j < ss.length := by
    have := List.length_take_le i ss
    simp only [List.length_take] at hj
    omega
  have hjt : j < i := by simp only [List.length_take] at hj; omega
  have hii : (List.getElem?_eq_some_iff.mp hi).1 = (List.getElem?_eq_some_iff.mp hi).1 := rfl
  obtain ⟨hil, hie⟩ := List.getElem?_eq_some_iff.mp hi
  have := (List.Nodup.getElem_inj_iff hnd).mp (hjS.trans hie.symm)
  omega

theorem forall₂_pairwise {l : List plan.reports.Report} {xs : List Report}
    (h : List.Forall₂ ReportRep l xs) (hn : xs.Nodup) :
    l.Pairwise (fun r r' => ∀ x, ReportRep r x → ¬ ReportRep r' x) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons hr hrest ih =>
    rename_i r x l' xs'
    rw [List.nodup_cons] at hn
    refine List.pairwise_cons.mpr ⟨fun r' hr' y hy hy' => ?_, ih hn.2⟩
    obtain ⟨x', hx', hrx'⟩ := forall₂_mem_left hrest hr'
    have e1 := ReportRep.unique hr hy
    have e2 := ReportRep.unique hrx' hy'
    exact hn.1 (e1.trans e2.symm ▸ hx')

theorem reports_of_steps (hy : Hyps)
    (hcap : ∀ (P : Program) (A : Annotations) (L : Limits), P.Representable →
      Annotations.Representable P A → ∀ ys : List Report, ys.Nodup →
        (∀ y ∈ ys, y ∈ Reports P A L) → ys.length < 2 ^ 40)
    (hScope : Decide.reasonsScope) (hTyping : Decide.reasonsTyping)
    (hLengths : Decide.reasonsLengths) (hSize : Decide.reasonsSize)
    (hSteps : Decide.reasonsSteps) (hRank : Decide.rankingStep) : Decide.reports := by
  classical
  intro d P A L hrep hP hA hL
  obtain ⟨hprog, hwp, hann, hwa, hats, hlim⟩ := hrep
  have hrep' : PlanRep d P A L := ⟨hprog, hwp, hann, hwa, hats, hlim⟩
  have hin : PlanInputs d.program d.annotations P A := ⟨hprog, hwp, hann, hwa, hP, hA⟩
  obtain ⟨sh, hsh, hshr⟩ := shared_new_spec d.program d.annotations P A L d.limits hin hlim
    hy.defOcc hy.facts hy.framesOfAll
  have E : Env d.program d.annotations P A L d.limits sh :=
    ⟨hy, hin, hlim, annRepAll_of hann hats hA.2.2, hshr⟩
  have X : AsmEnv d P A L sh :=
    ⟨hrep', hP, hA, hL, hsh, E, hcap P A L hP hA⟩
  obtain ⟨hb, hnm, hnd⟩ := spots_bounds P A hP hA
  obtain ⟨all, hall, hallr⟩ := Lemma.Proofs.spec_imp_exists
    (spots_spec d.program P hprog hP hb hnm hnd)
  have hlen : all.val.length = (spotsL P).length := hallr.length_eq
  obtain ⟨crowded, e, sc, hcnt, hcrowd, hcr⟩ :=
    crowded_spec d.program d.annotations P A hprog sh X.occs
  have hloop : plan.reports_loop d.program d.annotations d.limits sh.occs sh.facts sh.frames all crowded
      (alloc.vec.Vec.new plan.reports.Report) 0#usize ⦃ r =>
        Found P A L (fun x => x.spot ∈ (spotsL P).take (spotsL P).length) r ⦄ := by
    unfold plan.reports_loop plan.reports_loop.body
    apply loop.spec_decr_nat
      (measure := fun (q : alloc.vec.Vec plan.reports.Report × Usize) =>
        (spotsL P).length - q.2.val)
      (inv := fun q => q.2.val ≤ (spotsL P).length ∧
        Found P A L (fun x => x.spot ∈ (spotsL P).take q.2.val) q.1)
    · rintro ⟨out, i⟩ ⟨hi, hF⟩
      simp only at hi hF ⊢
      simp only [alloc.vec.Vec.index_slice_index]
      by_cases hlt : i < alloc.vec.Vec.len all
      · simp only [hlt, ↓reduceIte]
        have hi' : i.val < (spotsL P).length := by
          have := (vec_len_lt all i).mp hlt; omega
        obtain ⟨S, hS⟩ : ∃ S, (spotsL P)[i.val]? = some S :=
          ⟨(spotsL P)[i.val], by simp [hi']⟩
        obtain ⟨s, hs, hsr⟩ := forall₂_getElem?' hallr hS
        rw [vec_idx i hs]
        simp only [bind_ok]
        have hSin : InProg P S := (spotsL_mem P S).mp (List.mem_of_getElem? hS)
        have hSnot := take_not_mem (spotsL P) (spotsL_nodup P) i.val S hS
        have h0 : Found P A L (DoneAt (spotsL P) i.val S []) out :=
          found_congr (fun x => by simp [DoneAt]) hF
        have hl0 := found_length h0 X.cap
        -- scope
        obtain ⟨out1, ho1, h1⟩ := found_step h0 (scopeStep hScope X s S hsr hSin out hl0)
          (doneAt_new (spotsL P) i.val S [] .scope hSnot (by simp))
        rw [ho1]
        simp only [bind_ok]
        have h1' := found_congr (fun x => doneAt_cons (spotsL P) i.val S [] .scope x) h1
        have hl1 := found_length h1' X.cap
        -- typing
        obtain ⟨out2, ho2, h2⟩ := found_step h1' (typingStep hTyping X s S hsr out1 hl1)
          (doneAt_new (spotsL P) i.val S [.scope] .typing hSnot (by simp))
        rw [ho2]
        simp only [bind_ok]
        have h2' := found_congr (fun x => doneAt_cons (spotsL P) i.val S [.scope] .typing x) h2
        have hl2 := found_length h2' X.cap
        -- ranking
        obtain ⟨out3, ho3, h3⟩ := found_step h2' (hRank d P A L sh X crowded hcr s S hsr hSin out2 hl2)
          (doneAt_new (spotsL P) i.val S [.typing, .scope] .ranking hSnot (by simp))
        rw [ho3]
        simp only [bind_ok]
        have h3' := found_congr
          (fun x => doneAt_cons (spotsL P) i.val S [.typing, .scope] .ranking x) h3
        have hl3 := found_length h3' X.cap
        -- lengths
        obtain ⟨out4, ho4, h4⟩ := found_step h3' (lengthsStep hLengths X crowded hcr s S hsr out3 hl3)
          (doneAt_new (spotsL P) i.val S [.ranking, .typing, .scope] .lengths hSnot (by simp))
        rw [ho4]
        simp only [bind_ok]
        have h4' := found_congr
          (fun x => doneAt_cons (spotsL P) i.val S [.ranking, .typing, .scope] .lengths x) h4
        have hl4 := found_length h4' X.cap
        -- size
        obtain ⟨out5, ho5, h5⟩ := found_step h4' (sizeStep hSize X s S hsr out4 hl4)
          (doneAt_new (spotsL P) i.val S [.lengths, .ranking, .typing, .scope] .size hSnot
            (by simp))
        rw [ho5]
        simp only [bind_ok]
        have h5' := found_congr
          (fun x => doneAt_cons (spotsL P) i.val S [.lengths, .ranking, .typing, .scope] .size x) h5
        have hl5 := found_length h5' X.cap
        -- steps
        obtain ⟨out6, ho6, h6⟩ := found_step h5' (stepsStep hSteps X s S hsr out5 hl5)
          (doneAt_new (spotsL P) i.val S [.size, .lengths, .ranking, .typing, .scope] .steps
            hSnot (by simp))
        rw [ho6]
        simp only [bind_ok]
        have h6' := found_congr
          (fun x => (doneAt_cons (spotsL P) i.val S
            [.size, .lengths, .ranking, .typing, .scope] .steps x).trans
            (doneAt_all (spotsL P) i.val S hS x)) h6
        step as ⟨i2, hi2⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hi2]
        exact h6'
      · simp only [hlt, ↓reduceIte, spec_ok]
        have : i.val = (spotsL P).length := by
          have : ¬ i.val < all.val.length := fun h => hlt ((vec_len_lt all i).mpr h)
          omega
        rw [this] at hF
        exact hF
    · exact ⟨by simp, ⟨[], by simp, List.nodup_nil, by simp⟩⟩
  obtain ⟨v, hv, hvF⟩ := Lemma.Proofs.spec_imp_exists hloop
  have hrep'' : plan.reports d.program d.annotations d.limits = ok v := by
    unfold plan.reports
    rw [hsh]
    simp only [bind_ok]
    rw [hall]
    simp only [bind_ok]
    rw [hcnt]
    simp only [bind_ok]
    change (Aeneas.Std.bind (plan.lengths_reasons.is_crowded e sc) fun c =>
      plan.reports_loop d.program d.annotations d.limits sh.occs sh.facts sh.frames all c
        (alloc.vec.Vec.new plan.reports.Report) 0#usize) = ok v
    rw [hcrowd, bind_ok]
    exact hv
  obtain ⟨xs, hxs, hnd', hmem⟩ := hvF
  have hall' : ∀ x ∈ Reports P A L, x ∈ xs := by
    intro x hx
    refine (hmem x).mpr ⟨hx, ?_⟩
    rw [List.take_length]
    refine (spotsL_mem P x.spot).mpr ?_
    by_contra hn
    have hh := holds_outside P A L x.spot hn x.kind
    exact (failsComplete P A L x.kind x.spot).mpr ⟨x.reason, hx.1⟩ hh
  refine ⟨v, hrep'', ?_, ?_, forall₂_pairwise hxs hnd'⟩
  · intro r hr
    obtain ⟨x, hx, hrx⟩ := forall₂_mem_left hxs hr
    exact ⟨x, ((hmem x).mp hx).1, hrx⟩
  · intro x hx
    obtain ⟨r, hr, hrx⟩ := forall₂_mem_right hxs (hall' x hx)
    exact ⟨r, hr, hrx⟩

end Lemma.Link
