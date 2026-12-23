module
import Proofs.Reports.ReportsCompleteHolds
public import Proofs.Reasons.ScopeDispatch
public import Specification.Link.Plan
public import Specification.Link.ReasonsRanking
public import Proofs.Reasons.AssembleKinds
public import Proofs.Reports.FailsComplete
public import Proofs.Plan.ReportsBounds
public import Proofs.Plan.ReportsSpotsTop
public import Proofs.Plan.ReportsAnnAll
public import Proofs.Plan.ReportsLean

/-! The loop of `plan::reports`: at each spot of the program the three functions of the kinds append
the reports of their kind, so that the reports found are those of `Reports` at the spots done. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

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
    DoneAt ss i S [.ranking, .typing, .scope] x ↔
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

open SC Execution

def ReportsWritten (P : Program) (A : Annotations) (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (sh : plan.Shared) (all : alloc.vec.Vec plan.reports.Spot) (v : ReportsVec) : Prop :=
  ∀ {M : Type} (w : Writer M), w.Covers rp ra P A → FreshHost Usize w.host w.machine w.live w.word →
    w.machine.bits = Usize.numBits →
    w.Follows (alloc.vec.Vec.new plan.reports.Report) v
      (plan.reports_into (plan.reports.ReportBuffer.Blanket w.host) rp ra sh all)

def ReportsChecked : Prop :=
  ∀ (d : PlanData) (P : Program) (A : Annotations), PlanRep d P A →
    P.Fits → Annotations.Fits P A → DataRoom d.program d.annotations →
    ∃ rs, plan.reports d.program d.annotations = ok rs ∧
      (∀ r ∈ rs.val, ∃ x ∈ Reports P A, ReportRep r x) ∧
      (∀ x ∈ Reports P A, ∃ r ∈ rs.val, ReportRep r x) ∧
      rs.val.Pairwise (fun r r' => ∀ x, ReportRep r x → ¬ ReportRep r' x) ∧
      ∃ sh all, plan.Shared.new d.program d.annotations = ok sh ∧
        plan.spots d.program sh.members (alloc.vec.Vec.new plan.reports.Spot) = ok all ∧
        ReportsWritten P A d.program d.annotations sh all rs

theorem reports_of_steps (hy : Hyps)
    (hcap : ∀ (P : Program) (A : Annotations), P.Fits →
      Annotations.Fits P A → ∀ ys : List Report, ys.Nodup →
        (∀ y ∈ ys, y ∈ Reports P A) → ys.length ≤ Usize.max / 2)
    (hScope : Decide.reasonsScope) (hTyping : Decide.reasonsTyping)
    (hRank : Decide.reasonsRanking) : ReportsChecked := by
  classical
  intro d P A hrep hP hA hR
  obtain ⟨hprog, hwp, hann, hwa, hats⟩ := hrep
  have hrep' : PlanRep d P A := ⟨hprog, hwp, hann, hwa, hats⟩
  have hin : PlanInputs d.program d.annotations P A := ⟨hprog, hwp, hann, hwa, hP, hA, hR⟩
  have allRanks := annRepAll_of hann hats hA.2.2
  obtain ⟨sh, hsh, hshr⟩ := shared_new_spec d.program d.annotations P A hin
    allRanks hy.defOcc hy.facts
  have E : Env d.program d.annotations P A sh :=
    ⟨hy, hin, allRanks, hshr⟩
  have X : AsmEnv d P A sh :=
    ⟨hrep', hP, hA, hR, hsh, E, hcap P A hP hA⟩
  obtain ⟨hb, hnm, hnd⟩ := spots_bounds P A hP hA
  obtain ⟨all, hall, hallr⟩ := Lemma.Proofs.spec_imp_exists
    (spots_spec d.program P hprog sh.members hshr.indexes.members hb hnm hnd)
  have hlen : all.val.length = (spotsL P).length := hallr.length_eq
  have hloop : plan.reports_into_loop plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer
      d.program d.annotations sh all ()
      (alloc.vec.Vec.new plan.reports.Report) 0#usize ⦃ r =>
        ∃ v, r = (.Ok v,()) ∧ Found P A (fun x => x.spot ∈ (spotsL P).take (spotsL P).length) v ∧
          ReportsWritten P A d.program d.annotations sh all v ⦄ := by
    unfold plan.reports_into_loop plan.reports_into_loop.body
    apply loop.spec_decr_nat
      (measure := fun (q : Unit × alloc.vec.Vec plan.reports.Report × Usize) =>
        (spotsL P).length - q.2.2.val)
      (inv := fun q => q.2.2.val ≤ (spotsL P).length ∧
        Found P A (fun x => x.spot ∈ (spotsL P).take q.2.2.val) q.2.1 ∧
        Writer.Through P A d.program d.annotations sh all q.2.1 q.2.2)
    · rintro ⟨host, out, i⟩ ⟨hi, hF, trace⟩
      cases host
      simp only at hi hF trace ⊢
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
        have h0 : Found P A (DoneAt (spotsL P) i.val S []) out :=
          found_congr (fun x => by simp [DoneAt]) hF
        have hl0 := found_length h0 X.cap
        -- scope
        obtain ⟨written, emit, ordered⟩ := scopeStep hScope X s S hsr hSin out hl0
        obtain ⟨out1, ho1, h1⟩ := found_step h0 ordered
          (doneAt_new (spotsL P) i.val S [] .scope hSnot (by simp))
        have equal := Result.ok_injective ho1
        subst written
        rw [emit]
        simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        have h1' := found_congr (fun x => doneAt_cons (spotsL P) i.val S [] .scope x) h1
        have hl1 := found_length h1' X.cap
        -- typing
        obtain ⟨typedOut, typed, orderedType⟩ := typingStep hTyping X s S hsr out1 hl1
        obtain ⟨out2, ho2, h2⟩ := found_step h1' orderedType
          (doneAt_new (spotsL P) i.val S [.scope] .typing hSnot (by simp))
        have equalType := Result.ok_injective ho2
        subst typedOut
        rw [typed]
        simp only [bind_ok,uncurry]
        have h2' := found_congr (fun x => doneAt_cons (spotsL P) i.val S [.scope] .typing x) h2
        have hl2 := found_length h2' X.cap
        -- ranking
        obtain ⟨reported, ranked, valid⟩ := rankingStep hRank X s S hsr hSin out2 hl2
        obtain ⟨out3, ho3, h3⟩ := found_step h2' valid
          (doneAt_new (spotsL P) i.val S [.typing, .scope] .ranking hSnot (by simp))
        have equalRank := Result.ok_injective ho3
        subst reported
        rw [ranked]
        simp only [bind_ok,uncurry]
        have h3' := found_congr
          (fun x => (doneAt_cons (spotsL P) i.val S [.typing, .scope] .ranking x).trans
            (doneAt_all (spotsL P) i.val S hS x)) h3
        step as ⟨i2, hi2⟩
        obtain ⟨b,checked,iff⟩ := holds_spec X.env s S hsr hSin plan.reports.Rejection.Scope
          (fun k' hk' => absurd hk' (not_kindBefore_scope k'))
        have later : Writer.Through P A d.program d.annotations sh all out3 i2 :=
          trace.advance hlt hs X.inputs X.env.hsh.indexes X.env.hA hsr hSin
            ⟨b,checked,fun h => iff.mpr (accepted_holds h S .scope)⟩ emit typed
          ranked (j := i2) hi2
        refine ⟨by omega, ?_, later, by omega⟩
        rw [hi2]
        exact h3'
      · simp only [hlt, ↓reduceIte, spec_ok]
        have : i.val = (spotsL P).length := by
          have : ¬ i.val < all.val.length := fun h => hlt ((vec_len_lt all i).mpr h)
          omega
        rw [this] at hF
        exact ⟨out,rfl,hF,fun w => trace.finish hlt w⟩
    · exact ⟨by simp, ⟨[], by simp, List.nodup_nil, by simp⟩,fun _ _ _ _ _ tail => tail⟩
  obtain ⟨_, hv, v, rfl, hvF, checked⟩ := Lemma.Proofs.spec_imp_exists hloop
  have hrep'' : plan.reports d.program d.annotations = ok v := by
    unfold plan.reports plan.reports_into
    rw [hsh]
    simp only [bind_ok]
    rw [hall]
    simp only [bind_ok]
    rw [hv]
    simp only [bind_ok,uncurry]
  obtain ⟨xs, hxs, hnd', hmem⟩ := hvF
  have hall' : ∀ x ∈ Reports P A, x ∈ xs := by
    intro x hx
    refine (hmem x).mpr ⟨hx, ?_⟩
    rw [List.take_length]
    refine (spotsL_mem P x.spot).mpr ?_
    by_contra hn
    have hh := holds_outside P A x.spot hn x.kind
    exact (failsComplete P A x.kind x.spot).mpr ⟨x.reason, hx.1⟩ hh
  refine ⟨v, hrep'', ?_, ?_, forall₂_pairwise hxs hnd',sh,all,hsh,hall,checked⟩
  · intro r hr
    obtain ⟨x, hx, hrx⟩ := forall₂_mem_left hxs hr
    exact ⟨x, ((hmem x).mp hx).1, hrx⟩
  · intro x hx
    obtain ⟨r, hr, hrx⟩ := forall₂_mem_right hxs (hall' x hx)
    exact ⟨r, hr, hrx⟩

end Lemma.Link
