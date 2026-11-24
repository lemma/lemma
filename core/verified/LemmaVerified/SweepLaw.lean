import LemmaVerified.Laws
import LemmaVerified.SweepBoundaries

/-! The law of `change_points` (`CORE.md` 10.4). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning sweeps Rules

variable {plan : Plan} {request : Request} {owners : List intake.Owner}

/-- What is known of a request is known of it at another instant. -/
theorem Setting.atInstant (hs : Setting plan request owners) {s : calendar.Date}
    (h : Calendar.ValidDate s) : Setting plan (Rules.atInstant request s) owners :=
  ⟨hs.size, hs.premises, hs.layout, hs.bound, hs.small, h, hs.owners.length, hs.owners.root,
    hs.owners.instance', hs.owners.fits, hs.owners.ref, hs.owners.once, hs.owners.rows⟩

/-- There is one way that the entries depend on the instant. -/
theorem areDeps_unique {p : Program} {entries : List Entry} (he : EntriesOk p entries)
    {ds ds' : List Dep} (h : AreDeps p entries ds) (h' : AreDeps p entries ds') : ds = ds' := by
  have hu := deps_unique he (le_refl _) (fun i e _ hi => h.2 i e hi) fun i e _ hi => h'.2 i e hi
  refine List.ext_getElem? fun i => ?_
  rcases Nat.lt_or_ge i entries.length with hi | hi
  · exact hu i hi
  · rw [List.getElem?_eq_none (by rw [h.1]; exact hi),
      List.getElem?_eq_none (by rw [h'.1]; exact hi)]

/-- The segments so far, of a period that ends at a date. -/
inductive SegmentsOk (p : Program) (limits : Limits) (request : Request) (upTo : calendar.Date)
    (all : Segments) : Prop
  | running : all.running = true → all.refusal = none →
      all.request = atInstant request all.request.instant →
      Calendar.ValidDate all.request.instant →
      Chain p request upTo all.segments.val (some all.request.instant) →
      SegmentsOk p limits request upTo all
  | finished : all.running = false → all.refusal = none →
      Chain p request upTo all.segments.val none →
      SegmentsOk p limits request upTo all
  | refused {r} : all.running = false → all.refusal = some r →
      IsChangePoints p limits request upTo (.Refused r) →
      SegmentsOk p limits request upTo all

/-- How many segments there may be more. -/
def remaining (limits : Limits) (all : Segments) : Nat :=
  if all.running then limits.segments.val - all.segments.val.length + 1 else 0

/-- The boundary, when it is before the end of the period. -/
theorem sweeps_before_spec {next : Option calendar.Date} {upTo : calendar.Date}
    (h : ∀ d, next = some d → Calendar.ValidDate d) (hu : Calendar.ValidDate upTo) :
    sweeps.before next upTo ⦃ r =>
      r = next.filter fun d => Calendar.instant d < Calendar.instant upTo ⦄ := by
  unfold sweeps.before
  cases next with
  | none => simp
  | some d =>
    simp only
    unfold sweeps.when_before
    step with dates_compare_dates_spec (h d rfl) hu as ⟨o, ho⟩
    step with less_of ho as ⟨b, hb⟩
    split_ifs with hc
    · rw [spec_ok, Option.filter_some, ite_eq_left (by simpa using hb.mp hc)]
    · have : ¬ Calendar.instant d < Calendar.instant upTo := fun hx => hc (hb.mpr hx)
      rw [spec_ok, Option.filter_some, ite_eq_right (by simpa using this)]

theorem next_segment_spec (hs : Setting plan request owners) {upTo : calendar.Date}
    (hu : Calendar.ValidDate upTo) {all : Segments} (hrun : all.running = true)
    (href : all.refusal = none) (hreq : all.request = atInstant request all.request.instant)
    (hv : Calendar.ValidDate all.request.instant)
    (hlen : all.segments.val.length ≤ plan.limits.segments.val)
    (hchain : Chain plan.program request upTo all.segments.val (some all.request.instant)) :
    sweeps.next_segment plan upTo all ⦃ r =>
      SegmentsOk plan.program plan.limits request upTo r ∧
      r.segments.val.length ≤ plan.limits.segments.val ∧
      remaining plan.limits r < remaining plan.limits all ⦄ := by
  have hrem : remaining plan.limits all =
      plan.limits.segments.val - all.segments.val.length + 1 := ite_eq_left hrun
  unfold sweeps.next_segment
  simp only
  split_ifs with hc
  · have hlt : all.segments.val.length < plan.limits.segments.val := by
      clear hreq
      scalar_tac
    have hs' : Setting plan all.request owners := by
      rw [hreq]
      exact hs.atInstant hv
    step with sweep_spec hs' as ⟨answer, hsweep, t, ht, _hf, het⟩
    have hentries : EntriesOk plan.program answer.entries.val := by
      rw [het]
      exact TableOk.entriesOk ht
    rw [hreq] at hsweep
    step with entry_dependences_spec (entries := alloc.vec.Vec.deref answer.entries)
      (by rw [deref_val]; exact hentries) as ⟨o, ho⟩
    rw [deref_val] at ho
    cases o with
    | none =>
      simp only at ho ⊢
      unfold sweeps.refused
      rw [spec_ok]
      refine ⟨.refused rfl rfl ⟨hu, _, _, answer, hchain, hlt, hsweep,
        fun ds hds => absurd hds (ho ds)⟩, hlen, ?_⟩
      rw [hrem]
      simp [remaining]
    | some ds =>
      simp only at ho ⊢
      have hdeps : depsOf (alloc.vec.Vec.deref ds) = ds.val.map depOf := by simp [depsOf]
      rw [← hdeps] at ho
      have hdl : (alloc.vec.Vec.deref ds).val.length =
          (alloc.vec.Vec.deref answer.entries).val.length := by
        have := ho.1
        simpa [depsOf] using this
      unfold sweeps.add_segment
      step with sweeps_clock_spec (alloc.vec.Vec.deref ds) (alloc.vec.Vec.deref answer.outlets)
        (by
          intro n hn
          rw [deref_val] at hn
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hn
          obtain ⟨e, he, -⟩ := hsweep.2.made k n hk
          rw [hdl, deref_val]
          exact (List.getElem?_eq_some_iff.mp he).1) as ⟨b, hb⟩
      rw [deref_val] at hb
      split_ifs with hclock
      · unfold sweeps.refused
        rw [spec_ok]
        refine ⟨.refused rfl rfl ⟨hu, _, _, answer, hchain, hlt, hsweep, fun ds' hds' hno => ?_⟩,
          hlen, ?_⟩
        · rw [areDeps_unique hentries hds' ho] at hno
          obtain ⟨n, hn, hcl⟩ := hb.mp hclock
          exact hno n hn hcl
        · rw [hrem]
          simp [remaining]
      · have hno : NoClock answer (depsOf (alloc.vec.Vec.deref ds)) := fun n hn hcl =>
          hclock (hb.mpr ⟨n, hn, hcl⟩)
        step with next_boundary_spec hv (entries := alloc.vec.Vec.deref answer.entries)
          (by rw [deref_val]; exact hentries) hdl as ⟨next, hnext⟩
        rw [deref_val] at hnext
        have hvalid : ∀ d, next = some d → Calendar.ValidDate d := by
          rintro d rfl
          exact hnext.2.1.valid
        step with sweeps_before_spec hvalid hu as ⟨next', hn'⟩
        have hmore := Chain.more hchain hsweep ho hno hnext
        rw [← hn'] at hmore
        unfold sweeps.with_segment
        have hmax : all.segments.length < Usize.max := by
          clear hreq
          scalar_tac
        step as ⟨segments, hsegments⟩
        have hsl : segments.val.length = all.segments.val.length + 1 := by simp [hsegments]
        rw [← hsegments] at hmore
        cases hnx : next' with
        | none =>
          rw [hnx] at hmore
          simp only [spec_ok]
          refine ⟨.finished rfl href hmore, by omega, ?_⟩
          rw [hrem]
          simp [remaining]
        | some d =>
          rw [hnx] at hmore
          simp only [spec_ok]
          refine ⟨.running hrun href ?_ ?_ hmore, by omega, ?_⟩
          · rw [hreq]
            rfl
          · simp only
            rw [hnx] at hn'
            exact hvalid d (Option.filter_eq_some_iff.mp hn'.symm).1
          · rw [hrem]
            unfold remaining
            rw [ite_eq_left hrun]
            simp only
            omega
  · unfold sweeps.refused
    rw [spec_ok]
    have hfull : all.segments.val.length = plan.limits.segments.val := by
      clear hreq
      scalar_tac
    refine ⟨.refused rfl rfl ⟨hu, _, _, hchain, hfull⟩, hlen, ?_⟩
    rw [hrem]
    simp [remaining]

theorem segments_until_spec (hs : Setting plan request owners) {upTo : calendar.Date}
    (hu : Calendar.ValidDate upTo) : sweeps.segments_until plan request upTo
      ⦃ r => IsChangePoints plan.program plan.limits request upTo r ⦄ := by
  unfold sweeps.segments_until
  step with dates_compare_dates_spec hs.instant hu as ⟨o, ho⟩
  step with less_of ho as ⟨b, hb⟩
  have hloop : sweeps.segments_until_loop plan upTo
      ⟨request, alloc.vec.Vec.new Segment, none, b⟩ ⦃ q => ∃ all : Segments,
        q = (all.request, all.segments, all.refusal, all.running) ∧ all.running = false ∧
        SegmentsOk plan.program plan.limits request upTo all ∧
        all.segments.val.length ≤ plan.limits.segments.val ⦄ := by
    unfold sweeps.segments_until_loop
    apply loop.spec_decr_nat (measure := remaining plan.limits)
      (inv := fun all => SegmentsOk plan.program plan.limits request upTo all ∧
        all.segments.val.length ≤ plan.limits.segments.val)
    · rintro all ⟨hok, hlen⟩
      unfold sweeps.segments_until_loop.body
      split_ifs with hrun
      · cases hok with
        | running h1 h2 h3 h4 h5 =>
          step with next_segment_spec hs hu h1 h2 h3 h4 hlen h5 as ⟨r, hr, hrl, hrm⟩
          exact ⟨hr, hrl, hrm⟩
        | finished h1 _ _ => simp [h1] at hrun
        | refused h1 _ _ => simp [h1] at hrun
      · rw [spec_ok]
        exact ⟨all, rfl, by simpa using hrun, hok, hlen⟩
    · refine ⟨?_, by simp⟩
      cases hbv : b with
      | true => exact .running rfl rfl rfl hs.instant (by simpa using .start (hb.mp hbv))
      | false =>
        refine .finished rfl rfl ?_
        have : ¬ Calendar.instant request.instant < Calendar.instant upTo := fun hx => by
          simp [hb.mpr hx] at hbv
        simpa using Chain.empty (by omega)
  step with hloop as ⟨r, v, o1, b1, all, h1, h2, h3, h4, hrun, hok, hlen⟩
  subst h1 h2 h3 h4
  unfold sweeps.result
  cases hok with
  | running h _ _ _ _ => simp [h] at hrun
  | finished _ h hchain =>
    simp only [h, spec_ok]
    exact ⟨hu, hlen, hchain⟩
  | refused _ h hc =>
    simp only [h, spec_ok]
    exact hc

/-- 10.4: `change_points` always answers, and gives the segments of the period or why there are
none. -/
theorem sweep_law : SweepLaw := by
  intro p limits plan request upTo h hi
  obtain ⟨rfl, rfl, owners, hs⟩ := accepted_setting h hi
  apply spec_imp_exists
  unfold sweeps.change_points
  step with Calendar.is_valid_date_spec upTo as ⟨b, hb⟩
  split_ifs with hc
  · exact segments_until_spec hs (hb.mp hc)
  · rw [spec_ok]
    exact fun hx => hc (hb.mpr hx)

end Lemma.Proofs
