import Proofs.OpenKeys
import Proofs.SweepBoundaries

/-! The law of `change_points` (`CORE.md` 10.4), and the answers of its segments. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout evaluation.change_points Specification

variable {plan : Plan} {request : Request} {owners : List evaluation.intake.Owner}

/-- What is known of a request is known of it at another instant. -/
theorem Setting.atInstant (hs : Setting plan request owners) {s : math.calendar.Date}
    (h : Calendar.ValidDate s) : Setting plan (Specification.atInstant request s) owners :=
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

/-- 10.4: a sweep gives an answer for the swept places, with as many entries as the bound at most.
With the outlets of the results of the root, it is an answer of the request. -/
theorem sweep_answer_spec (hs : Setting plan request owners) :
    evaluation.change_points.sweep plan request ⦃ answer => IsSweep plan.program request answer ∧
      answer.entries.val.length ≤ plan.bound.val ∧
      ∃ outlets, AnswerOf plan.program plan.limits request
        { answer with outlets := outlets } ⦄ := by
  refine spec_mono (sweep_spec hs) ?_
  rintro answer ⟨h, hb, hborn, t, ht, hf, he⟩
  obtain ⟨outlets, ha⟩ := h.1
  exact ⟨h, hb, outlets, ⟨plan, owners, t, rfl, rfl, hs, ht, hf, he⟩, ha, hborn⟩

/-- A segment: the answer for the swept places at the instant where it starts. -/
structure SegmentOk (plan : Plan) (request : Request) (g : Segment) : Prop where
  sweep : IsSweep plan.program (Specification.atInstant request g.from) g.answer
  bounded : g.answer.entries.val.length ≤ plan.bound.val
  answerOf : ∃ outlets, AnswerOf plan.program plan.limits (Specification.atInstant request g.from)
    { g.answer with outlets := outlets }

/-- The segments so far, of a period that ends at a date. -/
inductive SegmentsOk (p : Program) (limits : Limits) (request : Request) (upTo : math.calendar.Date)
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
theorem sweeps_before_spec {next : Option math.calendar.Date} {upTo : math.calendar.Date}
    (h : ∀ d, next = some d → Calendar.ValidDate d) (hu : Calendar.ValidDate upTo) :
    evaluation.change_points.before next upTo ⦃ r =>
      r = next.filter fun d => Calendar.instant d < Calendar.instant upTo ⦄ := by
  unfold evaluation.change_points.before
  cases next with
  | none => simp
  | some d =>
    simp only
    unfold evaluation.change_points.when_before
    step with dates_compare_dates_spec (h d rfl) hu as ⟨o, ho⟩
    step with less_of ho as ⟨b, hb⟩
    split_ifs with hc
    · rw [spec_ok, Option.filter_some, ite_eq_left (by simpa using hb.mp hc)]
    · have : ¬ Calendar.instant d < Calendar.instant upTo := fun hx => hc (hb.mpr hx)
      rw [spec_ok, Option.filter_some, ite_eq_right (by simpa using this)]

theorem next_segment_spec (hs : Setting plan request owners) {upTo : math.calendar.Date}
    (hu : Calendar.ValidDate upTo) {all : Segments} (hrun : all.running = true)
    (href : all.refusal = none) (hreq : all.request = atInstant request all.request.instant)
    (hv : Calendar.ValidDate all.request.instant)
    (hlen : all.segments.val.length ≤ plan.limits.segments.val)
    (hchain : Chain plan.program request upTo all.segments.val (some all.request.instant))
    (hall : ∀ g ∈ all.segments.val, SegmentOk plan request g) :
    evaluation.change_points.next_segment plan upTo all ⦃ r =>
      SegmentsOk plan.program plan.limits request upTo r ∧
      r.segments.val.length ≤ plan.limits.segments.val ∧
      (∀ g ∈ r.segments.val, SegmentOk plan request g) ∧
      remaining plan.limits r < remaining plan.limits all ⦄ := by
  have hrem : remaining plan.limits all =
      plan.limits.segments.val - all.segments.val.length + 1 := ite_eq_left hrun
  unfold evaluation.change_points.next_segment
  simp only
  split_ifs with hc
  · have hlt : all.segments.val.length < plan.limits.segments.val := by
      clear hreq
      scalar_tac
    have hs' : Setting plan all.request owners := by
      rw [hreq]
      exact hs.atInstant hv
    step with sweep_answer_spec hs' as ⟨answer, hsweep, hbound, outlets, hanswer⟩
    have hentries : EntriesOk plan.program answer.entries.val := by
      obtain ⟨plan', owners', t, hp, -, -, ht, -, het⟩ := hanswer.table
      rw [← hp, show answer.entries = t.entries from het]
      exact TableOk.entriesOk ht
    rw [hreq] at hsweep hanswer
    step with entry_dependences_spec (entries := alloc.vec.Vec.deref answer.entries)
      (by rw [deref_val]; exact hentries) as ⟨o, ho⟩
    rw [deref_val] at ho
    cases o with
    | none =>
      simp only at ho ⊢
      unfold evaluation.change_points.refused
      rw [spec_ok]
      refine ⟨.refused rfl rfl ⟨hu, _, _, answer, hchain, hlt, hsweep,
        fun ds hds => absurd hds (ho ds)⟩, hlen, hall, ?_⟩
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
      unfold evaluation.change_points.add_segment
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
      · unfold evaluation.change_points.refused
        rw [spec_ok]
        refine ⟨.refused rfl rfl ⟨hu, _, _, answer, hchain, hlt, hsweep, fun ds' hds' hno => ?_⟩,
          hlen, hall, ?_⟩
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
        unfold evaluation.change_points.with_segment
        have hmax : all.segments.length < Usize.max := by
          clear hreq
          scalar_tac
        step as ⟨segments, hsegments⟩
        have hsl : segments.val.length = all.segments.val.length + 1 := by simp [hsegments]
        rw [← hsegments] at hmore
        have hall' : ∀ g ∈ segments.val, SegmentOk plan request g := by
          intro g hg
          rw [hsegments, List.mem_append, List.mem_singleton] at hg
          rcases hg with hg | rfl
          · exact hall g hg
          · exact ⟨hsweep, hbound, outlets, hanswer⟩
        cases hnx : next' with
        | none =>
          rw [hnx] at hmore
          simp only [spec_ok]
          refine ⟨.finished rfl href hmore, by omega, hall', ?_⟩
          rw [hrem]
          simp [remaining]
        | some d =>
          rw [hnx] at hmore
          simp only [spec_ok]
          refine ⟨.running hrun href ?_ ?_ hmore, by omega, hall', ?_⟩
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
  · unfold evaluation.change_points.refused
    rw [spec_ok]
    have hfull : all.segments.val.length = plan.limits.segments.val := by
      clear hreq
      scalar_tac
    refine ⟨.refused rfl rfl ⟨hu, _, _, hchain, hfull⟩, hlen, hall, ?_⟩
    rw [hrem]
    simp [remaining]

theorem segments_until_spec (hs : Setting plan request owners) {upTo : math.calendar.Date}
    (hu : Calendar.ValidDate upTo) : evaluation.change_points.segments_until plan request upTo
      ⦃ r => IsChangePoints plan.program plan.limits request upTo r ∧
        ∀ segments, r = .Segments segments → ∀ g ∈ segments.val, SegmentOk plan request g ⦄ := by
  unfold evaluation.change_points.segments_until
  step with dates_compare_dates_spec hs.instant hu as ⟨o, ho⟩
  step with less_of ho as ⟨b, hb⟩
  have hloop : evaluation.change_points.segments_until_loop plan upTo
      ⟨request, alloc.vec.Vec.new Segment, none, b⟩ ⦃ q => ∃ all : Segments,
        q = (all.request, all.segments, all.refusal, all.running) ∧ all.running = false ∧
        SegmentsOk plan.program plan.limits request upTo all ∧
        all.segments.val.length ≤ plan.limits.segments.val ∧
        ∀ g ∈ all.segments.val, SegmentOk plan request g ⦄ := by
    unfold evaluation.change_points.segments_until_loop
    apply loop.spec_decr_nat (measure := remaining plan.limits)
      (inv := fun all => SegmentsOk plan.program plan.limits request upTo all ∧
        all.segments.val.length ≤ plan.limits.segments.val ∧
        ∀ g ∈ all.segments.val, SegmentOk plan request g)
    · rintro all ⟨hok, hlen, hall⟩
      unfold evaluation.change_points.segments_until_loop.body
      split_ifs with hrun
      · cases hok with
        | running h1 h2 h3 h4 h5 =>
          step with next_segment_spec hs hu h1 h2 h3 h4 hlen h5 hall as ⟨r, hr, hrl, hra, hrm⟩
          exact ⟨hr, hrl, hra, hrm⟩
        | finished h1 _ _ => simp [h1] at hrun
        | refused h1 _ _ => simp [h1] at hrun
      · rw [spec_ok]
        exact ⟨all, rfl, by simpa using hrun, hok, hlen, hall⟩
    · refine ⟨?_, by simp, by simp⟩
      cases hbv : b with
      | true => exact .running rfl rfl rfl hs.instant (by simpa using .start (hb.mp hbv))
      | false =>
        refine .finished rfl rfl ?_
        have : ¬ Calendar.instant request.instant < Calendar.instant upTo := fun hx => by
          simp [hb.mpr hx] at hbv
        simpa using Chain.empty (by omega)
  step with hloop as ⟨r, v, o1, b1, all, h1, h2, h3, h4, hrun, hok, hlen, hall⟩
  subst h1 h2 h3 h4
  unfold evaluation.change_points.result
  cases hok with
  | running h _ _ _ _ => simp [h] at hrun
  | finished _ h hchain =>
    simp only [h, spec_ok]
    exact ⟨⟨hu, hlen, hchain⟩, fun _ hx => ChangePoints.Segments.inj hx ▸ hall⟩
  | refused _ h hc =>
    simp only [h, spec_ok]
    exact ⟨hc, fun _ hx => by cases hx⟩

theorem change_points_spec (hs : Setting plan request owners) (upTo : math.calendar.Date) :
    evaluation.change_points.change_points ⟨plan, request⟩ upTo
      ⦃ r => IsChangePoints plan.program plan.limits request upTo r ∧
        ∀ segments, r = .Segments segments → ∀ g ∈ segments.val, SegmentOk plan request g ⦄ := by
  unfold evaluation.change_points.change_points
  step with Calendar.is_valid_date_spec upTo as ⟨b, hb⟩
  split_ifs with hc
  · exact segments_until_spec hs (hb.mp hc)
  · rw [spec_ok]
    exact ⟨fun hx => hc (hb.mpr hx), fun _ hx => by cases hx⟩

/-- 10.4: `change_points` always answers, and gives the segments of the period or why there are
none. -/
theorem sweep_law : SweepLaw := by
  intro p rk limits plan request upTo h hi
  obtain ⟨rfl, rfl, owners, hs⟩ := accepted_setting h hi
  exact spec_imp_exists (spec_mono (change_points_spec hs upTo) fun _ hr => hr.1)

/-! ## Accepted requests -/

section

variable {p : Program} {rk : Ranking} {limits : Limits} {answer : Answer} {upTo : math.calendar.Date}
  {segments : alloc.vec.Vec Segment} {g : Segment}

/-- 12, theorem 2: there is an answer for the swept places, with as many entries as the bound at
most. -/
theorem sweep_exists (h : planning.plan p rk limits = ok (.Accepted plan))
    (hi : evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩)) : ∃ answer,
      evaluation.change_points.sweep plan request = ok answer ∧ IsSweep p request answer ∧
      answer.entries.val.length ≤ plan.bound.val := by
  obtain ⟨rfl, rfl, owners, hs⟩ := accepted_setting h hi
  exact spec_imp_exists (spec_mono (sweep_answer_spec hs) fun _ hr => ⟨hr.1, hr.2.1⟩)

/-- What holds of the answers of `eval` holds of the frames and the entries of a sweep. -/
theorem sweep_answers (h : planning.plan p rk limits = ok (.Accepted plan))
    (hi : evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩))
    (ha : evaluation.change_points.sweep plan request = ok answer) :
    ∃ outlets, AnswerOf p limits request { answer with outlets := outlets } := by
  obtain ⟨rfl, rfl, owners, hs⟩ := accepted_setting h hi
  have hr := sweep_answer_spec hs
  rw [ha, spec_ok] at hr
  exact hr.2.2

theorem segments_ok (h : planning.plan p rk limits = ok (.Accepted plan))
    (hi : evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩))
    (hc : evaluation.change_points.change_points ⟨plan, request⟩ upTo = ok (.Segments segments))
    (hg : g ∈ segments.val) : SegmentOk plan request g := by
  obtain ⟨rfl, rfl, owners, hs⟩ := accepted_setting h hi
  have hr := change_points_spec hs upTo
  rw [hc, spec_ok] at hr
  exact hr.2 segments rfl g hg

/-- 12, theorem 2, for the segments: each has an answer for the swept places at the instant where
it starts, with as many entries as the bound at most. -/
theorem segment_exists (h : planning.plan p rk limits = ok (.Accepted plan))
    (hi : evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩))
    (hc : evaluation.change_points.change_points ⟨plan, request⟩ upTo = ok (.Segments segments))
    (hg : g ∈ segments.val) : IsSweep p (Specification.atInstant request g.from) g.answer ∧
      g.answer.entries.val.length ≤ plan.bound.val := by
  have hok := segments_ok h hi hc hg
  obtain ⟨rfl, -⟩ := accepted_setting h hi
  exact ⟨hok.sweep, hok.bounded⟩

/-- What holds of the answers of `eval` holds of the frames and the entries of the segments, at the
instants where they start. -/
theorem segment_answers (h : planning.plan p rk limits = ok (.Accepted plan))
    (hi : evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩))
    (hc : evaluation.change_points.change_points ⟨plan, request⟩ upTo = ok (.Segments segments))
    (hg : g ∈ segments.val) : ∃ outlets, AnswerOf p limits (Specification.atInstant request g.from)
      { g.answer with outlets := outlets } := by
  have hok := segments_ok h hi hc hg
  obtain ⟨rfl, rfl, -⟩ := accepted_setting h hi
  exact hok.answerOf

/-! ## The keys of swept places -/

variable {outlets : alloc.vec.Vec Usize}

/-- A place that the value of an entry holds is not of a request value. -/
theorem AnswerOf.holds_noGiven (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {v : Val} (hv : out e.analysis.outcome = .value v) {pl : Place}
    (hp : Holds p answer.frames.val v pl) : NotGiven p pl := by
  have items : ∀ {i pl}, Holds p answer.frames.val (item i) pl → NotGiven p pl := by
    intro i pl hp
    obtain ⟨w, definition, f, -, hd, hf, rfl⟩ := item_holds hp
    obtain ⟨d, hd⟩ := definitionAt_mem hd
    exact field_noGiven h.premises hd hf w
  obtain ⟨x, hx, rfl⟩ := out_value hv
  cases x with
  | Item i => exact items hp
  | List es =>
    obtain ⟨x, hxm, rfl | ⟨i, -, hi⟩⟩ := list_holds hp
    · obtain ⟨node, -, hn, -⟩ := h.isAnswer.ruled e he
      cases h.typed he node hn _ hx with
      | list _ _ hes =>
        cases hes _ hxm with
        | place hp => exact hp.read
    · exact items hi

/-- A swept place is not of a request value. -/
theorem AnswerOf.swept_noGiven
    (h : AnswerOf p limits request { answer with outlets := outlets }) (hs : IsSwept p answer)
    {n : Usize} (hn : n ∈ answer.outlets.val) {e : Entry}
    (he : answer.entries.val[n.val]? = some e) : NotGiven p e.place := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hn
  obtain ⟨e', he', hb⟩ := hs.made k n hk
  obtain rfl := Option.some.inj (he.symm.trans he')
  rcases hb with ⟨d, hd, o, ho, hp⟩ | ⟨j, m, x, v, -, -, hx, hv, hp⟩
  · rw [hp]
    obtain ⟨⟨-, -, -, -, -, -, hos, -⟩, -⟩ := premises_definition h.premises hd
    exact scope_noGiven (hos o ho) _
  · exact h.holds_noGiven (List.mem_of_getElem? hx) hv hp

/-- 12, theorem 4, for the swept places: every key of a veto for missing data is of a required
parameter that nothing binds and the request does not provide, and whose place is demanded. -/
theorem AnswerOf.swept_required
    (h : AnswerOf p limits request { answer with outlets := outlets }) (hs : IsSwept p answer)
    {n : Usize} (hn : n ∈ answer.outlets.val) {e : Entry}
    (he : answer.entries.val[n.val]? = some e) {K : Set Place}
    (hK : (reading e.analysis).outcome = .veto (.missing K)) :
    ∀ k ∈ K, RequiredKey p request { answer with outlets := outlets } k ∧
      ∃ j, Provenance.Demands { answer with outlets := outlets } n.val j ∧
        (answer.entries.val[j]?).map (·.place) = some k :=
  h.required he (h.swept_noGiven hs hn he) hK

/-- 10.2, for the swept places: every open key is of a required parameter that nothing binds and the
request does not provide. -/
theorem AnswerOf.swept_open
    (h : AnswerOf p limits request { answer with outlets := outlets }) (hs : IsSwept p answer)
    {n : Usize} (hn : n ∈ answer.outlets.val) {e : Entry}
    (he : answer.entries.val[n.val]? = some e) :
    ∀ k ∈ (reading e.analysis).openKeys,
      RequiredKey p request { answer with outlets := outlets } k :=
  h.open_required (List.mem_of_getElem? he) (h.swept_noGiven hs hn he)

end

end Lemma.Proofs
