import Proofs.Frames
import Proofs.Walks

/-! Choices (`CORE.md` 7.6). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout evaluation.table evaluation.choices Specification

/-- The branches whose condition is not settled, around what is inside. -/
noncomputable def foldUnsettled (es : List Entry) (us : List Unsettled) (inside : Reading) :
    Reading :=
  us.foldr (fun u r => Specification.branch (readingAt es u.condition.val) (readingAt es u.body.val) r)
    inside

/-- A place whose outcome is one of a type at a key: it is below the key, in the same instance. -/
structure BodyIs (p : Program) (frames : List Frame) (key : Key) (T : Ty) (pl : Place) :
    Prop where
  valid : Valid p frames pl
  below : (keyAt p frames pl).Below key
  inst : (keyAt p frames pl).inst = key.inst
  typed : HasType p pl.term T

theorem BodyIs.frames {p : Program} {frames : List Frame} {key : Key} {T : Ty} {pl : Place}
    (more : List Frame) (h : BodyIs p frames key T pl) : BodyIs p (frames ++ more) key T pl where
  valid := h.valid.extend more
  below := by rw [keyAt_extend more h.valid]; exact h.below
  inst := by rw [keyAt_extend more h.valid]; exact h.inst
  typed := h.typed

theorem BodyIs.outcome {plan : Plan} {request : Request} {pending : List Place}
    {t : evaluation.table.Table} {key : Key} {T : Ty} {pl : Place}
    (h : BodyIs plan.program t.frames.val key T pl) (hok : TableIs plan request pending t)
    {e : Entry} (he : e ∈ t.entries.val) (hp : e.place = pl) :
    OutcomeIs plan.program t.frames.val key e.analysis.outcome T := by
  subst hp
  obtain ⟨node, hn, hs⟩ := h.typed
  exact (hok.typed e he node hn).lift (fun _ hx => hx.trans h.below) hs (.inr h.inst)

/-- A choice after the branches it has read. -/
structure ChoiceAt (p : Program) (frames : List Frame) (key : Key) (T : Ty) (es : List Entry) (ps : List (Place × Place)) (d : Option Place)
    (c : Choosing) : Prop where
  le : c.branches.val ≤ ps.length
  scope : ∀ u ∈ c.unsettled.val, u.condition.val < es.length ∧ u.body.val < es.length ∧
    ¬ (readingAt es u.condition.val).Settled
  count : c.unsettled.val.length ≤ c.branches.val
  room : c.«end» = none → c.reads.val.length ≤ 2 * c.branches.val
  wf : ∀ a, c.«end» = some a → Wf (placesOf p frames) a
  typed : ∀ a, c.«end» = some a → OutcomeIs p frames key a.outcome T
  bodies : ∀ u ∈ c.unsettled.val, OutcomeIs p frames key (analysisOf es u.body.val).outcome T
  value : ∀ α, Agree es α → choose α ps d = foldUnsettled es c.unsettled.val
    (match c.«end» with
      | none => choose α (ps.drop c.branches.val) d
      | some a => reading a)
  reads : ∃ places, Reads es c.reads.val places ∧ ∀ α, Agree es α →
    chooseReads α ps d true = places ++
      (match c.«end» with
        | none => chooseReads α (ps.drop c.branches.val) d c.demanded
        | some _ => [])

theorem foldUnsettled_extend {es : List Entry} {us : List Unsettled} (e : Entry) (r : Reading)
    (h : ∀ u ∈ us, u.condition.val < es.length ∧ u.body.val < es.length ∧
      ¬ (readingAt es u.condition.val).Settled) :
    foldUnsettled (es ++ [e]) us r = foldUnsettled es us r := by
  unfold foldUnsettled
  induction us with
  | nil => rfl
  | cons u us ih =>
    have hu := h u List.mem_cons_self
    rw [List.foldr_cons, List.foldr_cons, ih fun v hv => h v (List.mem_cons_of_mem _ hv),
      readingAt_extend e hu.1, readingAt_extend e hu.2.1]

theorem ChoiceAt.frames {p : Program} {frames : List Frame} {key : Key} {T : Ty} {es : List Entry}
    {ps : List (Place × Place)} {d : Option Place} {c : Choosing} (more : List Frame)
    (h : ChoiceAt p frames key T es ps d c) : ChoiceAt p (frames ++ more) key T es ps d c :=
  { h with
    wf := fun a ha => (h.wf a ha).mono (placesOf_mono p frames more)
    typed := fun a ha => (h.typed a ha).extend more
    bodies := fun u hu => (h.bodies u hu).extend more }

theorem ChoiceAt.extend {p : Program} {frames : List Frame} {key : Key} {T : Ty} {es : List Entry} {ps : List (Place × Place)} {d : Option Place}
    {c : Choosing} (e : Entry) (h : ChoiceAt p frames key T es ps d c) : ChoiceAt p frames key T (es ++ [e]) ps d c where
  le := h.le
  scope u hu := by
    obtain ⟨h1, h2, h3⟩ := h.scope u hu
    rw [readingAt_extend e h1]
    exact ⟨by simp; omega, by simp; omega, h3⟩
  count := h.count
  room := h.room
  wf := h.wf
  typed := h.typed
  bodies u hu := by
    have h2 := (h.scope u hu).2.1
    have := h.bodies u hu
    unfold analysisOf at this ⊢
    rw [List.getElem?_append_left h2]
    exact this
  value α hα := by
    rw [foldUnsettled_extend e _ h.scope]
    exact h.value α hα.extend
  reads := by
    obtain ⟨places, hr, hp⟩ := h.reads
    exact ⟨places, hr.extend e, fun α hα => hp α hα.extend⟩

variable {plan : Plan} {request : Request} {owners : List evaluation.intake.Owner} {pending : List Place}
  {U : Universe} {t : evaluation.table.Table} {key : Key} {T : Ty}

@[step]
theorem no_branches_spec (p : Program) (frames : List Frame) (key : Key) (T : Ty) (es : List Entry) (ps : List (Place × Place))
    (d : Option Place) : evaluation.choices.no_branches ⦃ c => ChoiceAt p frames key T es ps d c ∧ c.«end» = none ⦄ := by
  unfold evaluation.choices.no_branches
  simp only [spec_ok]
  refine ⟨⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_, ⟨[], by simpa using Reads.nil es, ?_⟩⟩,
    trivial⟩
  · simp [foldUnsettled]
  · simp

/-- A choice reads the place, whatever is known of those without an entry. -/
def ChoiceNeeds (es : List Entry) (ps : List (Place × Place)) (d : Option Place) (pl : Place) :
    Prop :=
  ∀ α, Agree es α → ∃ b, (pl, b) ∈ chooseReads α ps d true

/-- What one more branch, or the default, makes of a choice. -/
def ScanOk (plan : Plan) (key : Key) (T : Ty) (t : evaluation.table.Table) (ps : List (Place × Place))
    (d : Option Place) (c : Choosing) (s : Scanning) : Prop :=
  (∃ pl, s.need = some pl ∧ s.choosing = c ∧ Absent plan t pl ∧
    (d = some pl ∨ ∃ b ∈ ps, pl = b.1 ∨ pl = b.2) ∧ ChoiceNeeds t.entries.val ps d pl) ∨
  (s.need = none ∧ ChoiceAt plan.program t.frames.val key T t.entries.val ps d s.choosing ∧
    c.branches.val ≤ s.choosing.branches.val ∧
    (s.choosing.«end» = none → s.choosing.branches.val = c.branches.val + 1))

theorem foldUnsettled_append (es : List Entry) (us : List Unsettled) (u : Unsettled)
    (r : Reading) : foldUnsettled es (us ++ [u]) r = foldUnsettled es us
      (Specification.branch (readingAt es u.condition.val) (readingAt es u.body.val) r) := by
  simp [foldUnsettled, List.foldr_append]

@[step]
theorem scanned_spec (c : Choosing) :
    evaluation.choices.scanned c ⦃ s => s.choosing = c ∧ s.need = none ⦄ := by
  unfold evaluation.choices.scanned
  simp

@[step]
theorem with_unsettled_spec (us : alloc.vec.Vec Unsettled) (c b : Usize)
    (h : us.length < Usize.max) :
    evaluation.choices.with_unsettled us c b ⦃ r => r.val = us.val ++ [⟨c, b⟩] ⦄ := by
  unfold evaluation.choices.with_unsettled
  step*

/-- A choice that has read its condition at a position: what it is and what it reads next. -/
theorem choose_drop {α : Analyses} {ps : List (Place × Place)} {n : Nat} {d : Option Place}
    (h : n < ps.length) : choose α (ps.drop n) d =
      Specification.branch (α (ps[n]).1) (α (ps[n]).2) (choose α (ps.drop (n + 1)) d) := by
  rw [List.drop_eq_getElem_cons h, Specification.choose]

section

variable {α : Analyses} {ps : List (Place × Place)} {n : Nat} {d : Option Place} {w : Bool} {a : Reading}

theorem chooseReads_true (h : n < ps.length) (ha : α (ps[n]).1 = a) (hs : a.Settled)
    (ho : a.outcome = .value (.boolean true)) :
    chooseReads α (ps.drop n) d w = [((ps[n]).1, w), ((ps[n]).2, w)] := by
  subst ha
  rw [List.drop_eq_getElem_cons h]
  unfold chooseReads
  simp [hs, ho]

theorem chooseReads_false (h : n < ps.length) (ha : α (ps[n]).1 = a) (hs : a.Settled)
    {v : Val} (ho : a.outcome = .value v) (hv : v ≠ .boolean true) :
    chooseReads α (ps.drop n) d w = ((ps[n]).1, w) :: chooseReads α (ps.drop (n + 1)) d w := by
  subst ha
  rw [List.drop_eq_getElem_cons h]
  conv_lhs => unfold chooseReads
  simp [hs, ho, hv]

theorem chooseReads_veto (h : n < ps.length) (ha : α (ps[n]).1 = a) (hs : a.Settled) {r : Why}
    (ho : a.outcome = .veto r) :
    chooseReads α (ps.drop n) d w = [((ps[n]).1, w)] := by
  subst ha
  rw [List.drop_eq_getElem_cons h]
  unfold chooseReads
  simp [hs, ho]

open Classical in
theorem chooseReads_unsettled (h : n < ps.length) (ha : α (ps[n]).1 = a) (hs : ¬ a.Settled) :
    chooseReads α (ps.drop n) d w = ((ps[n]).1, w) ::
      ((ps[n]).2, w && decide (a.outcome = .value (.boolean true))) ::
      chooseReads α (ps.drop (n + 1)) d
        (w && decide (∃ v, a.outcome = .value v ∧ v ≠ .boolean true)) := by
  subst ha
  rw [List.drop_eq_getElem_cons h]
  conv_lhs => unfold chooseReads
  simp [hs]

end

section

variable {ps : List (Place × Place)} {d : Option Place} {c : Choosing} {u : Usize} {e : Entry}

/-- What is common to the steps that read a condition. -/
structure AtCondition (plan : Plan) (request : Request) (owners : List evaluation.intake.Owner)
    (pending : List Place) (key : Key) (T : Ty) (t : evaluation.table.Table) (ps : List (Place × Place)) (d : Option Place)
    (c : Choosing) (u : Usize) (e : Entry) : Prop where
  setting : Setting plan request owners
  ok : TableIs plan request pending t
  choice : ChoiceAt plan.program t.frames.val key T t.entries.val ps d c
  isOpen : c.«end» = none
  lt : c.branches.val < ps.length
  size : ps.length ≤ 1073741823
  entry : t.entries.val[u.val]? = some e
  place : (ps[c.branches.val]).1 = e.place
  bodies : ∀ b ∈ ps, BodyIs plan.program t.frames.val key T b.2

theorem AtCondition.branches_lt (h : AtCondition plan request owners pending key T t ps d c u e) :
    c.branches.val + 1 < Usize.max ∧ c.reads.val.length + 2 < Usize.max ∧
      c.unsettled.val.length < Usize.max := by
  have h1 := h.lt
  have h2 := h.size
  have h3 := h.choice.room h.isOpen
  have h4 := h.choice.count
  refine ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩

/-- What an open choice reads next. -/
theorem ChoiceAt.needs {p : Program} {frames : List Frame} {key : Key} {T : Ty} {es : List Entry}
    {c : Choosing} (h : ChoiceAt p frames key T es ps d c) (hopen : c.«end» = none) {pl : Place}
    (hr : ∀ α, Agree es α → ∃ b, (pl, b) ∈ chooseReads α (ps.drop c.branches.val) d c.demanded) :
    ChoiceNeeds es ps d pl := by
  intro α hα
  obtain ⟨places, -, hp⟩ := h.reads
  obtain ⟨b, hb⟩ := hr α hα
  exact ⟨b, by rw [hp α hα, hopen]; exact List.mem_append_right _ hb⟩

/-- A settled condition that is false, or a veto. -/
theorem choose_past_spec (h : AtCondition plan request owners pending key T t ps d c u e)
    (hs : (reading e.analysis).Settled) (r : Option Analysis)
    (hr : (r = none ∧ ∃ v, (reading e.analysis).outcome = .value v ∧ v ≠ .boolean true) ∨
      ∃ a w, r = some a ∧ (reading e.analysis).outcome = .veto w ∧ reading a = fixed w ∧
        Wf (placesOf plan.program t.frames.val) a) :
    evaluation.choices.choose_past u r c ⦃ s => ScanOk plan key T t ps d c s ⦄ := by
  unfold evaluation.choices.choose_past
  obtain ⟨hb1, hb2, hb3⟩ := h.branches_lt
  have hlt := h.lt
  step as ⟨i, hi⟩
  step as ⟨v, hv⟩
  step as ⟨s, hs1, hs2⟩
  right
  refine ⟨hs2, ?_, by rw [hs1]; simp only; omega, fun _ => by rw [hs1]; exact hi⟩
  rw [hs1]
  have hc := h.choice
  have hα : ∀ α, Agree t.entries.val α → α (ps[c.branches.val]).1 = reading e.analysis :=
    fun α hα => by rw [h.place]; exact hα e (List.mem_of_getElem? h.entry)
  refine ⟨by simp only; have := h.lt; omega, hc.scope, by simp only; have := hc.count; omega,
    by intro _; simp only [hv, List.length_append, List.length_singleton]; have := hc.room h.isOpen; omega,
    ?_, ?_, hc.bodies, ?_, ?_⟩
  · rcases hr with ⟨rfl, -⟩ | ⟨a, w, rfl, -, -, hw⟩
    · simp
    · intro a' ha'; injection ha' with ha'; exact ha' ▸ hw
  · rcases hr with ⟨rfl, -⟩ | ⟨a, w, rfl, -, ha, -⟩
    · simp
    · intro a' ha' v hav
      injection ha' with ha'
      subst ha'
      have := congrArg Reading.outcome ha
      simp [reading, out, hav, fixed] at this
  · intro α hag
    rw [hc.value α hag, h.isOpen]
    simp only [choose_drop h.lt, hα α hag, Specification.branch, hs, ite_true]
    rcases hr with ⟨rfl, v', ho, hv'⟩ | ⟨a, w, rfl, ho, ha, -⟩
    · rw [ho]
      simp only [hi]
    · simp only [ho, ha]
  · obtain ⟨places, hrd, hp⟩ := hc.reads
    refine ⟨places ++ [(e.place, c.demanded)], ?_, fun α hag => ?_⟩
    · simp only [hv]
      exact hrd.push h.entry _
    · rw [hp α hag, h.isOpen]
      rcases hr with ⟨rfl, v', ho, hv'⟩ | ⟨a, w, rfl, ho, ha, -⟩
      · simp only [chooseReads_false hlt (hα α hag) hs ho hv', h.place, hi]
        simp
      · simp only [chooseReads_veto hlt (hα α hag) hs ho, h.place]
        simp

/-- A settled condition that is true. -/
theorem choose_body_spec (h : AtCondition plan request owners pending key T t ps d c u e)
    (hs : (reading e.analysis).Settled)
    (ho : (reading e.analysis).outcome = .value (.boolean true)) :
    evaluation.choices.choose_body plan.layout t u (ps[c.branches.val]'h.lt).2 c
      ⦃ s => ScanOk plan key T t ps d c s ⦄ := by
  unfold evaluation.choices.choose_body
  obtain ⟨hb1, hb2, hb3⟩ := h.branches_lt
  have hlt := h.lt
  have hmem := List.getElem_mem h.lt
  have hfind := find_spec h.setting h.ok (h.bodies _ hmem).valid
  step with hfind as ⟨o, ho'⟩
  cases o with
  | none =>
    simp only [spec_ok]
    refine .inl ⟨_, rfl, rfl, ho', .inr ⟨_, hmem, .inr rfl⟩, h.choice.needs h.isOpen fun α hα => ?_⟩
    exact ⟨c.demanded, by
      rw [chooseReads_true hlt (h.place ▸ hα e (List.mem_of_getElem? h.entry)) hs ho]; simp⟩
  | some v =>
    simp only
    obtain ⟨e', he', hp'⟩ := ho'
    step as ⟨r1, hr1⟩
    step as ⟨i, hi⟩
    have : r1.length < Usize.max := by simp [hr1]; omega
    step as ⟨r2, hr2⟩
    have hix := index_entry he'
    step with hix as ⟨e2, he2⟩
    subst he2
    step as ⟨a, ha⟩
    step as ⟨s, hs1, hs2⟩
    right
    refine ⟨hs2, ?_, by rw [hs1]; simp only; omega, fun hn => by rw [hs1] at hn; simp at hn⟩
    rw [hs1]
    have hc := h.choice
    have hα : ∀ α, Agree t.entries.val α → α (ps[c.branches.val]).1 = reading e.analysis :=
      fun α hα => by rw [h.place]; exact hα e (List.mem_of_getElem? h.entry)
    have hα' : ∀ α, Agree t.entries.val α → α (ps[c.branches.val]).2 = reading e2.analysis :=
      fun α hα => by rw [← hp']; exact hα e2 (List.mem_of_getElem? he')
    refine ⟨by simp only; have := h.lt; omega, hc.scope, by simp only; have := hc.count; omega,
      ?_, ?_, ?_, hc.bodies, ?_, ?_⟩
    · intro _
      simp only [hr2, hr1, List.length_append, List.length_singleton]
      have := hc.room h.isOpen; omega
    · intro a' ha'
      injection ha' with ha'
      rw [← ha', ha]
      exact h.ok.wf e2 (List.mem_of_getElem? he')
    · intro a' ha'
      injection ha' with ha'
      rw [← ha', ha]
      exact (h.bodies _ hmem).outcome h.ok (List.mem_of_getElem? he') hp'
    · intro α hag
      rw [hc.value α hag, h.isOpen]
      simp only [choose_drop h.lt, hα α hag, hα' α hag, Specification.branch, hs, ite_true, ho, ha]
    · obtain ⟨places, hrd, hp⟩ := hc.reads
      refine ⟨places ++ [(e.place, c.demanded)] ++ [(e2.place, c.demanded)], ?_, fun α hag => ?_⟩
      · simp only [hr2, hr1]
        exact (hrd.push h.entry _).push he' _
      · rw [hp α hag, h.isOpen]
        simp only [chooseReads_true hlt (hα α hag) hs ho, h.place, hp']
        simp

/-- A condition that is not settled. -/
theorem choose_unsettled_spec (h : AtCondition plan request owners pending key T t ps d c u e)
    (hs : ¬ (reading e.analysis).Settled) :
    evaluation.choices.choose_unsettled plan.layout t u (ps[c.branches.val]'h.lt).2 c
      ⦃ s => ScanOk plan key T t ps d c s ⦄ := by
  classical
  unfold evaluation.choices.choose_unsettled
  obtain ⟨hb1, hb2, hb3⟩ := h.branches_lt
  have hlt := h.lt
  have hmem := List.getElem_mem h.lt
  have hfind := find_spec h.setting h.ok (h.bodies _ hmem).valid
  step with hfind as ⟨o, ho'⟩
  cases o with
  | none =>
    simp only [spec_ok]
    refine .inl ⟨_, rfl, rfl, ho', .inr ⟨_, hmem, .inr rfl⟩, h.choice.needs h.isOpen fun α hα => ?_⟩
    exact ⟨_, by
      rw [chooseReads_unsettled hlt (h.place ▸ hα e (List.mem_of_getElem? h.entry)) hs]
      exact List.mem_cons_of_mem _ List.mem_cons_self⟩
  | some v =>
    simp only
    obtain ⟨e', he', hp'⟩ := ho'
    have hix := index_entry h.entry
    step with hix as ⟨e1, he1⟩
    subst he1
    step as ⟨yes, hyes⟩
    step as ⟨no, hno⟩
    step as ⟨r1, hr1⟩
    step as ⟨i, hi⟩
    step as ⟨us, hus⟩
    have hy1 : (if c.demanded = true then ok yes else ok false) ⦃ b =>
        b = (c.demanded && yes) ⦄ := by
      cases c.demanded <;> simp
    step with hy1 as ⟨y1, hy1e⟩
    have : r1.length < Usize.max := by simp [hr1]; omega
    step as ⟨r2, hr2⟩
    have hn1 : (if c.demanded = true then ok no else ok false) ⦃ b =>
        b = (c.demanded && no) ⦄ := by
      cases c.demanded <;> simp
    step with hn1 as ⟨n1, hn1e⟩
    step as ⟨s, hs1, hs2⟩
    right
    refine ⟨hs2, ?_, by rw [hs1]; simp only; omega, fun _ => by rw [hs1]; exact hi⟩
    rw [hs1]
    have hc := h.choice
    have hα : ∀ α, Agree t.entries.val α → α (ps[c.branches.val]).1 = reading e1.analysis :=
      fun α hα => by rw [h.place]; exact hα e1 (List.mem_of_getElem? h.entry)
    have hα' : ∀ α, Agree t.entries.val α → α (ps[c.branches.val]).2 = reading e'.analysis :=
      fun α hα => by rw [← hp']; exact hα e' (List.mem_of_getElem? he')
    have hru : readingAt t.entries.val u.val = reading e1.analysis := by
      unfold readingAt; rw [h.entry]
    have hrv : readingAt t.entries.val v.val = reading e'.analysis := by
      unfold readingAt; rw [he']
    refine ⟨by simp only; have := h.lt; omega, ?_, ?_, ?_, by simp, by simp, ?_, ?_, ?_⟩
    · intro x hx
      simp only [hus, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hc.scope x hx
      · exact ⟨(entry_index h.entry).1, (entry_index he').1, by simpa only [hru] using hs⟩
    · simp only [hus, List.length_append, List.length_singleton]
      have := hc.count; omega
    · intro _
      simp only [hr2, hr1, List.length_append, List.length_singleton]
      have := hc.room h.isOpen; omega
    · intro x hx
      simp only [hus, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hc.bodies x hx
      · rw [analysisOf_eq he']
        exact (h.bodies _ hmem).outcome h.ok (List.mem_of_getElem? he') hp'
    · intro α hag
      rw [hc.value α hag, h.isOpen]
      simp only [choose_drop h.lt, hα α hag, hα' α hag, hus, foldUnsettled_append, hru, hrv, hi]
    · obtain ⟨places, hrd, hp⟩ := hc.reads
      refine ⟨places ++ [(e1.place, c.demanded)] ++ [(e'.place, y1)], ?_, fun α hag => ?_⟩
      · simp only [hr2, hr1]
        exact (hrd.push h.entry _).push he' _
      · rw [hp α hag, h.isOpen]
        have hy : yes = decide ((reading e1.analysis).outcome = .value (.boolean true)) := by
          rw [Bool.eq_iff_iff, decide_eq_true_eq, hyes]; rfl
        have hn : no = decide
            (∃ v, (reading e1.analysis).outcome = .value v ∧ v ≠ .boolean true) := by
          rw [Bool.eq_iff_iff, decide_eq_true_eq, hno]; rfl
        simp only [chooseReads_unsettled hlt (hα α hag) hs, h.place, hp', hy1e, hn1e, hi, hy, hn]
        simp

theorem choose_settled_spec (h : AtCondition plan request owners pending key T t ps d c u e)
    (hs : (reading e.analysis).Settled) :
    evaluation.choices.choose_settled plan.layout t u (ps[c.branches.val]'h.lt).2 c
      ⦃ s => ScanOk plan key T t ps d c s ⦄ := by
  unfold evaluation.choices.choose_settled
  have hix := index_entry h.entry
  step with hix as ⟨e1, he1⟩
  subst he1
  have hwf := h.ok.wf e1 (List.mem_of_getElem? h.entry)
  cases ho : e1.analysis.outcome with
  | Value v =>
    cases v with
    | Item v =>
      cases v with
      | Boolean b =>
        simp only
        split_ifs with hb
        · apply choose_body_spec h hs
          simp [reading, out, ho, hb, val, item]
        · apply choose_past_spec h hs
          left
          simp [reading, out, ho, hb, val, item]
      | Number r =>
        apply choose_past_spec h hs
        left
        simp [reading, out, ho, val, item]
      | Instance i =>
        apply choose_past_spec h hs
        left
        simp [reading, out, ho, val, item]
      | Measure m =>
        apply choose_past_spec h hs
        left
        simp [reading, out, ho, val, item, measureVal]
      | Text t =>
        apply choose_past_spec h hs
        left
        simp [reading, out, ho, val, item]
      | Date d =>
        apply choose_past_spec h hs
        left
        simp [reading, out, ho, val, item]
      | Time t =>
        apply choose_past_spec h hs
        left
        simp [reading, out, ho, val, item]
      | Range x =>
        apply choose_past_spec h hs
        left
        simp [reading, out, ho, val, item]
      | Index x =>
        apply choose_past_spec h hs
        left
        simp [reading, out, ho, val, item]
      | Ratio r =>
        apply choose_past_spec h hs
        left
        simp [reading, out, ho, val, item]
    | List es =>
      apply choose_past_spec h hs
      left
      simp [reading, out, ho, val]
  | Veto r =>
    simp only
    step as ⟨r', hr'⟩
    subst hr'
    have hfx := fixed_spec (placesOf plan.program t.frames.val) r' (ho ▸ hwf.outcome)
    step with hfx as ⟨a, ha, haw⟩
    apply choose_past_spec h hs
    right
    exact ⟨a, why r', rfl, by simp [reading, out, ho], ha, haw⟩

end

/-- What is needed of the table and the choice to go on with it. -/
structure AtBranches (plan : Plan) (request : Request) (owners : List evaluation.intake.Owner)
    (pending : List Place) (key : Key) (T : Ty) (t : evaluation.table.Table) (ps : List (Place × Place)) (d : Option Place)
    (c : Choosing) : Prop where
  setting : Setting plan request owners
  ok : TableIs plan request pending t
  choice : ChoiceAt plan.program t.frames.val key T t.entries.val ps d c
  isOpen : c.«end» = none
  size : ps.length ≤ 1073741823
  conditions : ∀ b ∈ ps, Valid plan.program t.frames.val b.1
  bodies : ∀ b ∈ ps, BodyIs plan.program t.frames.val key T b.2
  default : ∀ pl, d = some pl → BodyIs plan.program t.frames.val key T pl

section

variable {ps : List (Place × Place)} {d : Option Place} {c : Choosing}

theorem choose_branch_spec (h : AtBranches plan request owners pending key T t ps d c) (hlt : c.branches.val < ps.length) :
    evaluation.choices.choose_branch plan.layout t (ps[c.branches.val]).1 (ps[c.branches.val]).2 c
      ⦃ s => ScanOk plan key T t ps d c s ⦄ := by
  unfold evaluation.choices.choose_branch
  have hmem := List.getElem_mem hlt
  have hfind := find_spec h.setting h.ok (h.conditions _ hmem)
  step with hfind as ⟨o, ho'⟩
  cases o with
  | none =>
    simp only [spec_ok]
    refine .inl ⟨_, rfl, rfl, ho', .inr ⟨_, hmem, .inl rfl⟩, h.choice.needs h.isOpen fun α _ => ?_⟩
    exact ⟨c.demanded, by
      rw [List.drop_eq_getElem_cons hlt, chooseReads]; exact List.mem_cons_self⟩
  | some u =>
    simp only
    obtain ⟨e, he, hp⟩ := ho'
    have hat : AtCondition plan request owners pending key T t ps d c u e :=
      ⟨h.setting, h.ok, h.choice, h.isOpen, hlt, h.size, he, hp.symm,
        h.bodies⟩
    have hix := index_entry he
    step with hix as ⟨e1, he1⟩
    subst he1
    step as ⟨b, hb⟩
    split_ifs with hs
    · exact choose_settled_spec hat (hb.mp hs)
    · exact choose_unsettled_spec hat (fun hx => hs (hb.mpr hx))

theorem choose_default_spec {pl : Place}
    (h : AtBranches plan request owners pending key T t ps (some pl) c) (hlt : c.branches.val = ps.length) :
    evaluation.choices.choose_default plan.layout t pl c ⦃ s => ScanOk plan key T t ps (some pl) c s ⦄ := by
  unfold evaluation.choices.choose_default
  have hsz := h.size
  have hroom := h.choice.room h.isOpen
  have hfind := find_spec h.setting h.ok (h.default _ rfl).valid
  step with hfind as ⟨o, ho'⟩
  cases o with
  | none =>
    simp only [spec_ok]
    refine .inl ⟨_, rfl, rfl, ho', .inl rfl, h.choice.needs h.isOpen fun α _ => ?_⟩
    exact ⟨c.demanded, by
      rw [hlt, List.drop_length, chooseReads, endingReads]; exact List.mem_cons_self⟩
  | some u =>
    simp only
    obtain ⟨e, he, hp⟩ := ho'
    have : c.reads.length < Usize.max := by scalar_tac
    step as ⟨v, hv⟩
    have hix := index_entry he
    step with hix as ⟨e1, he1⟩
    subst he1
    step as ⟨a, ha⟩
    step as ⟨s, hs1, hs2⟩
    right
    refine ⟨hs2, ?_, by rw [hs1], fun hn => by rw [hs1] at hn; simp at hn⟩
    rw [hs1]
    have hc := h.choice
    have hα : ∀ α, Agree t.entries.val α → α pl = reading e1.analysis :=
      fun α hα => by rw [← hp]; exact hα e1 (List.mem_of_getElem? he)
    have hdrop : ps.drop c.branches.val = [] := by rw [hlt, List.drop_length]
    refine ⟨hc.le, hc.scope, hc.count, by simp, ?_, ?_, hc.bodies, ?_, ?_⟩
    · intro a' ha'
      injection ha' with ha'
      rw [← ha', ha]
      exact h.ok.wf e1 (List.mem_of_getElem? he)
    · intro a' ha'
      injection ha' with ha'
      rw [← ha', ha]
      exact (h.default _ rfl).outcome h.ok (List.mem_of_getElem? he) hp
    · intro α hag
      rw [hc.value α hag, h.isOpen]
      simp only [hdrop, Specification.choose, ending, hα α hag, ha]
    · obtain ⟨places, hrd, hpl⟩ := hc.reads
      refine ⟨places ++ [(e1.place, c.demanded)], ?_, fun α hag => ?_⟩
      · simp only [hv]
        exact hrd.push he _
      · rw [hpl α hag, h.isOpen]
        simp only [hdrop, chooseReads, endingReads, hp, List.append_nil]

theorem choose_none_spec (h : AtBranches plan request owners pending key T t ps none c)
    (hlt : c.branches.val = ps.length) :
    evaluation.choices.choose_none c ⦃ s => ScanOk plan key T t ps none c s ⦄ := by
  unfold evaluation.choices.choose_none
  have hfx := fixed_spec (placesOf plan.program t.frames.val) (.Computation .NoMatch)
    (by intro ks hk; simp at hk)
  step with hfx as ⟨a, ha, haw, hao⟩
  step as ⟨s, hs1, hs2⟩
  right
  refine ⟨hs2, ?_, by rw [hs1], fun hn => by rw [hs1] at hn; simp at hn⟩
  rw [hs1]
  have hc := h.choice
  have hdrop : ps.drop c.branches.val = [] := by rw [hlt, List.drop_length]
  refine ⟨hc.le, hc.scope, hc.count, by simp, ?_, ?_, hc.bodies, ?_, ?_⟩
  · intro a' ha'
    injection ha' with ha'
    exact ha' ▸ haw
  · intro a' ha'
    injection ha' with ha'
    rw [← ha', hao]
    exact OutcomeIs.veto
  · intro α hag
    rw [hc.value α hag, h.isOpen]
    simp only [hdrop, Specification.choose, ending, ha, why]
  · obtain ⟨places, hrd, hpl⟩ := hc.reads
    refine ⟨places, hrd, fun α hag => ?_⟩
    rw [hpl α hag, h.isOpen]
    simp only [hdrop, chooseReads, endingReads]

/-- The branches are at these places, in the order they are read, with this default. -/
structure AreBranches (branches : Branches) (ps : List (Place × Place)) (d : Option Place) :
    Prop where
  count : evaluation.choices.branch_count branches ⦃ n => n.val = ps.length ⦄
  arm : ∀ (j : Usize) (h : j.val < ps.length),
    evaluation.choices.branch_at branches j ⦃ b => (b.condition, b.body) = ps[j.val] ⦄
  last : ∀ layout t c, evaluation.choices.choose_last layout t branches c =
    match d with
    | some pl => evaluation.choices.choose_default layout t pl c
    | none => evaluation.choices.choose_none c

/-- The places of the branches of a choice, from the last. -/
def branchPlaces (φ : Usize) (bs : List Branch) : List (Place × Place) :=
  (bs.map fun b => ((⟨φ, b.condition⟩ : Place), (⟨φ, b.body⟩ : Place))).reverse

theorem branchPlaces_length (φ : Usize) (bs : List Branch) : (branchPlaces φ bs).length = bs.length := by
  simp [branchPlaces]

theorem AreBranches.terms (φ dt : Usize) (bs : Slice Branch) :
    AreBranches (.Terms φ dt bs) (branchPlaces φ bs.val) (some ⟨φ, dt⟩) where
  count := by
    unfold evaluation.choices.branch_count
    simp [branchPlaces_length]
  arm j hj := by
    have hl := branchPlaces_length φ bs.val
    unfold evaluation.choices.branch_at
    simp only
    step as ⟨i, hi⟩
    step as ⟨i2, hi2⟩
    step as ⟨b, hb⟩
    unfold evaluation.choices.branch_arm evaluation.choices.arm
    have hk : bs.val.length - 1 - j.val = i2.val := by scalar_tac
    simp only [spec_ok, branchPlaces, List.getElem_reverse, List.getElem_map, List.length_map, hk,
      hb]
  last _ _ _ := rfl

theorem AreBranches.frames {first count : Usize} (condition body : Usize) {ks : List Usize}
    (h : AreFrames first count ks) :
    AreBranches (.Frames first count condition body)
      (ks.map fun k => (⟨k, condition⟩, ⟨k, body⟩)) none where
  count := by
    unfold evaluation.choices.branch_count
    simp [h.length]
  arm j hj := by
    rw [List.length_map] at hj
    unfold evaluation.choices.branch_at
    simp only
    have hk := h.add j hj
    step with hk as ⟨k, hke⟩
    unfold evaluation.choices.arm
    simp [hke]
  last _ _ _ := rfl

theorem choose_next_spec {branches : Branches} (hb : AreBranches branches ps d)
    (h : AtBranches plan request owners pending key T t ps d c) :
    evaluation.choices.choose_next plan.layout t branches c ⦃ s => ScanOk plan key T t ps d c s ⦄ := by
  unfold evaluation.choices.choose_next
  have hle := h.choice.le
  have hcount := hb.count
  step with hcount as ⟨n, hn⟩
  split_ifs with hlt
  · have hlp : c.branches.val < ps.length := by scalar_tac
    have harm := hb.arm c.branches hlp
    step with harm as ⟨b, hbe⟩
    have := choose_branch_spec h hlp
    rw [← hbe] at this
    exact this
  · have hlp : c.branches.val = ps.length := by scalar_tac
    rw [hb.last]
    cases d with
    | some pl => exact choose_default_spec h hlp
    | none => exact choose_none_spec h hlp

/-- What the scan of a choice ends in. -/
def BranchesOk (plan : Plan) (key : Key) (T : Ty) (t : evaluation.table.Table) (ps : List (Place × Place)) (d : Option Place)
    (s : Scanning) : Prop :=
  ChoiceAt plan.program t.frames.val key T t.entries.val ps d s.choosing ∧
    match s.need with
    | some pl => s.choosing.«end» = none ∧ Absent plan t pl ∧
        (d = some pl ∨ ∃ b ∈ ps, pl = b.1 ∨ pl = b.2) ∧ ChoiceNeeds t.entries.val ps d pl
    | none => s.choosing.«end» ≠ none

theorem read_branches_spec {branches : Branches} (hbr : AreBranches branches ps d)
    (h : AtBranches plan request owners pending key T t ps d c) :
    evaluation.choices.read_branches plan.layout t branches c ⦃ s =>
      BranchesOk plan key T t ps d s ⦄ := by
  unfold evaluation.choices.read_branches
  step as ⟨s0, hs1, hs2⟩
  have hloop : evaluation.choices.read_branches_loop plan.layout t branches s0 ⦃ r =>
      BranchesOk plan key T t ps d ⟨r.1, r.2⟩ ⦄ := by
    unfold evaluation.choices.read_branches_loop
    apply loop.spec_decr_nat
      (measure := fun (s : Scanning) => (ps.length - s.choosing.branches.val) * 4 +
        (if s.need = none then 2 else 0) + (if s.choosing.«end» = none then 1 else 0))
      (inv := fun s => ChoiceAt plan.program t.frames.val key T t.entries.val ps d s.choosing ∧
        ∀ pl, s.need = some pl → s.choosing.«end» = none ∧
          Absent plan t pl ∧
          (d = some pl ∨ ∃ b ∈ ps, pl = b.1 ∨ pl = b.2) ∧ ChoiceNeeds t.entries.val ps d pl)
    · rintro ⟨c, need⟩ ⟨hc, hneed⟩
      unfold evaluation.choices.read_branches_loop.body
      simp only at hc hneed ⊢
      cases need with
      | some pl =>
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
          ite_false, spec_ok]
        exact ⟨hc, hneed pl rfl⟩
      | none =>
        simp only [core.option.Option.is_none, Option.isNone_none, ite_true]
        cases hend : c.«end» with
        | some a =>
          simp only [Option.isNone_some, Bool.false_eq_true, ite_false, spec_ok]
          exact ⟨hc, by simp [hend]⟩
        | none =>
          simp only [Option.isNone_none, ite_true]
          have hat : AtBranches plan request owners pending key T t ps d c :=
            ⟨h.setting, h.ok, hc, hend, h.size, h.conditions, h.bodies, h.default⟩
          have hn := choose_next_spec hbr hat
          step with hn as ⟨s, hs⟩
          rcases hs with ⟨pl, h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
          · refine ⟨h2.symm ▸ hc, ?_, ?_⟩
            · intro pl' hpl'
              rw [h1] at hpl'
              injection hpl' with hpl'
              subst hpl'
              exact ⟨h2.symm ▸ hend, h3⟩
            · simp [h1, h2, hend]
          · refine ⟨h2, ?_, ?_⟩
            · simp [h1]
            · have hle := h2.le
              cases hse : s.choosing.«end» with
              | none =>
                have hb := h4 hse
                simp only [h1, ite_true]
                omega
              | some a =>
                simp [h1]
                omega
    · rw [hs1, hs2]
      exact ⟨h.choice, by simp⟩
  step with hloop as ⟨c', n', hw⟩
  exact hw

end

/-- 10.2: the branches that are not settled, folded from the innermost out. -/
theorem fold_branches_spec (hok : TableIs plan request pending t)
    (us : Slice Unsettled) (a : Analysis) (ha : Wf (placesOf plan.program t.frames.val) a)
    (haT : OutcomeIs plan.program t.frames.val key a.outcome T)
    (hus : ∀ u ∈ us.val, u.condition.val < t.entries.val.length ∧
      u.body.val < t.entries.val.length ∧
      ¬ (readingAt t.entries.val u.condition.val).Settled)
    (husT : ∀ u ∈ us.val, OutcomeIs plan.program t.frames.val key (analysisOf t.entries.val u.body.val).outcome T) :
    evaluation.choices.fold_branches t us a ⦃ r => Wf (placesOf plan.program t.frames.val) r ∧ OutcomeIs plan.program t.frames.val key r.outcome T ∧
      reading r = foldUnsettled t.entries.val us.val (reading a) ⦄ := by
  unfold evaluation.choices.fold_branches evaluation.choices.fold_branches_loop
  apply loop.spec_decr_nat (measure := fun (q : Analysis × Usize) => q.2.val)
    (inv := fun q => q.2.val ≤ us.val.length ∧ Wf (placesOf plan.program t.frames.val) q.1 ∧ OutcomeIs plan.program t.frames.val key q.1.outcome T ∧
      foldUnsettled t.entries.val (us.val.take q.2.val) (reading q.1) =
        foldUnsettled t.entries.val us.val (reading a))
  · rintro ⟨r, j⟩ ⟨hj, hr, hrT, hf⟩
    unfold evaluation.choices.fold_branches_loop.body
    simp only at hj hr hrT hf ⊢
    split_ifs with hc
    · step as ⟨j1, hj1⟩
      step as ⟨u, hu⟩
      have hj1' : j1.val < us.val.length := by scalar_tac
      have hmem : u ∈ us.val := hu ▸ List.getElem_mem hj1'
      obtain ⟨h1, h2, h3⟩ := hus u hmem
      step as ⟨e, he⟩
      step as ⟨e1, he1⟩
      have hre : readingAt t.entries.val u.condition.val = reading e.analysis :=
        readingAt_eq (by rw [List.getElem?_eq_getElem h1, he])
      have hre1 : readingAt t.entries.val u.body.val = reading e1.analysis :=
        readingAt_eq (by rw [List.getElem?_eq_getElem h2, he1])
      have hbT : OutcomeIs plan.program t.frames.val key e1.analysis.outcome T := by
        have := husT u hmem
        rwa [analysisOf_eq (e := e1) (by rw [List.getElem?_eq_getElem h2, he1])] at this
      have hw : Wf (placesOf plan.program t.frames.val) e.analysis := he ▸ hok.wf _ (List.getElem_mem h1)
      have hw1 : Wf (placesOf plan.program t.frames.val) e1.analysis := he1 ▸ hok.wf _ (List.getElem_mem h2)
      have hb := branch_spec _ hok.card e.analysis e1.analysis r hw hw1 hr (hre ▸ h3)
      step with hb as ⟨r', hr', hrw, hro⟩
      refine ⟨by scalar_tac, hrw, ?_, ?_, by scalar_tac⟩
      · rcases hro with ⟨w, hro⟩ | hro | hro
        · intro v hv; rw [hro] at hv; simp at hv
        · rw [hro]; exact hbT
        · rw [hro]; exact hrT
      · rw [← hf, show j.val = j1.val + 1 by scalar_tac, List.take_succ_eq_append_getElem hj1',
          foldUnsettled_append, ← hu, hre, hre1, hr']
    · have : j.val = 0 := by scalar_tac
      simp only [spec_ok]
      rw [this] at hf
      exact ⟨hr, hrT, by simpa [foldUnsettled] using hf⟩
  · exact ⟨by simp, ha, haT, by simp⟩

end Lemma.Proofs
