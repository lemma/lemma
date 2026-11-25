import Proofs.Frames
import Proofs.Walks

/-! Choices (`CORE.md` 7.6). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout evaluation.table evaluation.choices Specification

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
    OutcomeIs plan.program t.frames.val key e.outcome T := by
  subst hp
  obtain ⟨node, hn, hs⟩ := h.typed
  exact (hok.typed e he node hn).lift (fun _ hx => hx.trans h.below) hs (.inr h.inst)

/-- A choice after the branches it has read. -/
structure ChoiceAt (p : Program) (frames : List Frame) (key : Key) (T : Ty) (es : List Entry)
    (ps : List (Place × Place)) (d : Option Place) (c : Choosing) : Prop where
  le : c.branches.val ≤ ps.length
  room : c.«end» = none → c.reads.val.length ≤ 2 * c.branches.val
  wf : ∀ a, c.«end» = some a → Wf (needsOf p frames) a
  typed : ∀ a, c.«end» = some a → OutcomeIs p frames key a T
  value : ∀ α, Agree es α → choose α ps d =
    match c.«end» with
      | none => choose α (ps.drop c.branches.val) d
      | some a => out a
  reads : ∃ places, Reads es c.reads.val places ∧ ∀ α, Agree es α →
    chooseReads α ps d = places ++
      (match c.«end» with
        | none => chooseReads α (ps.drop c.branches.val) d
        | some _ => [])

theorem ChoiceAt.frames {p : Program} {frames : List Frame} {key : Key} {T : Ty} {es : List Entry}
    {ps : List (Place × Place)} {d : Option Place} {c : Choosing} (more : List Frame)
    (h : ChoiceAt p frames key T es ps d c) : ChoiceAt p (frames ++ more) key T es ps d c :=
  { h with
    wf := fun a ha => (h.wf a ha).mono (needsOf_mono p frames more)
    typed := fun a ha => (h.typed a ha).extend more }

theorem ChoiceAt.extend {p : Program} {frames : List Frame} {key : Key} {T : Ty} {es : List Entry} {ps : List (Place × Place)} {d : Option Place}
    {c : Choosing} (e : Entry) (h : ChoiceAt p frames key T es ps d c) : ChoiceAt p frames key T (es ++ [e]) ps d c where
  le := h.le
  room := h.room
  wf := h.wf
  typed := h.typed
  value α hα := h.value α hα.extend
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
  exact ⟨⟨by simp, by simp, by simp, by simp, by simp, ⟨[], by simpa using Reads.nil es, by simp⟩⟩,
    trivial⟩

/-- A choice reads the place, whatever is known of those without an entry. -/
def ChoiceNeeds (es : List Entry) (ps : List (Place × Place)) (d : Option Place) (pl : Place) :
    Prop :=
  ∀ α, Agree es α → pl ∈ chooseReads α ps d

/-- What one more branch, or the default, makes of a choice. -/
def ScanOk (plan : Plan) (key : Key) (T : Ty) (t : evaluation.table.Table) (ps : List (Place × Place))
    (d : Option Place) (c : Choosing) (s : Scanning) : Prop :=
  (∃ pl, s.need = some pl ∧ s.choosing = c ∧ Absent plan t pl ∧
    (d = some pl ∨ ∃ b ∈ ps, pl = b.1 ∨ pl = b.2) ∧ ChoiceNeeds t.entries.val ps d pl) ∨
  (s.need = none ∧ ChoiceAt plan.program t.frames.val key T t.entries.val ps d s.choosing ∧
    c.branches.val ≤ s.choosing.branches.val ∧
    (s.choosing.«end» = none → s.choosing.branches.val = c.branches.val + 1))

@[step]
theorem scanned_spec (c : Choosing) :
    evaluation.choices.scanned c ⦃ s => s.choosing = c ∧ s.need = none ⦄ := by
  unfold evaluation.choices.scanned
  simp

/-- A choice that has read its condition at a position: what it is and what it reads next. -/
theorem choose_drop {α : Analyses} {ps : List (Place × Place)} {n : Nat} {d : Option Place}
    (h : n < ps.length) : choose α (ps.drop n) d =
      Specification.branch (α (ps[n]).1) (α (ps[n]).2) (choose α (ps.drop (n + 1)) d) := by
  rw [List.drop_eq_getElem_cons h, Specification.choose]

section

variable {α : Analyses} {ps : List (Place × Place)} {n : Nat} {d : Option Place}

theorem chooseReads_true (h : n < ps.length) (ha : α (ps[n]).1 = .value (.boolean true)) :
    chooseReads α (ps.drop n) d = [(ps[n]).1, (ps[n]).2] := by
  rw [List.drop_eq_getElem_cons h]
  unfold chooseReads
  simp [ha]

theorem chooseReads_false (h : n < ps.length) {v : Val} (ha : α (ps[n]).1 = .value v)
    (hv : v ≠ .boolean true) :
    chooseReads α (ps.drop n) d = (ps[n]).1 :: chooseReads α (ps.drop (n + 1)) d := by
  rw [List.drop_eq_getElem_cons h]
  conv_lhs => unfold chooseReads
  simp only [ha]

theorem chooseReads_stop (h : n < ps.length) (ha : (α (ps[n]).1).NoValue) :
    chooseReads α (ps.drop n) d = [(ps[n]).1] := by
  rw [List.drop_eq_getElem_cons h]
  unfold chooseReads
  split
  · rename_i he
    exact absurd he (ha _)
  · rename_i v _ he
    exact absurd he (ha _)
  · rfl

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
    c.branches.val + 1 < Usize.max ∧ c.reads.val.length + 2 < Usize.max := by
  have h1 := h.lt
  have h2 := h.size
  have h3 := h.choice.room h.isOpen
  refine ⟨by scalar_tac, by scalar_tac⟩

/-- What an open choice reads next. -/
theorem ChoiceAt.needs {p : Program} {frames : List Frame} {key : Key} {T : Ty} {es : List Entry}
    {c : Choosing} (h : ChoiceAt p frames key T es ps d c) (hopen : c.«end» = none) {pl : Place}
    (hr : ∀ α, Agree es α → pl ∈ chooseReads α (ps.drop c.branches.val) d) :
    ChoiceNeeds es ps d pl := by
  intro α hα
  obtain ⟨places, -, hp⟩ := h.reads
  rw [hp α hα, hopen]
  exact List.mem_append_right _ (hr α hα)

/-- A condition that is false, or has no value. -/
theorem choose_past_spec (h : AtCondition plan request owners pending key T t ps d c u e)
    (r : Option Outcome)
    (hr : (r = none ∧ ∃ v, out e.outcome = .value v ∧ v ≠ .boolean true) ∨
      ∃ a, r = some a ∧ (out e.outcome).NoValue ∧ out a = out e.outcome ∧ (∀ v, a ≠ .Value v) ∧
        Wf (needsOf plan.program t.frames.val) a) :
    evaluation.choices.choose_past u r c ⦃ s => ScanOk plan key T t ps d c s ⦄ := by
  unfold evaluation.choices.choose_past math.vectors.pushed
  obtain ⟨hb1, hb2⟩ := h.branches_lt
  have hlt := h.lt
  step as ⟨i, hi⟩
  step as ⟨v, hv⟩
  step as ⟨s, hs1, hs2⟩
  right
  refine ⟨hs2, ?_, by rw [hs1]; simp only; omega, fun _ => by rw [hs1]; exact hi⟩
  rw [hs1]
  have hc := h.choice
  have hα : ∀ α, Agree t.entries.val α → α (ps[c.branches.val]).1 = out e.outcome :=
    fun α hα => by rw [h.place]; exact hα e (List.mem_of_getElem? h.entry)
  refine ⟨by simp only; have := h.lt; omega,
    by intro _; simp only [hv, List.length_append, List.length_singleton]; have := hc.room h.isOpen; omega,
    ?_, ?_, ?_, ?_⟩
  · rcases hr with ⟨rfl, -⟩ | ⟨a, rfl, -, -, -, hw⟩
    · simp
    · intro a' ha'; injection ha' with ha'; exact ha' ▸ hw
  · rcases hr with ⟨rfl, -⟩ | ⟨a, rfl, -, -, ha, -⟩
    · simp
    · intro a' ha' v hav
      injection ha' with ha'
      subst ha'
      exact absurd hav (ha v)
  · intro α hag
    rw [hc.value α hag, h.isOpen]
    simp only [choose_drop h.lt, hα α hag]
    rcases hr with ⟨rfl, v', ho, hv'⟩ | ⟨a, rfl, ho, ha, -, -⟩
    · rw [ho, branch_false hv']
      simp only [hi]
    · rw [branch_stop ho]
      exact ha.symm
  · obtain ⟨places, hrd, hp⟩ := hc.reads
    refine ⟨places ++ [e.place], ?_, fun α hag => ?_⟩
    · simp only [hv]
      exact hrd.push h.entry
    · rw [hp α hag, h.isOpen]
      rcases hr with ⟨rfl, v', ho, hv'⟩ | ⟨a, rfl, ho, ha, -, -⟩
      · simp only [chooseReads_false hlt ((hα α hag).trans ho) hv', h.place, hi]
        simp
      · have := chooseReads_stop (d := d) hlt (hα α hag ▸ ho)
        simp only [this, h.place]
        simp

/-- A condition that is true. -/
theorem choose_body_spec (h : AtCondition plan request owners pending key T t ps d c u e)
    (ho : out e.outcome = .value (.boolean true)) :
    evaluation.choices.choose_body plan.layout t u (ps[c.branches.val]'h.lt).2 c
      ⦃ s => ScanOk plan key T t ps d c s ⦄ := by
  unfold evaluation.choices.choose_body math.vectors.pushed
  obtain ⟨hb1, hb2⟩ := h.branches_lt
  have hlt := h.lt
  have hmem := List.getElem_mem h.lt
  have hfind := find_spec h.setting h.ok (h.bodies _ hmem).valid
  step with hfind as ⟨o, ho'⟩
  cases o with
  | none =>
    simp only [spec_ok]
    refine .inl ⟨_, rfl, rfl, ho', .inr ⟨_, hmem, .inr rfl⟩, h.choice.needs h.isOpen fun α hα => ?_⟩
    rw [chooseReads_true hlt ((h.place ▸ hα e (List.mem_of_getElem? h.entry)).trans ho)]
    simp
  | some v =>
    simp only
    obtain ⟨e', he', hp'⟩ := ho'
    step as ⟨i, hi⟩
    step as ⟨r1, hr1⟩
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
    have hα : ∀ α, Agree t.entries.val α → α (ps[c.branches.val]).1 = .value (.boolean true) :=
      fun α hα => by rw [h.place, ← ho]; exact hα e (List.mem_of_getElem? h.entry)
    have hα' : ∀ α, Agree t.entries.val α → α (ps[c.branches.val]).2 = out e2.outcome :=
      fun α hα => by rw [← hp']; exact hα e2 (List.mem_of_getElem? he')
    refine ⟨by simp only; have := h.lt; omega, by simp, ?_, ?_, ?_, ?_⟩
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
      simp only [choose_drop h.lt, hα α hag, hα' α hag, Specification.branch, ha]
    · obtain ⟨places, hrd, hp⟩ := hc.reads
      refine ⟨places ++ [e.place] ++ [e2.place], ?_, fun α hag => ?_⟩
      · simp only [hr2, hr1]
        exact (hrd.push h.entry).push he'
      · rw [hp α hag, h.isOpen]
        simp only [chooseReads_true hlt (hα α hag), h.place, hp']
        simp

theorem choose_by_spec (h : AtCondition plan request owners pending key T t ps d c u e) :
    evaluation.choices.choose_by plan.layout t u (ps[c.branches.val]'h.lt).2 c
      ⦃ s => ScanOk plan key T t ps d c s ⦄ := by
  unfold evaluation.choices.choose_by
  have hix := index_entry h.entry
  step with hix as ⟨e1, he1⟩
  subst he1
  have hwf := h.ok.wf e1 (List.mem_of_getElem? h.entry)
  have hpast : (∃ v, out e1.outcome = .value v ∧ v ≠ .boolean true) →
      evaluation.choices.choose_past u none c ⦃ s => ScanOk plan key T t ps d c s ⦄ :=
    fun hv => choose_past_spec h none (.inl ⟨rfl, hv⟩)
  cases ho : e1.outcome with
  | Value v =>
    cases v with
    | Item v =>
      cases v with
      | Boolean b =>
        simp only
        split_ifs with hb
        · exact choose_body_spec h (by simp [out, ho, hb, val, item])
        · exact hpast (by simp [out, ho, hb, val, item])
      | Number r => exact hpast (by simp [out, ho, val, item])
      | Instance i => exact hpast (by simp [out, ho, val, item])
      | Measure m => exact hpast (by simp [out, ho, val, item, measureVal])
      | Text t => exact hpast (by simp [out, ho, val, item])
      | Date d => exact hpast (by simp [out, ho, val, item])
      | Time t => exact hpast (by simp [out, ho, val, item])
      | Range x => exact hpast (by simp [out, ho, val, item])
      | Index x => exact hpast (by simp [out, ho, val, item])
      | Ratio r => exact hpast (by simp [out, ho, val, item])
    | List es => exact hpast (by simp [out, ho, val])
  | Veto m =>
    simp only
    have hv : evaluation.outcomes.veto m ⦃ o => o = .Veto m ⦄ := by simp [evaluation.outcomes.veto]
    step with hv as ⟨o, hoe⟩
    subst hoe
    exact choose_past_spec h _ (.inr ⟨_, rfl, by simp [out, ho, Out.NoValue], by rw [ho], by simp,
      wf_veto _ _⟩)
  | Waits ns =>
    simp only
    step as ⟨ns', hns⟩
    subst hns
    exact choose_past_spec h _ (.inr ⟨_, rfl, by simp [out, ho, Out.NoValue], by rw [ho], by simp,
      ho ▸ hwf⟩)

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
    rw [List.drop_eq_getElem_cons hlt, chooseReads]
    exact List.mem_cons_self
  | some u =>
    simp only
    obtain ⟨e, he, hp⟩ := ho'
    have hat : AtCondition plan request owners pending key T t ps d c u e :=
      ⟨h.setting, h.ok, h.choice, h.isOpen, hlt, h.size, he, hp.symm,
        h.bodies⟩
    exact choose_by_spec hat

theorem choose_default_spec {pl : Place}
    (h : AtBranches plan request owners pending key T t ps (some pl) c) (hlt : c.branches.val = ps.length) :
    evaluation.choices.choose_default plan.layout t pl c ⦃ s => ScanOk plan key T t ps (some pl) c s ⦄ := by
  unfold evaluation.choices.choose_default math.vectors.pushed
  have hsz := h.size
  have hroom := h.choice.room h.isOpen
  have hfind := find_spec h.setting h.ok (h.default _ rfl).valid
  step with hfind as ⟨o, ho'⟩
  cases o with
  | none =>
    simp only [spec_ok]
    refine .inl ⟨_, rfl, rfl, ho', .inl rfl, h.choice.needs h.isOpen fun α _ => ?_⟩
    rw [hlt, List.drop_length, chooseReads]
    simp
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
    have hα : ∀ α, Agree t.entries.val α → α pl = out e1.outcome :=
      fun α hα => by rw [← hp]; exact hα e1 (List.mem_of_getElem? he)
    have hdrop : ps.drop c.branches.val = [] := by rw [hlt, List.drop_length]
    refine ⟨hc.le, by simp, ?_, ?_, ?_, ?_⟩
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
      refine ⟨places ++ [e1.place], ?_, fun α hag => ?_⟩
      · simp only [hv]
        exact hrd.push he
      · rw [hpl α hag, h.isOpen]
        simp only [hdrop, chooseReads, hp, List.append_nil, Option.toList_some]

theorem choose_none_spec (h : AtBranches plan request owners pending key T t ps none c)
    (hlt : c.branches.val = ps.length) :
    evaluation.choices.choose_none c ⦃ s => ScanOk plan key T t ps none c s ⦄ := by
  unfold evaluation.choices.choose_none
  unfold evaluation.outcomes.veto
  step as ⟨s, hs1, hs2⟩
  right
  refine ⟨hs2, ?_, by rw [hs1], fun hn => by rw [hs1] at hn; simp at hn⟩
  rw [hs1]
  have hc := h.choice
  have hdrop : ps.drop c.branches.val = [] := by rw [hlt, List.drop_length]
  refine ⟨hc.le, by simp, ?_, ?_, ?_, ?_⟩
  · intro a' ha'
    injection ha' with ha'
    exact ha' ▸ wf_veto _ _
  · intro a' ha'
    injection ha' with ha'
    rw [← ha']
    exact OutcomeIs.veto
  · intro α hag
    rw [hc.value α hag, h.isOpen]
    simp only [hdrop, Specification.choose, ending, out]
  · obtain ⟨places, hrd, hpl⟩ := hc.reads
    refine ⟨places, hrd, fun α hag => ?_⟩
    rw [hpl α hag, h.isOpen]
    simp only [hdrop, chooseReads, Option.toList_none]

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

end Lemma.Proofs
