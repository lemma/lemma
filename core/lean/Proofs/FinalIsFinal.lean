module
public import Proofs.Determinism

/-! Theorem 10, a final source is final: if the rule of a place reads a violation with
a final source, the place is a violation that holds that source, but for `and`, `or`, `any` and
`all`, which another operand may decide (a boolean) or leave to a `present` source. -/

@[expose] public section

namespace Lemma.Ir

/-- Some place in the list has an outcome with the source in the memo. -/
def Memo.Reads (M : Memo) (rs : List Place) (s : Source) : Prop :=
  ∃ r ∈ rs, ∃ o, M r = some o ∧ s ∈ o.sources

/-- Some outcome in the list has the source. -/
def OutcomesHave (os : List Outcome) (s : Source) : Prop :=
  ∃ x ∈ os, s ∈ x.sources

theorem Memo.Reads.nil {M : Memo} {s : Source} : ¬ M.Reads [] s := by
  rintro ⟨r, hr, _⟩
  simp at hr

theorem Memo.Reads.append {M : Memo} {a b : List Place} {s : Source} :
    M.Reads (a ++ b) s ↔ M.Reads a s ∨ M.Reads b s := by
  constructor
  · rintro ⟨r, hr, o, ho, hs⟩
    rcases List.mem_append.mp hr with h | h
    · exact Or.inl ⟨r, h, o, ho, hs⟩
    · exact Or.inr ⟨r, h, o, ho, hs⟩
  · rintro (⟨r, hr, o, ho, hs⟩ | ⟨r, hr, o, ho, hs⟩)
    · exact ⟨r, List.mem_append_left _ hr, o, ho, hs⟩
    · exact ⟨r, List.mem_append_right _ hr, o, ho, hs⟩

theorem Memo.Reads.cons {M : Memo} {a : Place} {b : List Place} {s : Source} :
    M.Reads (a :: b) s ↔ M.Reads [a] s ∨ M.Reads b s := by
  rw [← List.singleton_append, Memo.Reads.append]

theorem Memo.Reads.single {M : Memo} {π : Place} {o : Outcome} {s : Source} (h : M π = some o) :
    M.Reads [π] s ↔ s ∈ o.sources := by
  constructor
  · rintro ⟨r, hr, o', ho', hs⟩
    simp at hr
    subst hr
    rw [h] at ho'
    cases ho'
    exact hs
  · intro hs
    exact ⟨π, by simp, o, h, hs⟩

/-- A value has no sources, so it is not read as a violation. -/
theorem Memo.Reads.single_val {M : Memo} {π : Place} {v : Value} {s : Source}
    (h : M π = some (.val v)) : ¬ M.Reads [π] s := by
  rw [Memo.Reads.single h]
  simp [Outcome.sources]

theorem Memo.Reads.tail {M : Memo} {π : Place} {rs : List Place} {v : Value} {s : Source}
    (h : M π = some (.val v)) (hr : M.Reads (π :: rs) s) : M.Reads rs s := by
  rw [Memo.Reads.cons] at hr
  rcases hr with h1 | h1
  · exact (Memo.Reads.single_val h h1).elim
  · exact h1

theorem OutcomesHave.append_left {a b : List Outcome} {s : Source} (h : OutcomesHave a s) :
    OutcomesHave (a ++ b) s :=
  let ⟨x, hx, hs⟩ := h
  ⟨x, List.mem_append_left _ hx, hs⟩

theorem OutcomesHave.append_right {a b : List Outcome} {s : Source} (h : OutcomesHave b s) :
    OutcomesHave (a ++ b) s :=
  let ⟨x, hx, hs⟩ := h
  ⟨x, List.mem_append_right _ hx, hs⟩

theorem OutcomesHave.cons_tail {x : Outcome} {os : List Outcome} {s : Source}
    (h : OutcomesHave os s) : OutcomesHave (x :: os) s :=
  let ⟨y, hy, hs⟩ := h
  ⟨y, List.mem_cons_of_mem _ hy, hs⟩

theorem OutcomesHave.of_mem {x : Outcome} {os : List Outcome} {s : Source} (hx : x ∈ os)
    (hs : s ∈ x.sources) : OutcomesHave os s := ⟨x, hx, hs⟩

/-! ## The sources of the operators -/

open Classical in
theorem Sources.mem_foldl_dedup (ss acc : List Source) (x : Source) :
    x ∈ ss.foldl (fun acc s => if s ∈ acc then acc else acc ++ [s]) acc ↔ x ∈ acc ∨ x ∈ ss := by
  induction ss generalizing acc with
  | nil => simp
  | cons a ss ih =>
    by_cases h : a ∈ acc
    · simp only [List.foldl_cons, h, ↓reduceIte, ih, List.mem_cons]
      constructor
      · rintro (h1 | h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
      · rintro (h1 | rfl | h1)
        · exact Or.inl h1
        · exact Or.inl h
        · exact Or.inr h1
    · simp only [List.foldl_cons, h, ↓reduceIte, ih, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((h1 | h1) | h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)
      · rintro (h1 | h1 | h1)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1

theorem Sources.mem_dedup {ss : List Source} {x : Source} : x ∈ Sources.dedup ss ↔ x ∈ ss := by
  unfold Sources.dedup
  rw [Sources.mem_foldl_dedup]
  simp

theorem violationOf_sources {S : List Source} {o : Outcome} (h : violationOf S = some o) :
    o.sources = S ∧ S ≠ [] := by
  unfold violationOf at h
  by_cases hS : S = []
  · simp [hS] at h
  · simp only [hS, ↓reduceDIte, Option.some.injEq] at h
    cases h
    exact ⟨rfl, hS⟩

theorem OutcomesHave.mem_flatMap {os : List Outcome} {s : Source} :
    OutcomesHave os s ↔ s ∈ os.flatMap Outcome.sources := by
  simp [OutcomesHave, List.mem_flatMap]

/-- A final source among the operands of an operator is a source of its violation. -/
theorem Outcome.needed_final {os : List Outcome} {o : Outcome} {s : Source}
    (h : OutcomesHave os s) (hf : s.IsFinal = true) (ho : Outcome.needed os = some o) :
    s ∈ o.sources := by
  unfold Outcome.needed at ho
  obtain ⟨hs, _⟩ := violationOf_sources ho
  rw [hs]
  have hm : s ∈ Sources.dedup (os.flatMap Outcome.sources) :=
    Sources.mem_dedup.mpr (OutcomesHave.mem_flatMap.mp h)
  unfold Sources.needed
  have hany : (Sources.dedup (os.flatMap Outcome.sources)).any Source.IsFinal = true :=
    List.any_eq_true.mpr ⟨s, hm, hf⟩
  simp only [hany]
  exact List.mem_filter.mpr ⟨hm, hf⟩

/-- A final source among the operands of a strict operator is a source of its outcome. -/
theorem strict_final {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    {s : Source} (h : OutcomesHave os s) (hf : s.IsFinal = true) (ho : strict os f = some o) :
    s ∈ o.sources := by
  unfold strict at ho
  by_cases hall : os.all Outcome.IsVal = true
  · obtain ⟨x, hx, hs⟩ := h
    have hv := List.all_eq_true.mp hall x hx
    cases x with
    | val v => simp [Outcome.sources] at hs
    | violation S hS => simp [Outcome.IsVal] at hv
  · simp only [hall] at ho
    exact Outcome.needed_final h hf ho

/-- A final source among the operands of a junction: the outcome is a boolean, or it holds the
source, or it holds a source that is not final. -/
theorem junction_final {b : Bool} {os : List Outcome} {o : Outcome} {s : Source}
    (h : OutcomesHave os s) (ho : junction b os = some o) :
    (os.any (Outcome.IsBool b) = true ∧ o = .val (.bool b)) ∨
      (os.any (Outcome.IsBool b) = false ∧
        (s ∈ o.sources ∨ ∃ s' ∈ o.sources, s'.IsFinal = false)) := by
  unfold junction at ho
  by_cases h1 : os.any (Outcome.IsBool b) = true
  · simp only [h1, ↓reduceIte, Option.some.injEq] at ho
    cases ho
    exact Or.inl ⟨h1, rfl⟩
  · refine Or.inr ⟨Bool.not_eq_true _ |>.mp h1, ?_⟩
    simp only [h1] at ho
    by_cases hall : os.all Outcome.IsVal = true
    · exfalso
      obtain ⟨x, hx, hs⟩ := h
      have hv := List.all_eq_true.mp hall x hx
      cases x with
      | val v => simp [Outcome.sources] at hs
      | violation S hS => simp [Outcome.IsVal] at hv
    · simp only [hall] at ho
      unfold Outcome.mayYet at ho
      obtain ⟨hs, hne⟩ := violationOf_sources ho
      rw [hs]
      have hm : s ∈ Sources.dedup (os.flatMap Outcome.sources) :=
        Sources.mem_dedup.mpr (OutcomesHave.mem_flatMap.mp h)
      unfold Sources.mayYet at hne ⊢
      by_cases hany : (Sources.dedup (os.flatMap Outcome.sources)).any
          (fun s => !s.IsFinal) = true
      · simp only [hany, ↓reduceIte] at hne ⊢
        obtain ⟨s', hs'⟩ := List.exists_mem_of_ne_nil _ hne
        have := (List.mem_filter.mp hs').2
        right
        exact ⟨s', hs', by simpa using this⟩
      · simp only [hany]
        exact Or.inl hm

/-! ## What the reads of a rule give -/

theorem Forces.reads {M : Memo} {t : Thunk} {rs : List Place} {o : Outcome} {s : Source}
    (h : Forces M t rs o) (hr : M.Reads rs s) : s ∈ o.sources := by
  cases h with
  | ready => exact (Memo.Reads.nil hr).elim
  | pending hm => exact (Memo.Reads.single hm).mp hr

theorem Gets.reads {M : Memo} {ps : List Place} {os : List Outcome} {s : Source}
    (h : Gets M ps os) (hr : M.Reads ps s) : OutcomesHave os s := by
  induction h with
  | nil => exact (Memo.Reads.nil hr).elim
  | cons hm _ ih =>
    rw [Memo.Reads.cons] at hr
    rcases hr with h1 | h1
    · exact OutcomesHave.of_mem (List.mem_cons_self ..) ((Memo.Reads.single hm).mp h1)
    · exact (ih h1).cons_tail

theorem GetJunction.reads {M : Memo} {b : Bool} {ps rs : List Place} {os : List Outcome}
    {s : Source} (h : GetJunction M b ps rs os) (hr : M.Reads rs s) : OutcomesHave os s := by
  induction h with
  | nil => exact (Memo.Reads.nil hr).elim
  | hit hm hd => exact OutcomesHave.of_mem (List.mem_cons_self ..) ((Memo.Reads.single hm).mp hr)
  | next hm hd _ ih =>
    rw [Memo.Reads.cons] at hr
    rcases hr with h1 | h1
    · exact OutcomesHave.of_mem (List.mem_cons_self ..) ((Memo.Reads.single hm).mp h1)
    · exact (ih h1).cons_tail

theorem Chooses.reads {M : Memo} {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr}
    {rs : List Place} {o : Outcome} {s : Source} (h : Chooses M Φ bs d rs o)
    (hr : M.Reads rs s) : s ∈ o.sources := by
  induction h with
  | default hm => exact (Memo.Reads.single hm).mp hr
  | isTrue hc hb =>
    rw [Memo.Reads.cons] at hr
    rcases hr with h1 | h1
    · exact (Memo.Reads.single_val hc h1).elim
    · exact (Memo.Reads.single hb).mp h1
  | isFalse hc _ ih =>
    rw [Memo.Reads.cons] at hr
    rcases hr with h1 | h1
    · exact (Memo.Reads.single_val hc h1).elim
    · exact ih h1
  | other hc hn => exact (Memo.Reads.single hc).mp hr

theorem Finds.reads {c : Ctx} {op : Expr} {M : Memo} {Φ : Frame} {cond : Expr} {k : Nat}
    {ts : List Thunk} {rs : List Place} {o : Outcome} {s : Source}
    (h : Finds c M op Φ cond k ts rs o) (hr : M.Reads rs s) : s ∈ o.sources := by
  induction h with
  | nil => exact (Memo.Reads.nil hr).elim
  | isTrue hc hf =>
    rw [Memo.Reads.cons] at hr
    rcases hr with h1 | h1
    · exact (Memo.Reads.single_val hc h1).elim
    · exact hf.reads h1
  | isFalse hc _ ih =>
    rw [Memo.Reads.cons] at hr
    rcases hr with h1 | h1
    · exact (Memo.Reads.single_val hc h1).elim
    · exact ih h1
  | other hc hn => exact (Memo.Reads.single hc).mp hr

theorem Keys.reads {c : Ctx} {M : Memo} {ts : List Thunk} {rs : List Place} {os : List Outcome}
    {s : Source} (h : Keys c M ts rs os) (hr : M.Reads rs s) : OutcomesHave os s := by
  induction h with
  | nil => exact (Memo.Reads.nil hr).elim
  | cons hf hp hk _ ih =>
    rw [Memo.Reads.append, Memo.Reads.append] at hr
    rcases hr with (h1 | h1) | h1
    · have := hf.reads h1
      simp [Outcome.sources] at this
    · exact (hk.reads h1).append_left.cons_tail
    · exact (ih h1).append_right.cons_tail
  | none hf hn _ ih =>
    rw [Memo.Reads.append] at hr
    rcases hr with h1 | h1
    · exact OutcomesHave.of_mem (List.mem_cons_self ..) (hf.reads h1)
    · exact (ih h1).cons_tail

theorem InstanceAt.noReads {c : Ctx} {M : Memo} {q : Key} {i : Instance} {rs : List Place}
    {s : Source} (h : InstanceAt c M q i rs) : ¬ M.Reads rs s := by
  induction h with
  | root => exact Memo.Reads.nil
  | app hi he hm hp hq ih =>
    intro hr
    rw [Memo.Reads.append] at hr
    rcases hr with h1 | h1
    · exact ih h1
    · exact Memo.Reads.single_val hm h1
  | row hi hD hmm hm ht hf hp hq ih =>
    intro hr
    rw [Memo.Reads.append, Memo.Reads.append] at hr
    rcases hr with (h1 | h1) | h1
    · exact ih h1
    · exact Memo.Reads.single_val hm h1
    · have := hf.reads h1
      simp [Outcome.sources] at this

theorem InstancesAt.noReads {c : Ctx} {M : Memo} {ks : List Key} {js : List Instance}
    {rs : List Place} {s : Source} (h : InstancesAt c M ks js rs) : ¬ M.Reads rs s := by
  induction h with
  | nil => exact Memo.Reads.nil
  | cons hi _ ih =>
    intro hr
    rw [Memo.Reads.append] at hr
    rcases hr with h1 | h1
    · exact hi.noReads h1
    · exact ih h1

theorem PathRead.reads {c : Ctx} {M : Memo} {q : Key} {o : Outcome} {rs : List Place} {s : Source}
    (h : PathRead c M q o rs) (hr : M.Reads rs s) : s ∈ o.sources := by
  cases h with
  | inst hi _ => exact (hi.noReads hr).elim
  | missing hi _ _ _ _ _ _ _ hM =>
    rw [Memo.Reads.append] at hr
    rcases hr with h1 | h1
    · exact (hi.noReads h1).elim
    · exact (Memo.Reads.single hM).mp h1

theorem PathsRead.reads {c : Ctx} {M : Memo} {ks : List Key} {os : List Outcome}
    {rs : List Place} {s : Source} (h : PathsRead c M ks os rs) (hr : M.Reads rs s) :
    OutcomesHave os s := by
  induction h with
  | nil => exact (Memo.Reads.nil hr).elim
  | cons hp _ ih =>
    rw [Memo.Reads.append] at hr
    rcases hr with h1 | h1
    · exact OutcomesHave.of_mem (List.mem_cons_self ..) (hp.reads h1)
    · exact (ih h1).cons_tail

theorem PathsReadW.reads {c : Ctx} {M : Memo} {w : Outcome} {ks : List Key} {os : List Outcome}
    {rs : List Place} {s : Source} (h : PathsReadW c M w ks os rs) (hr : M.Reads rs s) :
    OutcomesHave os s := by
  induction h with
  | nil => exact (Memo.Reads.nil hr).elim
  | read hok hp _ ih =>
    rw [Memo.Reads.append] at hr
    rcases hr with h1 | h1
    · exact OutcomesHave.of_mem (List.mem_cons_self ..) (hp.reads h1)
    · exact (ih h1).cons_tail
  | wrong hw _ ih => exact (ih hr).cons_tail

mutual

theorem ReadsSup.reads {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {T : Ty}
    {rv : ReqVal} {rs : List Place} {o : Outcome} {s : Source}
    (h : ReadsSup c M Φ i l Tm T rv rs o) (hf : s.IsFinal = true) (hr : M.Reads rs s) :
    s ∈ o.sources := by
  cases h with
  | wrong hn => exact (Memo.Reads.nil hr).elim
  | bool => exact (Memo.Reads.nil hr).elim
  | num hf' => exact (Memo.Reads.nil hr).elim
  | text hs => exact (Memo.Reads.nil hr).elim
  | amount hs hj hg ho =>
    rw [Memo.Reads.append] at hr
    rcases hr with h1 | h1
    · exact strict_final (hj.reads h1).append_left hf ho
    · exact strict_final (hg.reads h1).append_right hf ho
  | ratio hs ho => exact (Memo.Reads.nil hr).elim
  | range hs ha hb ho =>
    rw [Memo.Reads.append] at hr
    rcases hr with h1 | h1
    · exact strict_final (OutcomesHave.of_mem (by simp) (ReadsSup.reads ha hf h1)) hf ho
    · exact strict_final (OutcomesHave.of_mem (by simp) (ReadsSup.reads hb hf h1)) hf ho
  | list hs hi ho => exact strict_final (ReadsItems.reads hi hf hr) hf ho
  | rowsInst hS => exact (Memo.Reads.nil hr).elim
  | rowsRow => exact (Memo.Reads.nil hr).elim

theorem ReadsItems.reads {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {e : Elem}
    {xs : List ReqVal} {rs : List Place} {os : List Outcome} {s : Source}
    (h : ReadsItems c M Φ i l Tm e xs rs os) (hf : s.IsFinal = true) (hr : M.Reads rs s) :
    OutcomesHave os s := by
  cases h with
  | nil => exact (Memo.Reads.nil hr).elim
  | cons hx hrest =>
    rw [Memo.Reads.append] at hr
    rcases hr with h1 | h1
    · exact OutcomesHave.of_mem (List.mem_cons_self ..) (ReadsSup.reads hx hf h1)
    · exact (ReadsItems.reads hrest hf h1).cons_tail

end

/-- A source of the outcome of the row of a size is a source of the size: a violation is passed on. -/
theorem sizeOut_sources {c : Ctx} {Φ : Frame} {m u : Nat} {oe o : Outcome} {s : Source}
    (hs : s ∈ oe.sources) (h : sizeOut c Φ m u oe = some o) : s ∈ o.sources := by
  cases oe with
  | val v => simp [Outcome.sources] at hs
  | violation S hS =>
    simp only [sizeOut, Option.some.injEq] at h
    subst h
    exact hs

/-- The places a junction reads and their outcomes: every place read has its outcome among them, and
every outcome is of a place read. -/
theorem GetJunction.mem {M : Memo} {b : Bool} {ps rs : List Place} {os : List Outcome}
    (h : GetJunction M b ps rs os) :
    (∀ r' ∈ rs, ∃ o' ∈ os, M r' = some o') ∧ (∀ o' ∈ os, ∃ r' ∈ rs, M r' = some o') := by
  induction h with
  | nil => exact ⟨by simp, by simp⟩
  | hit hm hd =>
    exact ⟨fun r' hr' => ⟨_, List.mem_singleton_self _, by simp at hr'; subst hr'; exact hm⟩,
      fun o' ho' => ⟨_, List.mem_singleton_self _, by simp at ho'; subst ho'; exact hm⟩⟩
  | next hm hd _ ih =>
    refine ⟨fun r' hr' => ?_, fun o' ho' => ?_⟩
    · rcases List.mem_cons.mp hr' with rfl | h1
      · exact ⟨_, List.mem_cons_self .., hm⟩
      · obtain ⟨o'', h2, h3⟩ := ih.1 r' h1
        exact ⟨o'', List.mem_cons_of_mem _ h2, h3⟩
    · rcases List.mem_cons.mp ho' with rfl | h1
      · exact ⟨_, List.mem_cons_self .., hm⟩
      · obtain ⟨r'', h2, h3⟩ := ih.2 o' h1
        exact ⟨r'', List.mem_cons_of_mem _ h2, h3⟩

/-- A junction has an operand that decides it exactly when a place it reads has that value. -/
theorem GetJunction.any_iff {M : Memo} {b : Bool} {ps rs : List Place} {os : List Outcome}
    (h : GetJunction M b ps rs os) :
    os.any (Outcome.IsBool b) = true ↔ ∃ r' ∈ rs, M r' = some (.val (.bool b)) := by
  constructor
  · intro h1
    obtain ⟨o', ho', hb⟩ := List.any_eq_true.mp h1
    obtain ⟨r', hr', hm⟩ := h.mem.2 o' ho'
    cases o' with
    | val v =>
      cases v <;> simp [Outcome.IsBool] at hb
      subst hb
      exact ⟨r', hr', hm⟩
    | violation S hS => simp [Outcome.IsBool] at hb
  · rintro ⟨r', hr', hm⟩
    obtain ⟨o', ho', hm'⟩ := h.mem.1 r' hr'
    rw [hm] at hm'
    cases hm'
    exact List.any_eq_true.mpr ⟨_, ho', by simp [Outcome.IsBool]⟩

/-- A final source that a rule reads is a source of its outcome, but for a junction. -/
theorem Step.finalIsFinal {c : Ctx} {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    {s : Source} (h : Step c M π rs o) (hr : M.Reads rs s) (hf : s.IsFinal = true) :
    s ∈ o.sources ∨ ∃ b, π.expr.Absorbing = some b ∧
      (((∃ r' ∈ rs, M r' = some (.val (.bool b))) ∧ o = .val (.bool b)) ∨
        ((∀ r' ∈ rs, M r' ≠ some (.val (.bool b))) ∧ ∃ s' ∈ o.sources, s'.IsFinal = false)) := by
  have nil : ∀ {P : Prop}, M.Reads [] s → P := fun h => (Memo.Reads.nil h).elim
  have junc : ∀ {os : List Outcome} {b : Bool} {ps rj : List Place},
      GetJunction M b ps rj os → OutcomesHave os s → junction b os = some o →
      π.expr.Absorbing = some b →
      s ∈ o.sources ∨ ∃ b, π.expr.Absorbing = some b ∧
      (((∃ r' ∈ rj, M r' = some (.val (.bool b))) ∧ o = .val (.bool b)) ∨
        ((∀ r' ∈ rj, M r' ≠ some (.val (.bool b))) ∧ ∃ s' ∈ o.sources, s'.IsFinal = false)) := by
    intro os b ps rj hg hh ho hj
    rcases junction_final hh ho with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
    · exact Or.inr ⟨b, hj, Or.inl ⟨hg.any_iff.mp h1, h2⟩⟩
    · exact Or.inl h2
    · refine Or.inr ⟨b, hj, Or.inr ⟨fun r' hr' hm => ?_, h2⟩⟩
      have := hg.any_iff.mpr ⟨r', hr', hm⟩
      rw [h1] at this
      cases this
  have juncL : ∀ {os : List Outcome} {b : Bool} {ps rj : List Place} {Ll : Place} {ts : List Thunk} {v : Value},
      M Ll = some (.val v) → v.asList? = some ts → GetJunction M b ps rj os → OutcomesHave os s →
      junction b os = some o → π.expr.Absorbing = some b →
      s ∈ o.sources ∨ ∃ b, π.expr.Absorbing = some b ∧
      (((∃ r' ∈ Ll :: rj, M r' = some (.val (.bool b))) ∧ o = .val (.bool b)) ∨
        ((∀ r' ∈ Ll :: rj, M r' ≠ some (.val (.bool b))) ∧
          ∃ s' ∈ o.sources, s'.IsFinal = false)) := by
    intro os b ps rj Ll ts v hl hv hg hh ho hj
    rcases junc hg hh ho hj with h1 | ⟨b', hb', h2 | h2⟩
    · exact Or.inl h1
    · obtain ⟨⟨r', hr', hm⟩, h3⟩ := h2
      have := Option.some.inj (hb'.symm.trans hj)
      subst this
      exact Or.inr ⟨b', hb', Or.inl ⟨⟨r', List.mem_cons_of_mem _ hr', hm⟩, h3⟩⟩
    · obtain ⟨h2, h3⟩ := h2
      have := Option.some.inj (hb'.symm.trans hj)
      subst this
      refine Or.inr ⟨b', hb', Or.inr ⟨fun r' hr' hm => ?_, h3⟩⟩
      rcases List.mem_cons.mp hr' with rfl | h4
      · rw [hl] at hm; cases hm; simp [Value.asList?] at hv
      · exact h2 r' h4 hm
  cases h with
  | boolean => exact nil hr
  | number => exact nil hr
  | text => exact nil hr
  | self => exact nil hr
  | apply => exact nil hr
  | list => exact nil hr
  | name hD hm hh => exact Or.inl ((Memo.Reads.single hh).mp hr)
  | binder ht hf' => exact Or.inl (hf'.reads hr)
  | project he hD hm hh => exact Or.inl ((Memo.Reads.single hh).mp (hr.tail he))
  | projectNone he hn => exact Or.inl ((Memo.Reads.single he).mp hr)
  | givenBound hb hf' => exact Or.inl (hf'.reads hr)
  | givenSupplied hb hD hm hq hs => exact Or.inl (ReadsSup.reads hs hf hr)
  | givenFallback hb hq hh => exact Or.inl ((Memo.Reads.single hh).mp hr)
  | givenPresent hb hq => exact nil hr
  | unit hg hs ho =>
    rw [Memo.Reads.append] at hr
    rcases hr with h1 | h1
    · exact Or.inl (strict_final (hg.reads h1).append_left hf ho)
    · exact Or.inl (strict_final (hs.reads h1).append_right hf ho)
  | sizeOf hΦ hD he hh ho => exact Or.inl (sizeOut_sources ((Memo.Reads.single hh).mp hr) ho)
  | prim hg ho => exact Or.inl (strict_final (hg.reads hr) hf ho)
  | range hg ho => exact Or.inl (strict_final (hg.reads hr) hf ho)
  | lower hg ho => exact Or.inl (strict_final (hg.reads hr) hf ho)
  | upper hg ho => exact Or.inl (strict_final (hg.reads hr) hf ho)
  | member hg ho => exact Or.inl (strict_final (hg.reads hr) hf ho)
  | and hg ho => exact junc hg (hg.reads hr) ho rfl
  | or hg ho => exact junc hg (hg.reads hr) ho rfl
  | choose hc => exact Or.inl (hc.reads hr)
  | violate hg ho => exact Or.inl (strict_final (hg.reads hr) hf ho)
  | append hg ho => exact Or.inl (strict_final (hg.reads hr) hf ho)
  | map hl _ => exact (Memo.Reads.single_val hl hr).elim
  | mapNone hl hn => exact Or.inl ((Memo.Reads.single hl).mp hr)
  | filter hl _ hg ho => exact Or.inl (strict_final (hg.reads (hr.tail hl)) hf ho)
  | filterNone hl hn => exact Or.inl ((Memo.Reads.single hl).mp hr)
  | sort hl _ hg ho => exact Or.inl (strict_final (hg.reads (hr.tail hl)) hf ho)
  | sortNone hl hn => exact Or.inl ((Memo.Reads.single hl).mp hr)
  | find hl _ hfd => exact Or.inl (hfd.reads (hr.tail hl))
  | findNone hl hn => exact Or.inl ((Memo.Reads.single hl).mp hr)
  | any hl hv hg ho => exact juncL hl hv hg (hg.reads (hr.tail hl)) ho rfl
  | anyNone hl hn => exact Or.inl ((Memo.Reads.single hl).mp hr)
  | all hl hv hg ho => exact juncL hl hv hg (hg.reads (hr.tail hl)) ho rfl
  | allNone hl hn => exact Or.inl ((Memo.Reads.single hl).mp hr)
  | sum hl _ hg ho => exact Or.inl (strict_final (hg.reads (hr.tail hl)) hf ho)
  | sumNone hl hn => exact Or.inl ((Memo.Reads.single hl).mp hr)
  | product hl _ hg ho => exact Or.inl (strict_final (hg.reads (hr.tail hl)) hf ho)
  | productNone hl hn => exact Or.inl ((Memo.Reads.single hl).mp hr)
  | top hg ho => exact Or.inl (strict_final (hg.reads hr) hf ho)
  | first hl _ hfd => exact Or.inl (hfd.reads (hr.tail hl))
  | firstEmpty hl _ => exact (Memo.Reads.single_val hl hr).elim
  | firstNone hl hn => exact Or.inl ((Memo.Reads.single hl).mp hr)
  | last hl _ ht hfd => exact Or.inl (hfd.reads (hr.tail hl))
  | lastEmpty hl _ => exact (Memo.Reads.single_val hl hr).elim
  | lastNone hl hn => exact Or.inl ((Memo.Reads.single hl).mp hr)
  | unique hl _ hk ho => exact Or.inl (strict_final (hk.reads (hr.tail hl)) hf ho)
  | uniqueNone hl hn => exact Or.inl ((Memo.Reads.single hl).mp hr)
  | index hl _ hk ho => exact Or.inl (strict_final (hk.reads (hr.tail hl)) hf ho)
  | indexNone hl hn => exact Or.inl ((Memo.Reads.single hl).mp hr)
  | lookup hg ho => exact Or.inl (strict_final (hg.reads hr) hf ho)

/-- The cases of theorem 10, before the sources of the `present` case are fixed: `FinalIsFinal` without
the equality of the sources to those that `junction` fixes. -/
def FinalIsFinalCases (es : List Entry) : Prop :=
  ∀ i e, es[i]? = some e →
    let M := Memo.ofEntries (es.take i)
    ∀ r ∈ e.reads, ∀ o, M r = some o → ∀ s ∈ o.sources, s.IsFinal = true →
      s ∈ e.outcome.sources ∨
        ∃ b, e.place.expr.Absorbing = some b ∧
          (((∃ r' ∈ e.reads, M r' = some (.val (.bool b))) ∧ e.outcome = .val (.bool b)) ∨
            ((∀ r' ∈ e.reads, M r' ≠ some (.val (.bool b))) ∧
              ∃ s' ∈ e.outcome.sources, s'.IsFinal = false))

/-- Theorem 10, the cases: a final source is final. -/
theorem finalIsFinal_cases (c : Ctx) {es : List Entry} (h : IsAnswer c es) : FinalIsFinalCases es := by
  intro i e hi M r hr o hMo s hs hf
  exact (h.2 i e hi).finalIsFinal ⟨r, hr, o, hMo, hs⟩ hf

end Lemma.Ir
