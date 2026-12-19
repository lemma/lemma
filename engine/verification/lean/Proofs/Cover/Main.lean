module
public import Proofs.Cover.Step6
public import Proofs.PlacedIn

/-! The cover of the answer : every entry of an answer in which every entry is of
`PlacedIn` or read later is a place of the nodes of the roots or of a size, for the instances of the frames of
the entries, and every instance in the frame of an entry is one that the answer makes. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

variable {c : Ctx} {A : Annotations} {es : List Entry}

theorem ofEntries_take {i : Nat} {π : Place} {o : Outcome}
    (h : Memo.ofEntries (es.take i) π = some o) :
    ∃ k, k < i ∧ ∃ e', es[k]? = some e' ∧ e'.place = π ∧ e'.outcome = o := by
  unfold Memo.ofEntries at h
  obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
  have hmem := List.mem_of_find?_eq_some he'
  have hpl : e'.place = π := by simpa using List.find?_some he'
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
  rw [List.getElem?_take] at hk
  split at hk
  · exact ⟨k, by assumption, e', hk, hpl, rfl⟩
  · simp at hk

theorem size_cov (hA : IsAnswer c es) :
    ∀ e ∈ es, ∀ m u, e.place.expr = .sizeOf m u → Cov c A es e.place := by
  intro e he m u hu
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hstep := hA.2 i es[i] (List.getElem?_eq_getElem hi)
  generalize es[i] = e at *
  rcases hp : e.place with ⟨Φ, ex⟩
  rw [hp] at hu hstep
  simp only at hu
  subst hu
  generalize e.reads = rs at hstep
  generalize e.outcome = o at hstep
  cases hstep with
  | sizeOf hΦ hD hsz h ho =>
    obtain ⟨t, r, ht, hr, rfl, rfl, -⟩ := Definition.size_spec hsz
    refine Or.inr (mem_sizeOfPlaces.mpr ⟨_, _, Φ.instance, t, r, hD, ?_, ht, hr, ?_⟩)
    · exact mem_answerInstances.mpr ⟨rfl, e, he, by rw [hp]⟩
    · exact congrArg (fun f => (⟨f, _⟩ : Place)) hΦ

theorem Env.of_take (hS : CoverFacts c A) (hA : IsAnswer c es) (i : Nat) :
    Env c A es (Memo.ofEntries (es.take i)) where
  setup := hS
  nodup := hA.1
  entry := by
    intro π o h
    obtain ⟨k, -, e', hk, hp, ho⟩ := ofEntries_take h
    exact ⟨e', List.mem_of_getElem? hk, hp, ho⟩
  size := size_cov hA

/-- The outcome of a covered entry is covered, and what its rule reads is covered. -/
theorem entry_cv (hS : CoverFacts c A) (hA : IsAnswer c es) :
    ∀ (i : Nat) (e : Entry), es[i]? = some e → CV c A es e.place →
      OCE c A es e.outcome ∧ ∀ r ∈ e.reads, CV c A es r := by
  intro i
  refine Nat.strong_induction_on i ?_
  clear i
  intro i ih
  · intro e he hcv
    have hG : ∀ π o, Memo.ofEntries (es.take i) π = some o → CV c A es π → OCE c A es o := by
      intro π o h hπ
      obtain ⟨k, hk, e', hk', rfl, rfl⟩ := ofEntries_take h
      exact (ih k hk e' hk' hπ).1
    have := step_cv (Env.of_take hS hA i) hG (hA.2 i e he) hcv ⟨e, List.mem_of_getElem? he, rfl⟩
    exact ⟨this.2, this.1⟩

/-- The value of a covered entry is covered. -/
theorem memo_cv (hS : CoverFacts c A) (hA : IsAnswer c es) {π : Place} {o : Outcome}
    (h : Memo.ofEntries es π = some o) (hπ : CV c A es π) : OCE c A es o := by
  unfold Memo.ofEntries at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  have hmem := List.mem_of_find?_eq_some he
  have hpl : e.place = π := by simpa using List.find?_some he
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  subst hpl
  exact (entry_cv hS hA i e hi hπ).1

theorem hasEntry_of_memo {π : Place} {o : Outcome} (h : Memo.ofEntries es π = some o) :
    ∃ e ∈ es, e.place = π := by
  unfold Memo.ofEntries at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨e, List.mem_of_find?_eq_some he, by simpa using List.find?_some he⟩

theorem inst_of_entry {π : Place} (h : ∃ e ∈ es, e.place = π) :
    π.frame.instance ∈ answerInstances es π.frame.instance.definition := by
  obtain ⟨e, he, rfl⟩ := h
  exact mem_answerInstances.mpr ⟨rfl, e, he, rfl⟩

/-- A place of `PlacedIn` that has an entry is covered: the cover is kept by every way that
`PlacedIn` reaches a place. -/
theorem placedIn_ind (hS : CoverFacts c A) (hA : IsAnswer c es) :
    PlacedInd c es (fun π => (∃ e ∈ es, e.place = π) → CV c A es π)
      (VC (Cov c A es) (Made c es)) := by
  have E : Env c A es (Memo.ofEntries es) := by
    have := Env.of_take hS hA es.length
    rwa [List.take_length] at this
  refine
    { root := ?_
      part := ?_
      element := ?_
      read := fun i e hi hP r hr _ =>
        (entry_cv hS hA i e hi (hP ⟨e, List.mem_of_getElem? hi, rfl⟩)).2 r hr
      list := ?_
      value := fun π v hP hv => memo_cv hS hA hv (hP (hasEntry_of_memo hv))
      ready := ?_
      row := ?_
      inst := ?_
      size := ?_ }
  · intro π hr hπ
    obtain ⟨D, m, hD, hm, rfl⟩ := hr
    refine ⟨Or.inl (rootPlaces_member_of_mem (inst_of_entry hπ) hD hm), ?_, ?_⟩
    · exact IC.mk Made.root (by simp)
    · simp [Ctx.rootInstance, Instance.frame, Frame.bound]
  · intro Φ e p he hP hp _
    have h1 := hP he
    unfold Expr.framedParts at hp
    rcases hb : e.bodyOp? with _ | ⟨l, bd⟩
    · rw [hb] at hp
      exact cv_part E h1 hb hp
    · rw [hb] at hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact cv_operand E h1 hb
  · intro Φ e l b v ts t j he hP hb hl hv ht _
    have h1 := hP he
    have hlv := memo_cv hS hA hl (cv_operand E h1 hb)
    exact cv_body E h1 hb hl hv ht (VC.asList hlv hv t (List.mem_of_getElem? ht))
  · intro π ts t e Φ hP hv ht he' _
    have h2 := memo_cv hS hA hv (hP (hasEntry_of_memo hv))
    cases h2 with
    | list hl =>
      have := hl _ ht
      rw [he'] at this
      exact this.pending_cv
  · intro ts t v hQ ht hr
    cases hQ with
    | list hl' =>
      have := hl' _ ht
      rw [hr] at this
      cases this with
      | ready h => exact h
  · intro rows j ks hQ hr
    cases hQ with
    | keyed hk' _ => exact VC.inst (hk' _ hr)
  · intro j D m hQ hD hm hπ
    exact ⟨Or.inl (rootPlaces_member_of_mem (inst_of_entry hπ) hD hm), IC.of_oc hQ,
      by simp [Instance.frame, Frame.bound]⟩
  · intro j D t r hQ hD ht hr hπ
    obtain ⟨e, he, hp⟩ := hπ
    exact ⟨hp ▸ size_cov hA e he _ _ (by rw [hp]), IC.of_oc hQ,
      by simp [Instance.sizeFrame, Frame.bound]⟩

/-- Every entry of an answer in which every entry is of `PlacedIn` or read later is covered, in a
covered frame. -/
theorem answer_cv_of_shape (hS : CoverFacts c A) (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) :
    ∀ e ∈ es, CV c A es e.place :=
  fun e he => (placedIn_ind hS hA).all hA hall e he ⟨e, he, rfl⟩

theorem answer_cv (hS : Setup c A) (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) :
    ∀ e ∈ es, CV c A es e.place :=
  answer_cv_of_shape ⟨hS.planned.hshaped,hS.structural.agrees⟩ hA hall

/-- The cover: every entry of an answer in which every entry is of `PlacedIn` or read later is a
place of a node of a root, or of a size, for the instances in the frames of the entries. -/
theorem answer_cover (hS : Setup c A) (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) :
    ∀ e ∈ es, e.place ∈ rootPlaces c.prog A (Memo.ofEntries es) (answerInstances es) ∨
      e.place ∈ sizeOfPlaces c.prog (answerInstances es) :=
  fun e he => (answer_cv hS hA hall e he).1

/-- Every instance in the frame of an entry is one that the answer makes. -/
theorem answer_made (hS : Setup c A) (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) :
    ∀ e ∈ es, Made c es e.place.frame.instance :=
  fun e he => (answer_cv hS hA hall e he).2.1.made

/-- A strict operator that gives a value read values only. -/
theorem strict_val {os : List Outcome} {f : List Value → Option Outcome} {v : Value}
    (h : strict os f = some (.val v)) : ∃ vs, os = vs.map Outcome.val ∧ f vs = some (.val v) := by
  unfold strict at h
  by_cases hall : os.all Outcome.IsVal = true
  · simp only [hall] at h
    obtain ⟨vs, hvs, hf⟩ := Option.bind_eq_some_iff.mp h
    refine ⟨vs, ?_, hf⟩
    clear hf h
    induction os generalizing vs with
    | nil => simp at hvs; subst hvs; rfl
    | cons o os ih =>
      rw [List.all_cons, Bool.and_eq_true] at hall
      cases o with
      | violation S hS => simp [Outcome.IsVal] at hall
      | val w =>
        rw [List.mapM_cons] at hvs
        simp only [Outcome.value?, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at hvs
        obtain ⟨ws, hws, hw⟩ := Option.bind_eq_some_iff.mp hvs
        simp only [Option.some.injEq] at hw
        subst hw
        simp only [List.map_cons, List.cons.injEq, true_and]
        exact ih hall.2 ws hws
  · split at h
    · exact absurd ‹_› hall
    · unfold Outcome.combined violationOf at h
      split at h <;> simp at h

end BoundProof

end Lemma.Ir
