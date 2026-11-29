module
public import Proofs.FinalIsFinal

/-! Theorem 4, provenance (`CORE.md` 12), the sources of the operators: a source of the outcome of
a strict operator, of a junction, or of the violation of operands is a source of an operand; the
operators never invent one. -/

@[expose] public section

namespace Lemma.Ir

theorem Memo.Reads.mono {M : Memo} {a b : List Place} {s : Source} (h : M.Reads a s)
    (hab : ∀ x ∈ a, x ∈ b) : M.Reads b s :=
  let ⟨r, hr, o, ho, hs⟩ := h
  ⟨r, hab r hr, o, ho, hs⟩

theorem Outcome.needed_sub {os : List Outcome} {o : Outcome} {s : Source}
    (ho : Outcome.needed os = some o) (hs : s ∈ o.sources) : OutcomesHave os s := by
  unfold Outcome.needed at ho
  obtain ⟨h1, _⟩ := violationOf_sources ho
  rw [h1] at hs
  have hm : s ∈ Sources.dedup (os.flatMap Outcome.sources) := by
    unfold Sources.needed at hs
    split_ifs at hs
    · exact (List.mem_filter.mp hs).1
    · exact hs
  exact OutcomesHave.mem_flatMap.mpr (Sources.mem_dedup.mp hm)

theorem Outcome.mayYet_sub {os : List Outcome} {o : Outcome} {s : Source}
    (ho : Outcome.mayYet os = some o) (hs : s ∈ o.sources) : OutcomesHave os s := by
  unfold Outcome.mayYet at ho
  obtain ⟨h1, _⟩ := violationOf_sources ho
  rw [h1] at hs
  have hm : s ∈ Sources.dedup (os.flatMap Outcome.sources) := by
    unfold Sources.mayYet at hs
    split_ifs at hs
    · exact (List.mem_filter.mp hs).1
    · exact hs
  exact OutcomesHave.mem_flatMap.mpr (Sources.mem_dedup.mp hm)

/-- A source of a strict operator is a source of an operand, or of what the operation on values
gives. -/
theorem strict_sub {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    {s : Source} {P : Prop} (ho : strict os f = some o) (hs : s ∈ o.sources)
    (hf : ∀ vs o', f vs = some o' → s ∈ o'.sources → P) : OutcomesHave os s ∨ P := by
  unfold strict at ho
  by_cases hall : os.all Outcome.IsVal = true
  · simp only [hall, ↓reduceIte] at ho
    obtain ⟨vs, _, hv⟩ := Option.bind_eq_some_iff.mp ho
    exact Or.inr (hf vs o hv hs)
  · simp only [hall] at ho
    exact Or.inl (Outcome.needed_sub ho hs)

theorem junction_sub {b : Bool} {os : List Outcome} {o : Outcome} {s : Source}
    (ho : junction b os = some o) (hs : s ∈ o.sources) : OutcomesHave os s := by
  unfold junction at ho
  by_cases h1 : os.any (Outcome.IsBool b) = true
  · simp only [h1, ↓reduceIte, Option.some.injEq] at ho
    subst ho
    simp [Outcome.sources] at hs
  · simp only [h1] at ho
    by_cases hall : os.all Outcome.IsVal = true
    · simp only [hall, ↓reduceIte] at ho
      simp at ho
      subst ho
      simp [Outcome.sources] at hs
    · simp only [hall] at ho
      exact Outcome.mayYet_sub ho hs

/-! ## What the reads of a rule hold -/

theorem Forces.reads_of {M : Memo} {t : Thunk} {rs : List Place} {o : Outcome} {s : Source}
    (h : Forces M t rs o) (hs : s ∈ o.sources) : M.Reads rs s := by
  cases h with
  | ready => simp [Outcome.sources] at hs
  | pending hm => exact (Memo.Reads.single hm).mpr hs

theorem Gets.reads_of {M : Memo} {ps : List Place} {os : List Outcome} {s : Source}
    (h : Gets M ps os) (hs : OutcomesHave os s) : M.Reads ps s := by
  induction h with
  | nil => obtain ⟨x, hx, _⟩ := hs; simp at hx
  | cons hm _ ih =>
    obtain ⟨x, hx, hxs⟩ := hs
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Memo.Reads.cons.mpr (Or.inl ((Memo.Reads.single hm).mpr hxs))
    · exact Memo.Reads.cons.mpr (Or.inr (ih ⟨x, hx, hxs⟩))

theorem PathRead.reads_of {c : Ctx} {M : Memo} {q : Key} {o : Outcome} {rs : List Place}
    {s : Source} (h : PathRead c M q o rs) (hs : s ∈ o.sources) : M.Reads rs s := by
  cases h with
  | inst hi _ => simp [Outcome.sources] at hs
  | missing hi _ _ _ _ _ _ _ hM =>
    exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), _, hM, hs⟩

theorem PathsRead.reads_of {c : Ctx} {M : Memo} {ks : List Key} {os : List Outcome}
    {rs : List Place} {s : Source} (h : PathsRead c M ks os rs) (hs : OutcomesHave os s) :
    M.Reads rs s := by
  induction h with
  | nil => obtain ⟨x, hx, _⟩ := hs; simp at hx
  | cons hp _ ih =>
    obtain ⟨x, hx, hxs⟩ := hs
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (hp.reads_of hxs).mono fun z hz => List.mem_append_left _ hz
    · exact (ih ⟨x, hx, hxs⟩).mono fun z hz => List.mem_append_right _ hz

theorem PathsReadW.reads_of {c : Ctx} {M : Memo} {w : Outcome} {ks : List Key}
    {os : List Outcome} {rs : List Place} {s : Source} (h : PathsReadW c M w ks os rs)
    (hs : OutcomesHave os s) : M.Reads rs s ∨ s ∈ w.sources := by
  induction h with
  | nil => obtain ⟨x, hx, _⟩ := hs; simp at hx
  | read hok hp _ ih =>
    obtain ⟨x, hx, hxs⟩ := hs
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl ((hp.reads_of hxs).mono fun z hz => List.mem_append_left _ hz)
    · rcases ih ⟨x, hx, hxs⟩ with h1 | h1
      · exact Or.inl (h1.mono fun z hz => List.mem_append_right _ hz)
      · exact Or.inr h1
  | wrong hw _ ih =>
    obtain ⟨x, hx, hxs⟩ := hs
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr hxs
    · exact ih ⟨x, hx, hxs⟩

theorem GetJunction.reads_of {M : Memo} {b : Bool} {ps rs : List Place} {os : List Outcome}
    {s : Source} (h : GetJunction M b ps rs os) (hs : OutcomesHave os s) : M.Reads rs s := by
  induction h with
  | nil => obtain ⟨x, hx, _⟩ := hs; simp at hx
  | hit hm hd =>
    obtain ⟨x, hx, hxs⟩ := hs
    simp at hx
    subst hx
    exact (Memo.Reads.single hm).mpr hxs
  | next hm hd _ ih =>
    obtain ⟨x, hx, hxs⟩ := hs
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Memo.Reads.cons.mpr (Or.inl ((Memo.Reads.single hm).mpr hxs))
    · exact Memo.Reads.cons.mpr (Or.inr (ih ⟨x, hx, hxs⟩))

theorem Chooses.reads_of {M : Memo} {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr}
    {rs : List Place} {o : Outcome} {s : Source} (h : Chooses M Φ bs d rs o)
    (hs : s ∈ o.sources) : M.Reads rs s := by
  induction h with
  | default hm => exact (Memo.Reads.single hm).mpr hs
  | isTrue hc hb => exact Memo.Reads.cons.mpr (Or.inr ((Memo.Reads.single hb).mpr hs))
  | isFalse hc _ ih => exact Memo.Reads.cons.mpr (Or.inr (ih hs))
  | other hc hn => exact (Memo.Reads.single hc).mpr hs

/-- A source of `find` is read, or is the source that an exhausted search raises. -/
theorem Finds.reads_of {c : Ctx} {op : Expr} {M : Memo} {Φ : Frame} {cond : Expr} {k : Nat}
    {ts : List Thunk} {rs : List Place} {o : Outcome} {s : Source}
    (h : Finds c M op Φ cond k ts rs o) (hs : s ∈ o.sources) :
    M.Reads rs s ∨ s = ⟨c.subject Φ, .match_ []⟩ := by
  induction h with
  | nil =>
    right
    simpa [Ctx.raise, Outcome.sources] using hs
  | isTrue hc hf => exact Or.inl (Memo.Reads.cons.mpr (Or.inr (hf.reads_of hs)))
  | isFalse hc _ ih =>
    rcases ih hs with h1 | h1
    · exact Or.inl (Memo.Reads.cons.mpr (Or.inr h1))
    · exact Or.inr h1
  | other hc hn => exact Or.inl ((Memo.Reads.single hc).mpr hs)

theorem Keys.reads_of {c : Ctx} {M : Memo} {ts : List Thunk} {rs : List Place}
    {os : List Outcome} {s : Source} (h : Keys c M ts rs os) (hs : OutcomesHave os s) :
    M.Reads rs s := by
  induction h with
  | nil => obtain ⟨x, hx, _⟩ := hs; simp at hx
  | cons hf hp hk _ ih =>
    obtain ⟨x, hx, hxs⟩ := hs
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [Outcome.sources] at hxs
    · rcases List.mem_append.mp hx with hx | hx
      · exact Memo.Reads.append.mpr (Or.inl (Memo.Reads.append.mpr (Or.inr
          (hk.reads_of ⟨x, hx, hxs⟩))))
      · exact Memo.Reads.append.mpr (Or.inr (ih ⟨x, hx, hxs⟩))
  | none hf hn _ ih =>
    obtain ⟨x, hx, hxs⟩ := hs
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Memo.Reads.append.mpr (Or.inl (hf.reads_of hxs))
    · exact Memo.Reads.append.mpr (Or.inr (ih ⟨x, hx, hxs⟩))

/-! ## What the pure parts of the rules raise -/

/-- A source raised by a primitive. -/
def Raised (c : Ctx) (Φ : Frame) (P : Requirement → Prop) (s : Source) : Prop :=
  s.subject = c.subject Φ ∧ P s.requirement

theorem raise_sources {c : Ctx} {Φ : Frame} {r : Requirement} {s : Source}
    (hs : s ∈ (c.raise Φ r).sources) : s = ⟨c.subject Φ, r⟩ := by
  simpa [Ctx.raise, Outcome.sources] using hs

theorem raiseAll_sources {c : Ctx} {Φ : Frame} {rs : List Requirement} {o : Outcome}
    {s : Source} (ho : c.raiseAll Φ rs = some o) (hs : s ∈ o.sources) :
    s.subject = c.subject Φ ∧ s.requirement ∈ rs := by
  unfold Ctx.raiseAll at ho
  obtain ⟨h1, _⟩ := violationOf_sources ho
  rw [h1, Sources.mem_dedup] at hs
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
  exact ⟨rfl, hr⟩

theorem Cause.requirement_isPrimitive (cause : Cause) (op : Op) (vs : List Value) :
    (cause.requirement op vs).IsPrimitive := ⟨cause, op, vs, rfl⟩

theorem Requirement.IsPrimitive.ne_present {r : Requirement} (h : r.IsPrimitive) :
    r ≠ .present := by
  obtain ⟨cause, op, vs, rfl⟩ := h
  cases cause <;> simp [Cause.requirement]

theorem primOut_sources {c : Ctx} {Φ : Frame} {op : Op} {vs : List Value} {o : Outcome}
    {s : Source} (ho : primOut c Φ op vs = some o) (hs : s ∈ o.sources) :
    s.subject = c.subject Φ ∧ s.requirement.IsPrimitive := by
  unfold primOut at ho
  obtain ⟨r, _, hr⟩ := Option.map_eq_some_iff.mp ho
  cases r with
  | ok v => subst hr; simp [Outcome.sources] at hs
  | error cause =>
    subst hr
    simp only at hs
    rw [raise_sources hs]
    exact ⟨rfl, Cause.requirement_isPrimitive cause op vs⟩

theorem foldOut_sources {c : Ctx} {Φ : Frame} {op : Op} {s : Source} :
    ∀ (acc : Value) (vs : List Value) (o : Outcome), foldOut c Φ op acc vs = some o →
      s ∈ o.sources → s.subject = c.subject Φ ∧ s.requirement.IsPrimitive
  | acc, [], o, ho, hs => by
    simp only [foldOut, Option.some.injEq] at ho
    subst ho
    simp [Outcome.sources] at hs
  | acc, v :: vs, o, ho, hs => by
    unfold foldOut at ho
    cases hA : op.apply c.δ [acc, v] with
    | none => simp [hA] at ho
    | some r =>
      cases r with
      | ok r' =>
        simp only [hA] at ho
        exact foldOut_sources r' vs o ho hs
      | error cause =>
        simp only [hA, Option.some.injEq] at ho
        subst ho
        rw [raise_sources hs]
        exact ⟨rfl, Cause.requirement_isPrimitive cause op _⟩

theorem sumOut_sources {c : Ctx} {Φ : Frame} {ty : Elem} {vs : List Value} {o : Outcome}
    {s : Source} (ho : sumOut c Φ ty vs = some o) (hs : s ∈ o.sources) :
    s.subject = c.subject Φ ∧ s.requirement.IsPrimitive := by
  unfold sumOut at ho
  obtain ⟨z, _, hz⟩ := Option.bind_eq_some_iff.mp ho
  exact foldOut_sources z vs o hz hs

theorem productOut_sources {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome} {s : Source}
    (ho : productOut c Φ vs = some o) (hs : s ∈ o.sources) :
    s.subject = c.subject Φ ∧ (s.requirement.IsPrimitive ∨ s.requirement = .listNotEmpty) := by
  cases vs with
  | nil =>
    simp only [productOut, Option.some.injEq] at ho
    subst ho
    rw [raise_sources hs]
    exact ⟨rfl, Or.inr rfl⟩
  | cons v vs =>
    simp only [productOut] at ho
    obtain ⟨h1, h2⟩ := foldOut_sources v vs o ho hs
    exact ⟨h1, Or.inl h2⟩

theorem topOut_sources {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome} {s : Source}
    (ho : topOut c Φ vs = some o) (hs : s ∈ o.sources) :
    s.subject = c.subject Φ ∧ ∃ n, s.requirement = .countWhole n := by
  unfold topOut at ho
  split at ho
  · split_ifs at ho
    · simp only [Option.some.injEq] at ho
      subst ho
      simp [Outcome.sources] at hs
    · simp only [Option.some.injEq] at ho
      subst ho
      rw [raise_sources hs]
      exact ⟨rfl, _, rfl⟩
  · simp at ho

theorem keyedOut_sources {c : Ctx} {Φ : Frame} {index : Bool} {vs : List Value} {o : Outcome}
    {s : Source} (ho : keyedOut c Φ index vs = some o) (hs : s ∈ o.sources) :
    s.subject = c.subject Φ ∧ ((∃ v, s.requirement = .keyContainsValue v) ∨
      (index = true ∧ ∃ k k', s.requirement = .keysDistinct k k')) := by
  unfold keyedOut at ho
  obtain ⟨rows, _, hr⟩ := Option.bind_eq_some_iff.mp ho
  by_cases hc : emptyParts rows ≠ [] ∨ index = true ∧ ¬Distinct rows
  · simp only [hc, ↓reduceIte] at hr
    obtain ⟨h1, h2⟩ := raiseAll_sources hr hs
    refine ⟨h1, ?_⟩
    rcases List.mem_append.mp h2 with h | h
    · obtain ⟨v, _, hv⟩ := List.mem_map.mp h
      exact Or.inl ⟨v, hv.symm⟩
    · by_cases hi : index = true
      · simp only [hi, ↓reduceIte] at h
        obtain ⟨p, _, hp⟩ := List.mem_map.mp h
        exact Or.inr ⟨hi, p.1, p.2, hp.symm⟩
      · simp only [hi] at h
        simp at h
  · simp only [hc, ↓reduceIte] at hr
    split_ifs at hr <;> (simp only [Option.some.injEq] at hr; subst hr; simp [Outcome.sources] at hs)

theorem lookupOut_sources {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome} {s : Source}
    (ho : lookupOut c Φ vs = some o) (hs : s ∈ o.sources) :
    s.subject = c.subject Φ ∧ ∃ vs', s.requirement = .match_ vs' := by
  unfold lookupOut at ho
  split at ho
  · obtain ⟨ks, _, hk⟩ := Option.map_eq_some_iff.mp ho
    subst hk
    split_ifs at hs with h
    · simp [Outcome.sources] at hs
    · rw [raise_sources hs]
      exact ⟨rfl, _, rfl⟩
  · simp at ho

theorem sizeOut_sources_cases {c : Ctx} {Φ : Frame} {m u : Nat} {oe o : Outcome} {s : Source}
    (ho : sizeOut c Φ m u oe = some o) (hs : s ∈ o.sources) :
    s ∈ oe.sources ∨ (s.subject = c.subject Φ ∧ ∃ q, s.requirement = .scalePositive m u q) := by
  cases oe with
  | violation S hS =>
    simp only [sizeOut, Option.some.injEq] at ho
    subst ho
    exact Or.inl hs
  | val v =>
    simp only [sizeOut] at ho
    split at ho
    · rename_i q hq
      split at ho
      · simp only [Option.some.injEq] at ho
        subst ho
        rw [raise_sources hs]
        exact Or.inr ⟨rfl, q, rfl⟩
      · simp only [Option.some.injEq] at ho
        subst ho
        simp [Outcome.sources] at hs
    · simp at ho

theorem unitOut_sources {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {exps : List Int}
    {dim : Dimension} {vs : List Value} {o : Outcome} {s : Source}
    (ho : unitOut c Φ names exps dim vs = some o) (hs : s ∈ o.sources) :
    s.subject = c.subject Φ ∧ s.requirement.IsPrimitive := by
  unfold unitOut at ho
  obtain ⟨qs, _, hq⟩ := Option.bind_eq_some_iff.mp ho
  by_cases hz : qs.length = names.length ∧ ∀ q ∈ qs, 0 < q
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hq
    exact absurd hq (by simp)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hq
  cases hp : unitProduct 1 (qs.zip exps) with
  | ok p =>
    rw [hp] at hq
    simp only [Option.some.injEq] at hq
    subst hq
    simp [Outcome.sources] at hs
  | error cause =>
    rw [hp] at hq
    simp only [Option.some.injEq] at hq
    subst hq
    rw [raise_sources hs]
    exact ⟨rfl, Cause.requirement_isPrimitive _ _ _⟩

theorem suppliedOut_sources {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {n : ℚ}
    {exps : List Int} {dim : Dimension} {vs : List Value} {o : Outcome} {s : Source}
    (ho : suppliedOut c Φ names n exps dim vs = some o) (hs : s ∈ o.sources) :
    s.subject = c.subject Φ ∧ s.requirement.IsPrimitive := by
  unfold suppliedOut at ho
  obtain ⟨qs, _, hq⟩ := Option.bind_eq_some_iff.mp ho
  by_cases hz : qs.length = names.length ∧ ∀ q ∈ qs, 0 < q
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hq
    exact absurd hq (by simp)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hq
  cases hp : suppliedProduct n (qs.zip exps) with
  | ok p =>
    rw [hp] at hq
    simp only [Option.some.injEq] at hq
    subst hq
    simp [Outcome.sources] at hs
  | error cause =>
    rw [hp] at hq
    simp only [Option.some.injEq] at hq
    subst hq
    rw [raise_sources hs]
    exact ⟨rfl, Cause.requirement_isPrimitive _ _ _⟩

end Lemma.Ir
