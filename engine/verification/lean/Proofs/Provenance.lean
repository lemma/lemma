module
public import Proofs.FinalIsFinal

/-! Theorem 4, provenance, the sources of the operators: a source of the outcome of
a strict operator, of a junction, or of the violation of operands is a source of an operand; the
operators never invent one. -/

@[expose] public section

namespace Lemma.Ir

theorem Memo.Reads.mono {M : Memo} {a b : List Place} {s : Source} (h : M.Reads a s)
    (hab : ∀ x ∈ a, x ∈ b) : M.Reads b s :=
  let ⟨r, hr, o, ho, hs⟩ := h
  ⟨r, hab r hr, o, ho, hs⟩

theorem Outcome.combined_sub {os : List Outcome} {o : Outcome} {s : Source}
    (ho : Outcome.combined os = some o) (hs : s ∈ o.sources) : OutcomesHave os s := by
  unfold Outcome.combined at ho
  obtain ⟨h1, _⟩ := violationOf_sources ho
  rw [h1] at hs
  exact OutcomesHave.mem_flatMap.mpr (Sources.mem_dedup.mp hs)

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
    exact Or.inl (Outcome.combined_sub ho hs)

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
      exact Outcome.combined_sub ho hs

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

end Lemma.Ir
