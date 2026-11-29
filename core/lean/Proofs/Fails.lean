module
public import Proofs.Provenance

/-! Theorem 4, provenance (`CORE.md` 12), what the pure parts of the rules raise: a source of the
outcome of a function on values is of a requirement that fails on those values, with the subject of
the place. -/

@[expose] public section

namespace Lemma.Ir

theorem mapM_value_eq {os : List Outcome} {vs : List Value} (h : os.mapM Outcome.value? = some vs) :
    os = vs.map Outcome.val := by
  induction os generalizing vs with
  | nil => simp at h; subst h; rfl
  | cons o os ih =>
    cases o with
    | violation S hS => simp [Outcome.value?] at h
    | val v =>
      simp only [List.mapM_cons, Outcome.value?, Option.bind_eq_bind, Option.bind_some] at h
      obtain ⟨vs', hvs, hh⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.pure_def, Option.some.injEq] at hh
      subst hh
      simp [ih hvs]

/-- A source of a strict operator is a source of an operand, or of what the operation gives on the
values of the operands, which are all of them. -/
theorem strict_sub' {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    {s : Source} {P : List Value → Prop} (ho : strict os f = some o) (hs : s ∈ o.sources)
    (hf : ∀ vs o', f vs = some o' → s ∈ o'.sources → P vs) :
    OutcomesHave os s ∨ ∃ vs, os = vs.map Outcome.val ∧ P vs := by
  unfold strict at ho
  by_cases hall : os.all Outcome.IsVal = true
  · simp only [hall, ↓reduceIte] at ho
    obtain ⟨vs, hvs, hv⟩ := Option.bind_eq_some_iff.mp ho
    exact Or.inr ⟨vs, mapM_value_eq hvs, hf vs o hv hs⟩
  · simp only [hall] at ho
    exact Or.inl (Outcome.needed_sub ho hs)

theorem primOut_fails {c : Ctx} {Φ : Frame} {op : Op} {vs : List Value} {o : Outcome}
    {s : Source} (ho : primOut c Φ op vs = some o) (hs : s ∈ o.sources) :
    ∃ cause, op.apply c.δ vs = some (.error cause) ∧
      s = ⟨c.subject Φ, cause.requirement op vs⟩ := by
  unfold primOut at ho
  obtain ⟨r, hr, hro⟩ := Option.map_eq_some_iff.mp ho
  cases r with
  | ok v => subst hro; simp [Outcome.sources] at hs
  | error cause =>
    subst hro
    simp only at hs
    exact ⟨cause, hr, raise_sources hs⟩

theorem foldOut_fails {c : Ctx} {Φ : Frame} {op : Op} {s : Source} :
    ∀ (acc : Value) (vs : List Value) (o : Outcome), foldOut c Φ op acc vs = some o →
      s ∈ o.sources → ∃ r, FoldFails c.δ op acc vs r ∧ s = ⟨c.subject Φ, r⟩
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
        obtain ⟨q, hq, hsq⟩ := foldOut_fails r' vs o ho hs
        exact ⟨q, FoldFails.next hA hq, hsq⟩
      | error cause =>
        simp only [hA, Option.some.injEq] at ho
        subst ho
        exact ⟨_, FoldFails.stop hA, raise_sources hs⟩

theorem sumOut_fails {c : Ctx} {Φ : Frame} {ty : Elem} {vs : List Value} {o : Outcome}
    {s : Source} (ho : sumOut c Φ ty vs = some o) (hs : s ∈ o.sources) :
    ∃ z r, zeroOf ty = some z ∧ FoldFails c.δ .add z vs r ∧ s = ⟨c.subject Φ, r⟩ := by
  unfold sumOut at ho
  obtain ⟨z, hz, hf⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨r, h1, h2⟩ := foldOut_fails z vs o hf hs
  exact ⟨z, r, hz, h1, h2⟩

theorem productOut_fails {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome} {s : Source}
    (ho : productOut c Φ vs = some o) (hs : s ∈ o.sources) :
    (vs = [] ∧ s = ⟨c.subject Φ, .listNotEmpty⟩) ∨
      ∃ v vs' r, vs = v :: vs' ∧ FoldFails c.δ .mul v vs' r ∧ s = ⟨c.subject Φ, r⟩ := by
  cases vs with
  | nil =>
    simp only [productOut, Option.some.injEq] at ho
    subst ho
    exact Or.inl ⟨rfl, raise_sources hs⟩
  | cons v vs =>
    simp only [productOut] at ho
    obtain ⟨r, h1, h2⟩ := foldOut_fails v vs o ho hs
    exact Or.inr ⟨v, vs, r, rfl, h1, h2⟩

theorem topOut_fails {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome} {s : Source}
    (ho : topOut c Φ vs = some o) (hs : s ∈ o.sources) :
    ∃ l ts q, vs = [l, .num q] ∧ l.asList? = some ts ∧ ¬ (∃ k : ℕ, (k : ℚ) = q) ∧
      s = ⟨c.subject Φ, .countWhole (.num q)⟩ := by
  unfold topOut at ho
  split at ho
  · rename_i l q
    simp only [Option.map_eq_some_iff] at ho
    obtain ⟨ts, hts, ho⟩ := ho
    split_ifs at ho with hq
    · subst ho
      simp [Outcome.sources] at hs
    · subst ho
      exact ⟨l, ts, q, rfl, hts, hq, raise_sources hs⟩
  · simp at ho

theorem lookupOut_fails {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome} {s : Source}
    (ho : lookupOut c Φ vs = some o) (hs : s ∈ o.sources) :
    ∃ rows vs' sc, vs = .keyed rows :: vs' ∧ vs'.mapM scOf = some sc ∧
      ¬ (∃ r0 key, (r0, key) ∈ rows ∧ List.Forall₂ partMatches key sc) ∧
      s = ⟨c.subject Φ, .match_ vs'⟩ := by
  unfold lookupOut at ho
  split at ho
  · rename_i rows vs'
    obtain ⟨ks, hk, hko⟩ := Option.map_eq_some_iff.mp ho
    subst hko
    split_ifs at hs with h
    · simp [Outcome.sources] at hs
    · refine ⟨rows, vs', ks, rfl, hk, ?_, raise_sources hs⟩
      intro ⟨r0, key, h1, h2⟩
      exact h ⟨r0, key, h1, h2⟩
  · simp at ho


theorem mem_conflictPairs {rows : List (Instance × List Value)} {p : List Value × List Value}
    (h : p ∈ conflictPairs rows) :
    ∃ r0 ∈ rows, ∃ r1 ∈ rows, p.1 = r0.2 ∧ p.2 = r1.2 ∧ Conflict p.1 p.2 := by
  induction rows with
  | nil => simp [conflictPairs] at h
  | cons r rest ih =>
    simp only [conflictPairs, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
    rcases h with ⟨x, ⟨hx, hc⟩, rfl⟩ | h
    · exact ⟨r, List.mem_cons_self .., x, List.mem_cons_of_mem _ hx, rfl, rfl, hc⟩
    · obtain ⟨r0, h0, r1, h1, e0, e1, hc⟩ := ih h
      exact ⟨r0, List.mem_cons_of_mem _ h0, r1, List.mem_cons_of_mem _ h1, e0, e1, hc⟩

theorem keyedOut_fails {c : Ctx} {Φ : Frame} {index : Bool} {vs : List Value} {o : Outcome}
    {s : Source} (ho : keyedOut c Φ index vs = some o) (hs : s ∈ o.sources) :
    s.subject = c.subject Φ ∧ KeyedFails c index vs s.requirement := by
  unfold keyedOut at ho
  obtain ⟨rows, hrows, hr⟩ := Option.bind_eq_some_iff.mp ho
  by_cases hc : emptyParts rows ≠ [] ∨ index = true ∧ ¬Distinct rows
  · simp only [hc, ↓reduceIte] at hr
    obtain ⟨h1, h2⟩ := raiseAll_sources hr hs
    refine ⟨h1, rows, hrows, ?_⟩
    rcases List.mem_append.mp h2 with h | h
    · obtain ⟨v, hv, hve⟩ := List.mem_map.mp h
      left
      refine ⟨v, hve.symm, ?_⟩
      unfold emptyParts at hv
      obtain ⟨hv1, hv2⟩ := List.mem_filter.mp hv
      obtain ⟨r0, hr0, hvr⟩ := List.mem_flatMap.mp hv1
      exact ⟨r0, hr0, hvr, by simpa using hv2⟩
    · by_cases hi : index = true
      · simp only [hi, ↓reduceIte] at h
        obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h
        obtain ⟨r0, h0, r1, h1', e0, e1, hcf⟩ := mem_conflictPairs hp
        right
        exact ⟨hi, p.1, p.2, hpe.symm, r0, h0, r1, h1', e0, e1, hcf⟩
      · simp only [hi] at h
        simp at h
  · simp only [hc, ↓reduceIte] at hr
    split_ifs at hr <;> (simp only [Option.some.injEq] at hr; subst hr; simp [Outcome.sources] at hs)

theorem sizeOut_fails {c : Ctx} {Φ : Frame} {m u : Nat} {oe o : Outcome} {s : Source}
    (ho : sizeOut c Φ m u oe = some o) (hs : s ∈ o.sources) :
    s ∈ oe.sources ∨ ∃ v q, oe = .val v ∧ numOf v = some q ∧ q ≤ 0 ∧
      s = ⟨c.subject Φ, .scalePositive m u q⟩ := by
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
      · rename_i hle
        simp only [Option.some.injEq] at ho
        subst ho
        exact Or.inr ⟨v, q, rfl, hq, hle, raise_sources hs⟩
      · simp only [Option.some.injEq] at ho
        subst ho
        simp [Outcome.sources] at hs
    · simp at ho

theorem unitOut_fails {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {exps : List Int}
    {dim : Dimension} {vs : List Value} {o : Outcome} {s : Source}
    (ho : unitOut c Φ names exps dim vs = some o) (hs : s ∈ o.sources) :
    ∃ qs e, vs.mapM numOf = some qs ∧ qs.length = names.length ∧ (∀ q ∈ qs, 0 < q) ∧
      unitProduct 1 (qs.zip exps) = .error e ∧
      s = ⟨c.subject Φ, e.2.requirement e.1 vs⟩ := by
  unfold unitOut at ho
  obtain ⟨qs, hq, hh⟩ := Option.bind_eq_some_iff.mp ho
  by_cases hz : qs.length = names.length ∧ ∀ q ∈ qs, 0 < q
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hh
    exact absurd hh (by simp)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hh
  cases hp : unitProduct 1 (qs.zip exps) with
  | ok p =>
    rw [hp] at hh
    simp only [Option.some.injEq] at hh
    subst hh
    simp [Outcome.sources] at hs
  | error e =>
    rw [hp] at hh
    simp only [Option.some.injEq] at hh
    subst hh
    exact ⟨qs, e, hq, hz.1, hz.2, hp, raise_sources hs⟩

theorem suppliedOut_fails {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {n : ℚ}
    {exps : List Int} {dim : Dimension} {vs : List Value} {o : Outcome} {s : Source}
    (ho : suppliedOut c Φ names n exps dim vs = some o) (hs : s ∈ o.sources) :
    ∃ qs e, vs.mapM numOf = some qs ∧ qs.length = names.length ∧ (∀ q ∈ qs, 0 < q) ∧
      suppliedProduct n (qs.zip exps) = .error e ∧
      s = ⟨c.subject Φ, e.2.requirement e.1 vs⟩ := by
  unfold suppliedOut at ho
  obtain ⟨qs, hq, hh⟩ := Option.bind_eq_some_iff.mp ho
  by_cases hz : qs.length = names.length ∧ ∀ q ∈ qs, 0 < q
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hh
    exact absurd hh (by simp)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hh
  cases hp : suppliedProduct n (qs.zip exps) with
  | ok p =>
    rw [hp] at hh
    simp only [Option.some.injEq] at hh
    subst hh
    simp [Outcome.sources] at hs
  | error e =>
    rw [hp] at hh
    simp only [Option.some.injEq] at hh
    subst hh
    exact ⟨qs, e, hq, hz.1, hz.2, hp, raise_sources hs⟩

end Lemma.Ir
