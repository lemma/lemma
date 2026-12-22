module
public import Specification.Ir.Soundness

/-! Inspect the outer outcome. A Boolean result is possible exactly when
every source is final, including the empty source list of a value. -/

@[expose] public section

namespace Lemma.Ir

theorem Source.isFinal_of_ne {s : Source} (h : s.requirement ≠ .present) : s.IsFinal = true := by
  unfold Source.IsFinal
  cases hr : s.requirement with
  | present => exact (h hr).elim
  | _ => rfl

/-! ## `present` and final sources -/

theorem Outcome.hasPresent_iff_not_allFinal (o : Outcome) : o.HasPresent ↔ ¬ o.AllFinal := by
  unfold Outcome.HasPresent Outcome.AllFinal
  constructor
  · rintro ⟨s, hs, hp⟩ hA
    have := hA s hs
    simp [Source.IsFinal, hp] at this
  · intro h
    push Not at h
    obtain ⟨s, hs, hf⟩ := h
    refine ⟨s, hs, ?_⟩
    by_contra hne
    exact hf (Source.isFinal_of_ne hne)

theorem Outcome.allFinal_of_not_hasPresent {o : Outcome} (h : ¬ o.HasPresent) : o.AllFinal := by
  by_contra hA
  exact h ((Outcome.hasPresent_iff_not_allFinal o).mpr hA)

namespace Outcome

theorem vetoStatus_false {o : Outcome} :
    o.vetoStatus = some false ↔ ∃ v, o = .val v := by
  cases o <;> simp [vetoStatus]

theorem vetoStatus_true {o : Outcome} :
    o.vetoStatus = some true ↔ o.NoValue ∧ o.AllFinal := by
  cases o <;> simp [vetoStatus, NoValue, AllFinal, sources, List.all_eq_true]

theorem vetoStatus_decided (o : Outcome) :
    (∃ b, o.vetoStatus = some b) ↔ o.AllFinal := by
  cases o with
  | val => simp [vetoStatus, AllFinal, sources]
  | violation ss h =>
    simp only [vetoStatus, AllFinal, sources, List.all_eq_true]
    split <;> simp_all

theorem vetoStatus_none {o : Outcome} :
    o.vetoStatus = none ↔ o.HasPresent := by
  rw [o.hasPresent_iff_not_allFinal, ← o.vetoStatus_decided]
  cases o.vetoStatus <;> simp

theorem inspectVeto_bool {o : Outcome} {b : Bool} :
    o.inspectVeto = .val (.bool b) ↔ o.vetoStatus = some b := by
  cases o with
  | val => simp [inspectVeto, vetoStatus]
  | violation ss =>
    by_cases h : ss.all Source.IsFinal = true <;>
      simp only [inspectVeto, vetoStatus, h, ↓reduceIte] <;> simp

theorem inspectVeto_unresolved {o : Outcome} (h : ¬ o.AllFinal) :
    o.inspectVeto = o := by
  unfold inspectVeto
  split
  · exact (h ((vetoStatus_decided o).mp ⟨_, by assumption⟩)).elim
  · rfl

theorem inspectVeto_typed (P : Program) (A : Annotations) (Φ : Frame) (o : Outcome) :
    OutcomeTy P A Φ (.elem .boolean) o.inspectVeto := by
  cases o with
  | val => exact ValTy.scalar (by simp [Value.OfElem])
  | violation =>
    simp only [inspectVeto, vetoStatus]
    split
    · exact ValTy.scalar (by simp [Value.OfElem])
    · exact True.intro

/-- If the comparison consumes a source, its only read was a violation
whose sources were all final. Otherwise every source stays in order. -/
theorem inspectVeto_read {o : Outcome} {s : Source} (read : s ∈ o.sources) :
    o.inspectVeto = o ∨ (o.AllFinal ∧ o.inspectVeto = .val (.bool true)) := by
  by_cases h : o.AllFinal
  · refine .inr ⟨h, inspectVeto_bool.mpr (vetoStatus_true.mpr ⟨?_, h⟩)⟩
    rintro v rfl
    simp [sources] at read
  · exact .inl (inspectVeto_unresolved h)

theorem inspectVeto_allFinal (o : Outcome) : o.inspectVeto.AllFinal ↔ o.AllFinal := by
  by_cases h : o.AllFinal
  · obtain ⟨b, hb⟩ := (vetoStatus_decided o).mpr h
    rw [inspectVeto_bool.mpr hb]
    exact ⟨fun _ => h, fun _ => by simp [AllFinal, sources]⟩
  · rw [inspectVeto_unresolved h]

/-- A second inspection sees a Boolean for either decision. When the
first comparison is unresolved, the second preserves the same operand. -/
theorem inspectVeto_twice (o : Outcome) :
    o.inspectVeto.inspectVeto = .val (.bool false) ↔ o.AllFinal := by
  rw [inspectVeto_bool, vetoStatus_false]
  constructor
  · rintro ⟨v, h⟩
    rw [← inspectVeto_allFinal o, h]
    simp [AllFinal, sources]
  · intro h
    obtain ⟨b, hb⟩ := (vetoStatus_decided o).mpr h
    exact ⟨_, inspectVeto_bool.mpr hb⟩

theorem inspectVeto_result {o : Outcome} {v : Value} (h : o.inspectVeto = .val v) :
    ∃ b, v = .bool b := by
  cases o with
  | val => cases h; exact ⟨_, rfl⟩
  | violation =>
    simp only [inspectVeto, vetoStatus] at h
    split at h <;> cases h
    exact ⟨_, rfl⟩

theorem inspectVeto_hasPresent (o : Outcome) :
    o.inspectVeto.HasPresent ↔ o.HasPresent := by
  rw [hasPresent_iff_not_allFinal, hasPresent_iff_not_allFinal, inspectVeto_allFinal]

end Outcome

namespace InspectsVeto

variable {M M' : Memo} {operand : Place} {reads reads' : List Place} {r r' : Outcome}

/-- Agreement at the single operand determines both the result and all reads. -/
theorem congr (step : InspectsVeto M operand reads r) (same : M' operand = M operand) :
    InspectsVeto M' operand reads r := by
  obtain ⟨eq, o, found, result⟩ := step
  exact ⟨eq, o, same.trans found, result⟩

theorem det (first : InspectsVeto M operand reads r)
    (second : InspectsVeto M operand reads' r') : reads = reads' ∧ r = r' := by
  obtain ⟨rfl, o, found, rfl⟩ := first
  obtain ⟨rfl, o', found', rfl⟩ := second
  exact ⟨rfl, congrArg Outcome.inspectVeto (Option.some.inj (found.symm.trans found'))⟩

/-- This is the exact additional case for final-source propagation.
A mixed outcome cannot discharge even one of its final sources. -/
theorem final_source (step : InspectsVeto M operand reads r)
    {p : Place} (read : p ∈ reads) {o : Outcome} (found : M p = some o)
    {s : Source} (source : s ∈ o.sources) :
    (r = o ∧ s ∈ r.sources) ∨ (o.AllFinal ∧ r = .val (.bool true)) := by
  obtain ⟨rfl, a, stored, rfl⟩ := step
  obtain rfl := List.mem_singleton.mp read
  obtain rfl := Option.some.inj (stored.symm.trans found)
  rcases Outcome.inspectVeto_read source with pass | caught
  · exact .inl ⟨pass, pass.symm ▸ source⟩
  · exact .inr caught

end InspectsVeto

end Lemma.Ir
