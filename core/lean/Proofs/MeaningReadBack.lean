import Proofs.MeaningLimits

/-! Reading back request values (`CORE.md` 3.3, 7.8): a number that a request writes in a unit is
the number that its value reads as in that unit. None of this rests on soundness. -/

namespace Lemma.Meaning

namespace MeaningReadBack

open MeaningScales MeaningTypes

variable {P : Program} {S : Signature} {σ : Request}

/-- A measure that a number times the scale of a unit makes reads as that number in the unit. -/
theorem reads_as {F u : Nat} {W : List (Nat × Thunk)} {X : MeasureOf} {n s : ℚ} (hpos : 0 < s)
    (hs : IsScale P σ F u W s) : ReadsAs P σ F u (.measure (n * s) X W) n := by
  intro Φ e w he hm
  obtain ⟨q, Y, W', s', he', hs', rfl⟩ := magnitude_value hm
  cases he.unique he'
  rw [scale_unique hs' hs, mul_div_cancel_right₀ n (ne_of_gt hpos)]

/-- A number in a unit that has a value, where its scale is that of the unit, reads as itself. -/
theorem magnitude_reads {offset : Int} {F u : Nat} {W : List (Nat × Thunk)}
    {scale : Nat → Except Cause ℚ} {n : ℚ} {v : Value}
    (h : itemOut offset F W scale (.magnitude n u) = .value v)
    (hs : ∃ s, scale u = .ok s ∧ 0 < s ∧ IsScale P σ F u W s) : ReadsAs P σ F u v n := by
  rw [itemOut] at h
  obtain ⟨s, e, h⟩ := on_scale h
  obtain ⟨hpos, rfl⟩ := in_unit h
  obtain ⟨t, et, -, ht⟩ := hs
  cases e.symm.trans et
  exact reads_as hpos ht

/-- A request value that is no list reads back, where every scale is that of its unit. -/
theorem item_reads {offset : Int} {F : Nat} {W : List (Nat × Thunk)}
    {scale : Nat → Except Cause ℚ} (item : GivenItem) {v : Value}
    (h : itemOut offset F W scale item = .value v)
    (hs : ∀ u ∈ item.units, ∃ s, scale u = .ok s ∧ 0 < s ∧ IsScale P σ F u W s) :
    ItemReadsBack P σ F item v := by
  unfold ItemReadsBack
  split
  · exact magnitude_reads h (hs _ List.mem_cons_self)
  · rename_i n u m t
    rw [itemOut] at h
    obtain ⟨⟨a, ha⟩, b, hb⟩ := range_values h
    have first := magnitude_reads ha (hs u (List.mem_append_left _ List.mem_cons_self))
    have second := magnitude_reads hb (hs t (List.mem_append_right _ List.mem_cons_self))
    rw [ha, hb] at h
    change ranged a b = .value v at h
    unfold ranged at h
    split at h
    · cases h
    · cases h
      exact ⟨b, a, rfl, .inr ⟨second, first⟩⟩
    · cases h
      exact ⟨a, b, rfl, .inl ⟨first, second⟩⟩
  · trivial

/-- The elements of a list of request values read back, where every scale is that of its unit. -/
theorem items_read {offset : Int} {F : Nat} {W : List (Nat × Thunk)}
    {scale : Nat → Except Cause ℚ} : ∀ (items : List GivenItem) (values : List Value),
    items.map (itemOut offset F W scale) = values.map .value →
    (∀ item ∈ items, ∀ u ∈ item.units,
      ∃ s, scale u = .ok s ∧ 0 < s ∧ IsScale P σ F u W s) →
    List.Forall₂ (ItemReadsBack P σ F) items values
  | [], values, h, _ => by
    cases values with
    | nil => exact .nil
    | cons _ _ => cases h
  | item :: items, values, h, hs => by
    cases values with
    | nil => cases h
    | cons v values =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at h
      exact .cons (item_reads item h.1 (hs item List.mem_cons_self))
        (items_read items values h.2 fun i hi => hs i (List.mem_cons_of_mem _ hi))

end MeaningReadBack

open MeaningReadBack MeaningScales MeaningTypes in
/-- 8, f, for a request: a number that it writes in a unit reads back from its value. -/
theorem read_back_given {P : Program} {σ : Request} : ReadBackGiven P σ := by
  intro i D x p g F ω v hD hp _ hg hm h
  obtain ⟨scale, hf, hs⟩ := given_value hD hp hg hm h
  constructor
  · rintro item rfl
    exact item_reads item (Option.some.inj hf) hs
  · rintro items rfl
    obtain ⟨values, e, rfl⟩ := listOf_value (Option.some.inj hf)
    exact ⟨values, rfl, items_read items values e fun item hi u hu =>
      hs u (List.mem_flatMap.mpr ⟨item, hi, hu⟩)⟩

end Lemma.Meaning
