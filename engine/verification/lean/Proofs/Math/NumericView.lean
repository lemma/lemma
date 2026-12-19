module
public import Specification.Ir.Soundness

@[expose] public section

namespace Lemma.Ir

theorem ofElem_number {v : Value} : v.OfElem .number ↔ ∃ q, v = .num q ∧ Fits q := by
  cases v <;> simp [Value.OfElem]

theorem ofElem_measure {v : Value} {m : Meas} :
    v.OfElem (.measure m) ↔ ∃ q, v = .amt q m ∧ Fits q := by
  cases v <;> simp [Value.OfElem, eq_comm]

/-- Every dimensional operand is a number that fits, with its dimension. -/
theorem view_of_dim {v : Value} {E : Elem} {d : Dimension} (h : v.OfElem E)
    (hk : E.kind? = some (.dim d)) : ∃ q, view v = some (.num q, d) ∧ Fits q := by
  cases E <;> simp [Elem.kind?] at hk
  case number =>
    subst hk
    obtain ⟨q, rfl, hq⟩ := ofElem_number.mp h
    exact ⟨q, rfl, hq⟩
  case measure m =>
    cases m with
    | ratio => simp at hk
    | dimension d' =>
      simp at hk
      subst hk
      obtain ⟨q, rfl, hq⟩ := ofElem_measure.mp h
      exact ⟨q, rfl, hq⟩

theorem scOf_cmp {E : Elem} {va vb : Value} (hE : E = .number ∨ ∃ m, E = .measure m)
    (ha : va.OfElem E) (hb : vb.OfElem E) :
    ∃ a b, scOf va = some a ∧ scOf vb = some b ∧ ∃ ord, a.cmp b = some ord := by
  rcases hE with rfl | ⟨m, rfl⟩
  · obtain ⟨q, rfl, -⟩ := ofElem_number.mp ha
    obtain ⟨r, rfl, -⟩ := ofElem_number.mp hb
    exact ⟨_, _, rfl, rfl, _, rfl⟩
  · obtain ⟨q, rfl, -⟩ := ofElem_measure.mp ha
    obtain ⟨r, rfl, -⟩ := ofElem_measure.mp hb
    cases m <;> exact ⟨_, _, rfl, rfl, _, rfl⟩

theorem opCmp_isSome {x y : Value} {E : Elem} (hE : E = .number ∨ ∃ m, E = .measure m)
    (hx : x.OfElem E) (hy : y.OfElem E) : (opCmp x y).isSome = true := by
  obtain ⟨a, b, ea, eb, o, eo⟩ := scOf_cmp hE hx hy
  simp [opCmp, ea, eb, eo]

/-- The measure that the values of an element type can be amounts of, if there is one. -/
def RangeOf.meas? : RangeOf → Option Meas
  | .number => some (.dimension 0)
  | .measure m => some m

def Elem.meas? : Elem → Option Meas
  | .number => some (.dimension 0)
  | .measure m => some m
  | .range r => r.meas?
  | _ => none

theorem RangeOf.elem_meas? (r : RangeOf) : r.elem.meas? = r.meas? := by
  cases r <;> rfl

theorem Value.OfElem.scalarMeasures {v : Value} {E : Elem} (h : v.OfElem E) :
    ∀ m ∈ v.scalarMeasures, E.meas? = some m := by
  intro m hm
  cases v with
  | amt q n =>
    cases E <;> simp only [Value.OfElem] at h
    simpa [Value.scalarMeasures, Elem.meas?, h.1, eq_comm] using hm
  | _ => simp [Value.scalarMeasures] at hm

theorem Value.OfElem.measures {v : Value} {E : Elem} (h : v.OfElem E) :
    ∀ m ∈ v.measures, E.meas? = some m := by
  cases v with
  | range lo hi =>
    cases E <;> simp only [Value.OfElem] at h
    case range r =>
      intro m hm
      show r.meas? = some m
      rw [← r.elem_meas?]
      rcases List.mem_append.mp hm with hl | hr
      · exact h.1.scalarMeasures m hl
      · exact h.2.1.scalarMeasures m hr
  | _ => exact h.scalarMeasures

theorem OutcomeTy.measures {P : Program} {A : Annotations} {Φ : Frame} {E : Elem}
    {o : Outcome} (h : OutcomeTy P A Φ (.elem E) o) : ∀ m ∈ o.measures, E.meas? = some m := by
  intro m hm
  cases o with
  | violation S hS => simp [Outcome.measures] at hm
  | val v =>
    simp only [OutcomeTy] at h
    cases h with
    | scalar h => exact h.measures m hm
    | inst => simp [Outcome.measures, Value.measures, Value.scalarMeasures] at hm
    | row => simp [Outcome.measures, Value.measures, Value.scalarMeasures] at hm

theorem OutcomeTy.list_measures {P : Program} {A : Annotations} {Φ : Frame} {E : Elem}
    {o : Outcome} (h : OutcomeTy P A Φ (.list E) o) : o.measures = [] := by
  cases o with
  | violation S hS => rfl
  | val v =>
    simp only [OutcomeTy] at h
    cases h <;> rfl

theorem KeyPartOk.measures {v : Value} {kp : KeyPart} (h : KeyPartOk v kp) :
    ∀ m ∈ v.measures, kp.elem.meas? = some m := by
  intro m hm
  cases kp with
  | plain h' => exact Value.OfElem.measures h m hm
  | range h' =>
    cases h' with
    | boolean => exact h.elim
    | text => exact h.elim
    | number => exact Value.OfElem.measures h m hm
    | measure m' =>
      have := Value.OfElem.measures h m hm
      simpa [Elem.meas?, RangeOf.meas?, KeyPart.elem, Part.elem] using this

end Lemma.Ir
