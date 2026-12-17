module
public import Specification.Ir.Soundness

@[expose] public section

namespace Lemma.Ir

theorem ofElem_number {v : Value} : v.OfElem .number ↔
    (∃ q, v = .num q ∧ Fits q) ∨ ∃ x, v = .radical x 0 ∧ x.within := by
  cases v <;> simp [Value.OfElem]

theorem ofElem_measure {v : Value} {m : Meas} :
    v.OfElem (.measure m) ↔ (∃ q, v = .amt q m ∧ Fits q) ∨
      ∃ x d, m = .dimension d ∧ v = .radical x d ∧ x.within := by
  cases m <;> cases v <;> simp [Value.OfElem, eq_comm]

theorem ofElem_ratio {v : Value} :
    v.OfElem (.measure .ratio) ↔ ∃ q, v = .amt q .ratio ∧ Fits q := by
  simp [ofElem_measure]

/-- Every dimensional operand retains its exact scalar representation. -/
theorem view_of_dim {v : Value} {E : Elem} {d : Dimension} (h : v.OfElem E)
    (hk : E.kind? = some (.dim d)) :
    (∃ q, view v = some (.num q, d) ∧ Fits q) ∨
    (∃ x, view v = some (.radical x, d) ∧ x.within) := by
  cases E <;> simp [Elem.kind?] at hk
  case number =>
    subst hk
    rcases ofElem_number.mp h with ⟨q,rfl,hq⟩ | ⟨x,rfl,hx⟩
    · exact .inl ⟨q,rfl,hq⟩
    · exact .inr ⟨x,rfl,hx⟩
  case measure m =>
    cases m with
    | ratio => simp at hk
    | dimension d' =>
      simp at hk
      subst hk
      rcases ofElem_measure.mp h with ⟨q,rfl,hq⟩ | ⟨x,e,he,rfl,hx⟩
      · exact .inl ⟨q,rfl,hq⟩
      · cases he
        exact .inr ⟨x,rfl,hx⟩

theorem scOf_cmp {E : Elem} {va vb : Value} (hE : E = .number ∨ ∃ m, E = .measure m)
    (ha : va.OfElem E) (hb : vb.OfElem E) :
    ∃ a b, scOf va = some a ∧ scOf vb = some b ∧ ∃ ord, a.cmp b = some ord := by
  rcases hE with rfl | ⟨m, rfl⟩
  · rcases ofElem_number.mp ha with ⟨q,rfl,-⟩ | ⟨x,rfl,-⟩ <;>
      rcases ofElem_number.mp hb with ⟨r,rfl,-⟩ | ⟨y,rfl,-⟩ <;>
      simp [scOf,view,Sc.cmp]
  · cases m with
    | ratio =>
      obtain ⟨x,rfl,-⟩ := ofElem_ratio.mp ha
      obtain ⟨y,rfl,-⟩ := ofElem_ratio.mp hb
      exact ⟨.ratio x,.ratio y,rfl,rfl,_,rfl⟩
    | dimension d =>
      rcases ofElem_measure.mp ha with ⟨q,rfl,-⟩ | ⟨x,e,he,rfl,-⟩ <;>
        rcases ofElem_measure.mp hb with ⟨r,rfl,-⟩ | ⟨y,f,hf,rfl,-⟩ <;>
        simp [scOf,view,Sc.cmp]

theorem opCmp_isSome {x y : Value} {E : Elem} (hE : E = .number ∨ ∃ m, E = .measure m)
    (hx : x.OfElem E) (hy : y.OfElem E) : (opCmp x y).isSome = true := by
  obtain ⟨a,b,ea,eb,o,eo⟩ := scOf_cmp hE hx hy
  simp [opCmp,ea,eb,eo]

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
  | radical x d =>
    simp only [Value.scalarMeasures, List.mem_singleton] at hm
    subst m
    cases E with
    | number => rw [show d = 0 from h.1]; rfl
    | measure n =>
      cases n with
      | ratio => exact h.elim
      | dimension e => rw [show d = e from h.1]; rfl
    | _ => exact h.elim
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

theorem OutcomeTyFor.measures {mode : LengthMode} {P : Program} {A : Annotations} {Φ : Frame} {E : Elem} {n : Nat}
    {o : Outcome} (h : OutcomeTyFor mode P A Φ (.elem E) n o) : ∀ m ∈ o.measures, E.meas? = some m := by
  intro m hm
  cases o with
  | violation S hS => simp [Outcome.measures] at hm
  | val v =>
    simp only [OutcomeTyFor] at h
    cases h with
    | scalar h => exact h.measures m hm
    | inst => simp [Outcome.measures, Value.measures, Value.scalarMeasures] at hm
    | row => simp [Outcome.measures, Value.measures, Value.scalarMeasures] at hm

theorem OutcomeTyFor.list_measures {mode : LengthMode} {P : Program} {A : Annotations} {Φ : Frame} {E : Elem} {n : Nat}
    {o : Outcome} (h : OutcomeTyFor mode P A Φ (.list E) n o) : o.measures = [] := by
  cases o with
  | violation S hS => rfl
  | val v =>
    simp only [OutcomeTyFor] at h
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
