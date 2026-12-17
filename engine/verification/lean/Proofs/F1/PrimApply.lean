module
public import Proofs.Math.NumericView
public import Proofs.Primitives.Apply
public import Proofs.Steps.PureHas
public import Proofs.F1.Operands

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.F1

open Lemma.Ir

/-- The two operands of a binary primitive can be merged in one vector. -/
def DimensionRoom (x : Value) : Prop :=
  ∀ o, OperandOf x o → 2 * o.dimension.val.length < Usize.max

theorem dimensionRoom_of_names (h : 2 * nameLimit < Usize.max) (x : Value) : DimensionRoom x := by
  rintro o ⟨p, -, -, -, hl, -⟩
  omega

/-- The operands of a concrete step were read from actual heap cells. -/
theorem dimensionRoom_of_values {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {vs : Slice Usize} {xs : List Value} (room : HeapStepRoom heap)
    (values : ValuesRep nodes heap vs xs) : ∀ x ∈ xs, DimensionRoom x := by
  intro x hx
  rcases room with wide | ⟨-, -, -, fit⟩
  · exact dimensionRoom_of_names (by unfold HeapRoom at wide; unfold nameLimit; omega) x
  have existsRep : ∃ i, ValueRep nodes heap i x := by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    unfold ValuesRep at values
    exact ⟨_, (List.forall₂_iff_get.mp values).2 j (by rw [values.length_eq]; exact hj) hj⟩
  obtain ⟨i, rep⟩ := existsRep
  rintro o ⟨p, view, valid, rfl, -⟩
  have word : 2 ^ 30 ≤ Usize.max := by scalar_tac
  have empty : o.view.2 = 0 → 2 * o.dimension.val.length < Usize.max := by
    intro h
    have hz := (dimOf_eq_zero_iff valid.2.1).mp h
    rw [hz, List.length_nil]
    omega
  have measured {dv : eval.heap.Span} {d : Dimension}
      (hm : CellMeasRep heap (.Dimension dv) (.dimension d))
      (eqDim : o.view.2 = d) : 2 * o.dimension.val.length < Usize.max := by
    obtain ⟨hsp, hd⟩ : SpanIn heap.dims.val dv ∧ DimListRep (spanOf heap.dims.val dv) d := hm
    obtain ⟨hsh, _, rfl⟩ := Tt_dimRep_iff.mp hd
    have eq : o.dimension.val = spanOf heap.dims.val dv :=
      dimOf_inj valid.2.1 hsh eqDim
    rw [eq, HeapSpec.spanOf_length hsp]
    obtain ⟨chunk, hc, hl⟩ := hsp
    have := fit chunk (List.mem_of_getElem? hc)
    omega
  cases rep with
  | @amt _ x r m q n h hr0 hv hq hm =>
    cases m with
    | Ratio =>
      cases n with
      | ratio =>
        simp only [Ir.view, Option.some.injEq] at view
        exact empty (by rw [← view])
      | dimension d => simp [CellMeasRep] at hm
    | Dimension dv =>
      cases n with
      | ratio => simp [CellMeasRep] at hm
      | dimension d =>
        exact measured hm (congrArg Prod.snd (Option.some.inj view).symm)
  | radical _ hm _ _ _ _ | pair _ hm _ _ _ _ _ _ _ _ =>
    exact measured hm (congrArg Prod.snd (Option.some.inj view).symm)
  | bool | num | text =>
    simp only [Ir.view, Option.some.injEq] at view
    exact empty (by rw [← view])
  | _ => simp [Ir.view] at view

/-- Each nonzero exponent of a typed numeric operand names a declared measure.
This bound applies even when the names themselves occupy a full machine word. -/
theorem dimensionLength_of_plan {P : Program} (small : P.measures.length ≤ largest) {T : Elem}
    (ty : T = .number ∨ ∃ m, T = .measure m ∧ m.WF P) {x : Value} (hx : x.OfElem T)
    {o : primitives.Operand} (op : OperandOf x o) : o.dimension.val.length ≤ largest := by
  obtain ⟨p, view, valid, rfl, -⟩ := op
  have bound : ∀ i ∈ o.dimension.val, i.1.val < P.measures.length := by
    intro i hi
    have nonzero : o.view.2 i.1.val ≠ 0 := by
      change dimOf o.dimension.val i.1.val ≠ 0
      rw [dimOf_mem valid.2.1 hi]
      exact valid.2.1.2 i hi
    rcases ty with rfl | ⟨m, rfl, wf⟩
    · rcases ofElem_number.mp hx with ⟨q,rfl,-⟩ | ⟨x,rfl,-⟩ <;>
        simp only [Ir.view, Option.some.injEq] at view <;> simp [← view] at nonzero
    · cases m with
      | ratio =>
        obtain ⟨q,rfl,-⟩ := ofElem_ratio.mp hx
        simp only [Ir.view, Option.some.injEq] at view
        simp [← view] at nonzero
      | dimension d =>
        have hd : o.view.2 = d := by
          rcases view_of_dim hx (d := d) rfl with ⟨q,hv,-⟩ | ⟨x,hv,-⟩ <;>
            exact congrArg Prod.snd (Option.some.inj (view.symm.trans hv))
        rw [hd] at nonzero
        exact List.getElem?_eq_some_iff.mp (wf.2 _ (Finsupp.mem_support_iff.mpr nonzero)).1 |>.choose
  have count := HeapSpec.pairwise_lt_length_le (n := P.measures.length)
    (l := o.dimension.val.map (·.1.val)) (List.pairwise_map.mpr valid.2.1.1) (by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      exact bound i hi)
  rw [List.length_map] at count
  exact count.trans small

theorem dimensionRoom_of_plan {P : Program} (small : P.measures.length ≤ largest) {T : Elem}
    (ty : T = .number ∨ ∃ m, T = .measure m ∧ m.WF P) :
    ∀ x : Value, x.OfElem T → DimensionRoom x := by
  intro x hx o op
  have count := dimensionLength_of_plan small ty hx op
  have word : 2 ^ 32 - 1 ≤ Usize.max := by
    rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max_eq, U64.max_eq]
  unfold largest at count
  omega

end Lemma.Link.F1
