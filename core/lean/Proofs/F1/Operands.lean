module
public import Proofs.Steps.GivenCells
public import Proofs.Steps.PureHas
public import Proofs.Steps.ListsCells
public import Proofs.Steps.PureIntern
public import Proofs.F1.Support
public import Proofs.Steps.ListsFrame
public import Proofs.Steps.KeyedBasics
public import Proofs.Primitives.Apply
public import Proofs.Plan.TypesDim1

/-! Package F1: what a primitive reads of a value of the heap (`operand_of`) and the value it
makes of an operand (`value_of_operand`), and the dimensions of the operands. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.F1

open Lemma.Ir

/-- A strictly increasing list below `n` has at most `n` elements. -/
theorem pairwise_lt_length_le {l : List Nat} {n : Nat} (h : l.Pairwise (· < ·))
    (hl : ∀ a ∈ l, a < n) : l.length ≤ n := by
  have hnd : l.Nodup := h.imp (fun {a b} hab hba => by rw [hba] at hab; exact lt_irrefl _ hab)
  have hsub : l.toFinset ⊆ Finset.range n := by
    intro a ha
    simpa using hl a (List.mem_toFinset.mp ha)
  have := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hnd, Finset.card_range] at this

/-- The length of a dimension of the heap. -/
theorem dimListRep_length {v : List (Usize × I64)} {d : Dimension} (h : DimListRep v d) :
    v.length ≤ nameLimit := by
  have h1 := pairwise_lt_length_le (n := nameLimit) h.1 (by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact (h.2.1 p hp).1)
  simpa using h1

/-- A dimension of the heap that is bounded has every exponent of its list within the bound. -/
theorem dimBound_of_rep {v : List (Usize × I64)} {d : Dimension} (h : DimListRep v d)
    (hb : ∀ m, (d m).natAbs ≤ 2 ^ 40) : DimBound v := by
  obtain ⟨hsh, _, rfl⟩ := Tt_dimRep_iff.mp h
  intro p hp
  have := hb p.1.val
  rwa [dimOf_mem hsh hp] at this

/-- The operand that a primitive reads of a value: of the view of the value, with a dimension that is
shaped, of measures below the limit of names, and bounded when the value is. -/
def OperandOf (x : Value) (o : primitives.Operand) : Prop :=
  ∃ p, Ir.view x = some p ∧ primitives.Operand.Ok o ∧ o.view = p ∧
    o.dimension.val.length ≤ nameLimit ∧ (∀ q ∈ o.dimension.val, q.1.val < nameLimit) ∧
    (x.DimBounded → DimBound o.dimension.val)

/-- What a primitive reads of the value of a cell. -/
theorem operand_of_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} {v : Usize}
    {x : Value} (hv : ValueRep nodes heap v.val x) :
    eval.cells.operand_of heap v ⦃ r =>
      match Ir.view x with
      | none => r = none
      | some _ => ∃ o, r = some o ∧ OperandOf x o ⦄ := by
  unfold eval.cells.operand_of
  cases hv with
  | bool h =>
    rw [given_index_cell heap v _ h]
    simp [Ir.view, OperandOf, primitives.Operand.Ok, primitives.Sc.Valid, primitives.Sc.IsNum,
      DimShape, DimBound, alloc.vec.Vec.new, primitives.Operand.view, primitives.Sc.toIr, dimOf]
  | num h hr0 hv hq =>
    rw [given_index_cell heap v _ h]
    step with rational_spec heap hr0 as ⟨r, hr⟩
    subst hr
    simp [Ir.view, OperandOf, primitives.Operand.Ok, primitives.Sc.Valid, primitives.Sc.IsNum, DimShape,
      DimBound, alloc.vec.Vec.new, primitives.Operand.view, primitives.Sc.toIr, dimOf, hv, hq]
  | @amt _ x r m q n h hr0 hv hq hm =>
    rw [given_index_cell heap v _ h]
    cases m with
    | Ratio =>
      cases n with
      | ratio =>
        step with rational_spec heap hr0 as ⟨r', hr'⟩
        subst hr'
        simp [Ir.view, OperandOf, primitives.Operand.Ok, primitives.Sc.Valid, primitives.Sc.IsNum, DimShape,
          DimBound, alloc.vec.Vec.new, primitives.Operand.view, primitives.Sc.toIr, dimOf, hv, hq]
      | dimension d => simp [CellMeasRep] at hm
    | Dimension dv =>
      cases n with
      | ratio => simp [CellMeasRep] at hm
      | dimension d =>
        obtain ⟨hsp, hd⟩ : SpanIn heap.dims.val dv ∧ DimListRep (spanOf heap.dims.val dv) d := hm
        obtain ⟨hsh, hlt, rfl⟩ := Tt_dimRep_iff.mp hd
        step with rational_spec heap hr0 as ⟨r', hr'⟩
        subst hr'
        have hds : eval.heap.Heap.dims_of heap dv ⦃ r => r.val = spanOf heap.dims.val dv ⦄ := by
          unfold eval.heap.Heap.dims_of
          exact range_of_deref_spec heap.dims dv hsp
        step with hds as ⟨sl, hsl⟩
        have hcopy := Lists.copy_dimension_spec sl
        step with hcopy as ⟨c, hc⟩
        rw [hsl] at hc
        simp [Ir.view, OperandOf, primitives.Operand.Ok, primitives.Sc.Valid, primitives.Sc.IsNum,
          primitives.Operand.view, primitives.Sc.toIr, hv, hq, hc, hsh,
          dimListRep_length hd]
        refine ⟨fun a b hab => hlt (a, b) hab, ?_⟩
        intro hb
        exact dimBound_of_rep hd hb
  | @text _ s ps h hs hp =>
    rw [given_index_cell heap v _ h]
    step with words_of_spec heap s hs as ⟨sl, hsl⟩
    have hcopy := kd_copy_words_spec sl
    step with hcopy as ⟨c, hc⟩
    rw [hsl] at hc
    simp [Ir.view, OperandOf, primitives.Operand.Ok, primitives.Sc.Valid, primitives.Sc.IsNum, DimShape,
      DimBound, alloc.vec.Vec.new, primitives.Operand.view, primitives.Sc.toIr, dimOf, hc, hp]
  | range h hx hy =>
    rw [given_index_cell heap v _ h]
    simp [Ir.view]
  | list h hs ht =>
    rw [given_index_cell heap v _ h]
    simp [Ir.view]
  | inst h hj =>
    rw [given_index_cell heap v _ h]
    simp [Ir.view]
  | keyed h hs hv hr =>
    rw [given_index_cell heap v _ h]
    simp [Ir.view]

/-- The value that an operand stands for, as a cell: one cell at most. The measures of its
dimension are below the limit of names. -/
theorem value_of_operand_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap)
    (hlen : heap.cells.val.length + 2 ≤ Usize.max) {o : primitives.Operand}
    (hok : primitives.Operand.Ok o) (hk : ∀ p ∈ o.dimension.val, p.1.val < nameLimit) :
    eval.cells.value_of_operand heap o ⦃ r => Lists.Grew nodes heap r.2 1 ∧
      ValueRep nodes r.2 r.1.val o.toValue ⦄ := by
  obtain ⟨hsc, hsh, hnum⟩ := hok
  unfold eval.cells.value_of_operand
  obtain ⟨sc, dim⟩ := o
  simp only at hsc hsh hnum hk ⊢
  cases sc with
  | Bool b =>
    simp only [primitives.Operand.toValue, primitives.Sc.toIr, make]
    exact Lists.value_bool_spec heap b hwf hlen
  | Num r =>
    have hr : Rational.Valid r := hsc
    simp only [alloc.vec.Vec.is_empty, bind_ok]
    by_cases he : dim.val = []
    · have hl0 : alloc.vec.Vec.length dim = 0 := by simp [alloc.vec.Vec.length, he]
      simp only [hl0, decide_true, ↓reduceIte]
      have hv : (primitives.Operand.mk (primitives.Sc.Num r) dim).toValue = .num (Rational.toQ r) := by
        simp [primitives.Operand.toValue, primitives.Sc.toIr, make, he, dimOf]
      rw [hv]
      exact Lists.value_num_spec heap r _ hwf hlen hr rfl
    · have hl0 : ¬ alloc.vec.Vec.length dim = 0 := by simpa [alloc.vec.Vec.length] using he
      simp only [hl0, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hne : dimOf dim.val ≠ 0 := fun h => he ((dimOf_eq_zero_iff hsh).mp h)
      have hv : (primitives.Operand.mk (primitives.Sc.Num r) dim).toValue =
          .amt (Rational.toQ r) (.dimension (dimOf dim.val)) := by
        simp [primitives.Operand.toValue, primitives.Sc.toIr, make, hne]
      rw [hv]
      have hrep : HeapSpec.MeasDraftRep (.Dimension (alloc.vec.Vec.deref dim))
          (.dimension (dimOf dim.val)) :=
        Tt_dimRep_iff.mpr ⟨by simpa [s1_deref_val] using hsh,
          fun p hp => hk p (by simpa [s1_deref_val] using hp), by simp⟩
      rw [HeapSpec.number_draft_eq, bind_ok]
      exact Lists.amount_spec heap r _ _ _ hwf hlen hr rfl hrep
  | Ratio r =>
    have hr : Rational.Valid r := hsc
    have hd : dim.val = [] := hnum (by simp [primitives.Sc.IsNum])
    simp only [primitives.Operand.toValue, primitives.Sc.toIr, make]
    rw [HeapSpec.number_draft_eq, bind_ok]
    exact Lists.amount_spec heap r .Ratio _ .ratio hwf hlen hr rfl trivial
  | Text v =>
    simp only [primitives.Operand.toValue, primitives.Sc.toIr, make]
    obtain ⟨i, heap', hi, hint, hrep⟩ := s1_value_text hwf hlen (alloc.vec.Vec.deref v) (v.val.map (·.val))
      (by simp)
    rw [hi]
    simp only [spec_ok]
    exact ⟨⟨hint.1, hint.2.1, hint.2.2.2.1, fun hs => s1_small_of_interned hs hint trivial⟩, hrep⟩

theorem forall₂_snoc' {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} {a : α} {b : β}
    (h : List.Forall₂ R l m) (hab : R a b) : List.Forall₂ R (l ++ [a]) (m ++ [b]) :=
  List.forall₂_iff_get.mpr (by
    obtain ⟨hl, hall⟩ := List.forall₂_iff_get.mp h
    refine ⟨by simp [hl], fun i h1 h2 => ?_⟩
    by_cases hi : i < l.length
    · simp only [List.getElem_append_left hi, List.get_eq_getElem, List.getElem_append_left (hl ▸ hi)]
      simpa using hall i hi (by omega)
    · have e1 : i = l.length := by simp at h1; omega
      subst e1
      simp [hl, hab])

theorem forall₂_getElem?' {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {i : Nat} {a : α} {b : β} (ha : l[i]? = some a) (hb : m[i]? = some b) :
    R a b := by
  induction h generalizing i with
  | nil => simp at ha
  | cons hr _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
      subst ha hb
      exact hr
    | succ i => exact ih ha hb

/-- What the loop of `operands_of` gives. -/
theorem operands_of_loop_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {vs : Slice Usize} {xs : List Value} (hvs : ValuesRep nodes heap vs xs)
    (operands : alloc.vec.Vec primitives.Operand) (i : Usize) (hi : i.val ≤ xs.length)
    (hops : List.Forall₂ OperandOf (xs.take i.val) operands.val) :
    eval.outcomes.operands_of_loop heap vs operands i ⦃ r =>
      (r = none ∧ ∃ x ∈ xs, Ir.view x = none) ∨
        ∃ ops, r = some ops ∧ List.Forall₂ OperandOf xs ops.val ⦄ := by
  have hlen := hvs.length_eq
  simp only [List.length_map] at hlen
  unfold eval.outcomes.operands_of_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec primitives.Operand × Usize) => xs.length - q.2.val)
    (inv := fun q => q.2.val ≤ xs.length ∧ List.Forall₂ OperandOf (xs.take q.2.val) q.1.val)
  · rintro ⟨ops, j⟩ ⟨hj, hq⟩
    simp only at hj hq ⊢
    unfold eval.outcomes.operands_of_loop.body
    by_cases hlt : j.val < xs.length
    · have hvl : j.val < vs.val.length := by omega
      have hlt' : j < Slice.len vs := by
        have := Slice.len_val vs
        scalar_tac
      simp only [hlt', ↓reduceIte]
      obtain ⟨a, ha⟩ : ∃ a, vs.val[j.val]? = some a := ⟨_, List.getElem?_eq_getElem hvl⟩
      obtain ⟨y, hy⟩ : ∃ y, xs[j.val]? = some y := ⟨_, List.getElem?_eq_getElem hlt⟩
      have hyrep : ValueRep nodes heap a.val y :=
        forall₂_getElem?' hvs (by simp [ha]) hy
      have i0 : Slice.index_usize vs j = ok a := by simp [Slice.index_usize, ha]
      rw [i0]
      simp only [bind_ok]
      have hop := operand_of_spec (heap := heap) hyrep
      obtain ⟨o, ho, hop2⟩ := s1_spec_exists hop
      simp only [ho, bind_ok]
      cases hvw : Ir.view y with
      | none =>
        simp only [hvw] at hop2
        subst hop2
        simp only [spec_ok]
        exact Or.inl ⟨by simp, y, List.mem_of_getElem? hy, hvw⟩
      | some p =>
        simp only [hvw] at hop2
        obtain ⟨o', rfl, hop3⟩ := hop2
        have hopl : ops.val.length = j.val := by
          have := hq.length_eq
          simpa [Nat.min_eq_left (le_of_lt hlt)] using this.symm
        have hbd : ops.val.length < Usize.max := by
          have := vs.property
          scalar_tac
        step as ⟨ops1, hops1⟩
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        have htake : xs.take (j.val + 1) = xs.take j.val ++ [y] := by
          rw [List.take_add_one, hy]
          simp
        have hj1v : j1.val = j.val + 1 := by scalar_tac
        rw [hj1v, htake, hops1]
        exact forall₂_snoc' hq hop3
    · have hj : j.val = xs.length := by omega
      have hlt' : ¬ j < Slice.len vs := by
        have := Slice.len_val vs
        scalar_tac
      simp only [hlt', ↓reduceIte, spec_ok]
      right
      refine ⟨ops, rfl, ?_⟩
      rw [hj, List.take_length] at hq
      exact hq
  · exact ⟨hi, hops⟩

/-- What `operands_of` gives for the values of the slice: no operands when a value is none of a
number, a boolean, a text, and one operand for each value otherwise. -/
theorem operands_of_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} {vs : Slice Usize}
    {xs : List Value} (hvs : ValuesRep nodes heap vs xs) :
    eval.outcomes.operands_of heap vs ⦃ r =>
      (r = none ∧ ∃ x ∈ xs, Ir.view x = none) ∨
        ∃ ops, r = some ops ∧ List.Forall₂ OperandOf xs ops.val ⦄ := by
  unfold eval.outcomes.operands_of
  exact operands_of_loop_spec hvs _ 0#usize (by simp) (by simp [alloc.vec.Vec.new])

end Lemma.Link.F1
