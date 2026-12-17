module
public import Proofs.Heap.ExactOperand
public import Proofs.Primitives.SymbolicScalars
public import Proofs.Steps.GivenCells
public import Proofs.Steps.PureHas
public import Proofs.Steps.ListsCells
public import Proofs.Steps.PureIntern
public import Proofs.F1.Support
public import Proofs.Steps.ListsFrame
public import Proofs.Steps.KeyedBasics
public import Proofs.Primitives.Apply
public import Proofs.Plan.TypesDim1

/-! What a primitive reads of a value of the heap (`operand_of`) and the value it
makes of an operand (`value_of_operand`), and the dimensions of the operands. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir HeapSpec

/-- An amount of a number and a measure, as a value: one intern. -/
theorem s1_amount {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (r : math.rationals.Rational) (md : eval.heap.MeasDraft) (q : ℚ) (n : Meas)
    (hv : Rational.Valid r) (hq : Rational.toQ r = q) (hm : MeasDraftRep md n) :
    ∃ id heap', eval.heap.Heap.intern heap (.Amount (numDraft r) md) = ok (id, heap') ∧
      S1Interned nodes heap (.Amount (numDraft r) md) id heap' ∧
      ValueRep nodes heap' id.val (.amt q n) := by
  obtain ⟨id, heap', hi, hint⟩ := s1_intern hwf (.Amount (numDraft r) md) (fun h => False.elim h)
    (by simp [draftParts]) ⟨r, rfl, hv⟩ trivial trivial hroom
  obtain ⟨c, hc, hv'⟩ := hint.2.2.1
  exact ⟨id, heap', hi, hint, (valueRep_iff_view hc hv').mpr ⟨⟨r, rfl, hv, hq⟩, hm⟩⟩

end Lemma.Link

namespace Lemma.Link.F1

open Lemma.Ir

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

private theorem radical_operand {s : primitives.Sc} {a : Ir.Radical} {D : Dimension}
    {ds : alloc.vec.Vec (Usize × I64)} (hv : s.Valid) (hn : s.IsNum)
    (decode : s.toIr = .radical a) (hm : DimListRep ds.val D) :
    OperandOf (.radical a D) ⟨s,ds⟩ := by
  obtain ⟨shape,keys,rfl⟩ := Tt_dimRep_iff.mp hm
  exact ⟨_,rfl,⟨hv,shape,fun h => (h hn).elim⟩,by simp [primitives.Operand.view,decode],
    HeapSpec.dimListRep_length hm,keys,dimBound_of_rep hm⟩

/-- What a primitive reads of the value of a cell. -/
theorem operand_of_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} {v : Usize}
    {x : Value} (hsm : CellsSmall heap) (hv : ValueRep nodes heap v.val x) :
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
          HeapSpec.dimListRep_length hd]
        refine ⟨fun a b hab => hlt (a, b) hab, ?_⟩
        intro hb
        exact dimBound_of_rep hd hb
  | @radical _ id span d a D h hm hd c k r =>
    obtain ⟨x,read,vx⟩ := ExactHeap.read_stored (nodes := nodes) (h := heap)
      (id := id) (a := a) ⟨c,k,r,hd⟩
    obtain ⟨hsp,hdim⟩ : SpanIn heap.dims.val span ∧ DimListRep (spanOf heap.dims.val span) D := hm
    have hds : eval.heap.Heap.dims_of heap span ⦃ r => r.val = spanOf heap.dims.val span ⦄ := by
      unfold eval.heap.Heap.dims_of
      exact range_of_deref_spec heap.dims span hsp
    obtain ⟨sl,dims,hsl⟩ := spec_imp_exists hds
    obtain ⟨ds,copy,same⟩ := spec_imp_exists (Lists.copy_dimension_spec sl)
    simp only [given_index_cell heap v _ h,bind_ok,eval.orders.sc_of,read,
      core.option.Option.expect,ofOption,dims,copy,Ir.view,spec_ok]
    exact ⟨⟨.Radical x,ds⟩,rfl,radical_operand vx.valid trivial vx.decode (by rwa [same,hsl])⟩
  | @pair _ id span d e a D h hm hd he c k r b t u =>
    obtain ⟨x,read,vx⟩ := ExactHeap.read_pair_stored (nodes := nodes) (h := heap)
      (id := id) (a := a) ⟨c,k,r,hd⟩ b t u he
    obtain ⟨hsp,hdim⟩ : SpanIn heap.dims.val span ∧ DimListRep (spanOf heap.dims.val span) D := hm
    have hds : eval.heap.Heap.dims_of heap span ⦃ r => r.val = spanOf heap.dims.val span ⦄ := by
      unfold eval.heap.Heap.dims_of
      exact range_of_deref_spec heap.dims span hsp
    obtain ⟨sl,dims,hsl⟩ := spec_imp_exists hds
    obtain ⟨ds,copy,same⟩ := spec_imp_exists (Lists.copy_dimension_spec sl)
    simp only [given_index_cell heap v _ h,bind_ok,eval.orders.sc_of,read,
      core.option.Option.expect,ofOption,dims,copy,Ir.view,spec_ok]
    exact ⟨⟨.Pair x,ds⟩,rfl,radical_operand vx.valid trivial vx.decode (by rwa [same,hsl])⟩
  | @text _ s ps h hs hp =>
    rw [given_index_cell heap v _ h]
    step with words_of_spec heap s hs as ⟨sl, hsl⟩
    have hcopy := kd_copy_words_spec sl
    step with hcopy as ⟨c, hc⟩
    rw [hsl] at hc
    have htl : (spanOf heap.words.val s).length < nameLimit := by
      have h1 := hsm _ (List.mem_of_getElem? h)
      simp only [CellSmall] at h1
      rw [HeapSpec.spanOf_length hs]
      exact h1
    simp [Ir.view, OperandOf, primitives.Operand.Ok, primitives.Sc.Valid, primitives.Sc.IsNum, DimShape,
      DimBound, alloc.vec.Vec.new, primitives.Operand.view, primitives.Sc.toIr, dimOf, hc, hp, htl]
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

/-- The value that an operand stands for, as a cell: at most six components and a result. The measures of its
dimension are below the limit of names. -/
theorem value_of_operand_accounted {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap)
    (hlen : heap.cells.val.length + 8 ≤ Usize.max) {o : primitives.Operand}
    (hok : primitives.Operand.Ok o) (hk : ∀ p ∈ o.dimension.val, p.1.val < nameLimit) :
    eval.cells.value_of_operand heap o ⦃ r => Lists.Grew nodes heap r.2 (operandCells o.toValue) ∧
      ValueRep nodes r.2 r.1.val o.toValue ∧
      ∀ S : List RoomLedger.SObj, (∀ x ∈ operandObjs o.toValue, x ∈ S) →
        Grow nodes S 0 heap r.2 ⦄ := by
  obtain ⟨hsc, hsh, hnum⟩ := hok
  unfold eval.cells.value_of_operand
  obtain ⟨sc, dim⟩ := o
  simp only at hsc hsh hnum hk ⊢
  cases sc with
  | Bool b =>
    simp only [primitives.Operand.toValue, primitives.Sc.toIr, make]
    obtain ⟨i,w,call,hi,rep⟩ := s1_value_bool hwf (by omega) b
    rw [call, spec_ok]
    exact ⟨ExactHeap.interned_grew hi trivial,rep,fun S cover =>
      (ExactHeap.Writes.one hi rep).grow cover⟩
  | Num r =>
    have hr : Rational.Valid r := hsc
    simp only [alloc.vec.Vec.is_empty, bind_ok]
    by_cases he : dim.val = []
    · have hl0 : alloc.vec.Vec.length dim = 0 := by simp [alloc.vec.Vec.length, he]
      simp only [hl0, decide_true, ↓reduceIte]
      have hv : (primitives.Operand.mk (primitives.Sc.Num r) dim).toValue = .num (Rational.toQ r) := by
        simp [primitives.Operand.toValue, primitives.Sc.toIr, make, he, dimOf]
      rw [hv]
      obtain ⟨i,w,call,hi,rep⟩ := s1_value_num hwf (by omega) r hr
      rw [call, spec_ok]
      exact ⟨ExactHeap.interned_grew hi trivial,rep,fun S cover =>
        (ExactHeap.Writes.one hi rep).grow cover⟩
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
      obtain ⟨i,w,call,hi,rep⟩ := s1_amount hwf (by omega) r _ _ _ hr rfl hrep
      rw [call, spec_ok]
      exact ⟨ExactHeap.interned_grew hi (HeapSpec.dimListRep_length (d := dimOf dim.val) hrep),rep,fun S cover =>
        (ExactHeap.Writes.one hi rep).grow cover⟩
  | Ratio r =>
    have hr : Rational.Valid r := hsc
    have hd : dim.val = [] := hnum (by simp [primitives.Sc.IsNum])
    simp only [primitives.Operand.toValue, primitives.Sc.toIr, make]
    rw [HeapSpec.number_draft_eq, bind_ok]
    obtain ⟨i,w,call,hi,rep⟩ := s1_amount hwf (by omega) r .Ratio _ .ratio hr rfl trivial
    rw [call, spec_ok]
    exact ⟨ExactHeap.interned_grew hi trivial,rep,fun S cover =>
      (ExactHeap.Writes.one hi rep).grow cover⟩
  | Radical x =>
    obtain ⟨i,w,call,grew,write,_⟩ := ExactHeap.quadratic_operand_slots
      (Quadratic.decoded (x := x) hsc) dim (HeapSpec.dimListRep_length (d := dimOf dim.val) (Tt_dimRep_iff.mpr ⟨hsh,hk,rfl⟩)) hwf (by omega)
    unfold eval.cells.value_of_operand at call
    rw [call]
    simp only [spec_ok]
    obtain ⟨rep,writes⟩ := write _ (Tt_dimRep_iff.mpr ⟨hsh,hk,rfl⟩)
    refine ⟨grew,rep,fun S cover => writes.grow ?_⟩
    intro x hx
    apply cover
    simpa [operandObjs,primitives.Operand.toValue,primitives.Sc.toIr,make,or_comm] using hx
  | Pair x =>
    obtain ⟨i,w,call,grew,write,_⟩ := ExactHeap.biquadratic_operand_slots
      (Quadratic.decoded_pair (x := x) hsc) dim (HeapSpec.dimListRep_length (d := dimOf dim.val) (Tt_dimRep_iff.mpr ⟨hsh,hk,rfl⟩)) hwf (by omega)
    unfold eval.cells.value_of_operand at call
    rw [call]
    simp only [spec_ok]
    obtain ⟨rep,writes⟩ := write _ (Tt_dimRep_iff.mpr ⟨hsh,hk,rfl⟩)
    refine ⟨grew,rep,fun S cover => writes.grow ?_⟩
    intro x hx
    apply cover
    simpa [operandObjs,primitives.Operand.toValue,primitives.Sc.toIr,make,or_comm] using hx
  | Text v =>
    simp only [primitives.Operand.toValue, primitives.Sc.toIr, make]
    obtain ⟨i, heap', hi, hint, hrep⟩ := s1_value_text hwf (by omega) (alloc.vec.Vec.deref v) (v.val.map (·.val))
      (by simp)
    rw [hi]
    simp only [spec_ok]
    exact ⟨⟨hint.1, hint.2.1, hint.2.2.2.1, fun hs => s1_small_of_interned hs hint
      (by simpa [HeapSpec.DraftSmall, s1_deref_val, primitives.Sc.Valid] using hsc)⟩, hrep,
      fun S cover => (ExactHeap.Writes.one hint hrep).grow cover⟩

theorem value_of_operand_cost {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap)
    (hlen : heap.cells.val.length + 8 ≤ Usize.max) {o : primitives.Operand}
    (hok : primitives.Operand.Ok o) (hk : ∀ p ∈ o.dimension.val, p.1.val < nameLimit) :
    eval.cells.value_of_operand heap o ⦃ r => Lists.Grew nodes heap r.2 (operandCells o.toValue) ∧
      ValueRep nodes r.2 r.1.val o.toValue ⦄ := by
  exact spec_mono (value_of_operand_accounted hwf hlen hok hk)
    fun r hr => ⟨hr.1, hr.2.1⟩

theorem value_of_operand_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap)
    (hlen : heap.cells.val.length + 8 ≤ Usize.max) {o : primitives.Operand}
    (hok : primitives.Operand.Ok o) (hk : ∀ p ∈ o.dimension.val, p.1.val < nameLimit) :
    eval.cells.value_of_operand heap o ⦃ r => Lists.Grew nodes heap r.2 7 ∧
      ValueRep nodes r.2 r.1.val o.toValue ⦄ := by
  exact spec_mono (value_of_operand_cost hwf hlen hok hk)
    fun r hr => ⟨hr.1.mono (operandCells_le _),hr.2⟩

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
    {vs : Slice Usize} {xs : List Value} (hvs : ValuesRep nodes heap vs xs) (hsm : CellsSmall heap)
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
      have hop := operand_of_spec (heap := heap) hsm hyrep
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
    {xs : List Value} (hvs : ValuesRep nodes heap vs xs) (hsm : CellsSmall heap) :
    eval.outcomes.operands_of heap vs ⦃ r =>
      (r = none ∧ ∃ x ∈ xs, Ir.view x = none) ∨
        ∃ ops, r = some ops ∧ List.Forall₂ OperandOf xs ops.val ⦄ := by
  unfold eval.outcomes.operands_of
  exact operands_of_loop_spec hvs hsm _ 0#usize (by simp) (by simp [alloc.vec.Vec.new])

end Lemma.Link.F1
