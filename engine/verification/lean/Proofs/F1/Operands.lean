module
public import Proofs.Steps.GivenCells
public import Proofs.Steps.PureHas
public import Proofs.Steps.ListsCells
public import Proofs.Steps.PureIntern
public import Proofs.F1.PrimitiveCalls
public import Proofs.F1.Support
public import Proofs.Steps.ListsFrame
public import Proofs.Steps.KeyedBasics
public import Proofs.Primitives.Apply
public import Proofs.Plan.TypesDim1
public import Proofs.CommonRust

/-! What a primitive reads of a value of the heap (`operand_of`) and the value it
makes of an operand (`value_of_operand`), and the dimensions of the operands. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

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
    o.dimension.val.length ≤ measureLimit ∧ (∀ q ∈ o.dimension.val, q.1.val < measureLimit) ∧
    (x.DimBounded → DimBound o.dimension.val)

open Ir.Execution

/-- The caller owns both kinds of storage. The payload sizes refer to
the returned operand, including the dimension of a measured number. -/
def OperandRead (heap : eval.heap.Heap) (v : Usize) (answer : Option primitives.Operand) : Prop :=
  ∃ events : Nat → List Event,
    (∀ stride, OperandReads stride
      (match answer with | some ⟨.Text words,_⟩ => words.val.length | _ => 0)
      (match answer with | some operand => operand.dimension.val.length | none => 0)
      (events stride)) ∧
    ∀ {M : Type} {trace : CopyTrace M} {limbs : plan.premises.TableBuffer M U32}
      {dims : plan.premises.TableBuffer M (Usize × I64)} {state : M} {prior : List Event} {stride : Nat},
      trace.Fresh limbs 4 → trace.Fresh dims stride → trace.live state prior →
      trace.Returns (prior ++ events stride)
        (eval.cells.try_operand_of limbs dims heap v state) answer

theorem OperandRead.direct {heap : eval.heap.Heap} {v : Usize} {answer}
    (checked : OperandRead heap v answer) : eval.cells.operand_of heap v = ok answer := by
  obtain ⟨events,_,run⟩ := checked
  have h := CopyTrace.direct_ok (run (prior := []) (state := ()) (CopyTrace.direct_fresh _ 4)
    (CopyTrace.direct_fresh _ 1) trivial)
  simp only [eval.cells.operand_of,h,bind_ok,uncurry,plan.types.copied]

theorem OperandRead.immediate {heap : eval.heap.Heap} {v : Usize} {answer}
    (same : ∀ {M : Type} (limbs : plan.premises.TableBuffer M U32)
      (dims : plan.premises.TableBuffer M (Usize × I64)) (state : M),
      eval.cells.try_operand_of limbs dims heap v state = ok (.Ok answer,state)) :
    OperandRead heap v answer := by
  refine ⟨fun _ => [],fun _ => .immediate,?_⟩
  intro M trace limbs dims state prior stride numbers dimensions live
  simp only [same,List.append_nil]
  exact CopyTrace.done _ live

/-- Primitive inputs retain the source value and follow the exact
reads of the heap, including both large magnitudes before any dimension. -/
theorem operand_of_checked {nodes : List ir.program.Node} {heap : eval.heap.Heap} {v : Usize}
    {x : Value} (hv : ValueRep nodes heap v.val x) :
    ∃ r, OperandRead heap v r ∧
      match Ir.view x with
      | none => r = none
      | some _ => ∃ o, r = some o ∧ OperandOf x o := by
  cases hv with
  | @bool _ b h =>
    refine ⟨some ⟨.Bool b,alloc.vec.Vec.new _⟩,.immediate ?_,?_⟩
    · intros; simp [eval.cells.try_operand_of,given_index_cell heap v _ h]
    simp [Ir.view, OperandOf, primitives.Operand.Ok, primitives.Sc.Valid, primitives.Sc.IsNum,
      DimShape, DimBound, alloc.vec.Vec.new, primitives.Operand.view, primitives.Sc.toIr, dimOf]
  | @num _ x r q h hr0 hv hq =>
    refine ⟨some ⟨.Num r,alloc.vec.Vec.new _⟩,?_,?_⟩
    · obtain ⟨writes,len⟩ := rational_writes hv
      refine ⟨fun _ => rationalWrites r,fun stride => ?_,?_⟩
      · simpa [freshEvents] using (OperandReads.numeric (stride := stride) (text := 0)
          (width := 0) writes len)
      intro M trace limbs dims state prior stride numbers dimensions live
      simp only [eval.cells.try_operand_of,given_index_cell heap v _ h,bind_ok]
      apply (rational_read heap hr0 numbers live).map
      · intro t call
        simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      · intro t reason fail
        simp [fail,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    simp [Ir.view,OperandOf,primitives.Operand.Ok,primitives.Sc.Valid,primitives.Sc.IsNum,DimShape,
      DimBound,alloc.vec.Vec.new,primitives.Operand.view,primitives.Sc.toIr,dimOf,hv,hq]
  | @amt _ x r m q n h hr0 hv hq hm =>
    obtain ⟨writes,len⟩ := rational_writes hv
    cases m with
    | Ratio =>
      cases n with
      | ratio =>
        refine ⟨some ⟨.Ratio r,alloc.vec.Vec.new _⟩,?_,?_⟩
        · refine ⟨fun _ => rationalWrites r,fun stride => ?_,?_⟩
          · simpa [freshEvents] using (OperandReads.numeric (stride := stride) (text := 0)
              (width := 0) writes len)
          intro M trace limbs dims state prior stride numbers dimensions live
          simp only [eval.cells.try_operand_of,given_index_cell heap v _ h,bind_ok]
          apply (rational_read heap hr0 numbers live).map
          · intro t call
            simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
          · intro t reason fail
            simp [fail,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
        simp [Ir.view,OperandOf,primitives.Operand.Ok,primitives.Sc.Valid,primitives.Sc.IsNum,DimShape,
          DimBound,alloc.vec.Vec.new,primitives.Operand.view,primitives.Sc.toIr,dimOf,hv,hq]
      | dimension d => simp [CellMeasRep] at hm
    | Dimension dv =>
      cases n with
      | ratio => simp [CellMeasRep] at hm
      | dimension d =>
        obtain ⟨hsp, hd⟩ : SpanIn heap.dims.val dv ∧ DimListRep (spanOf heap.dims.val dv) d := hm
        obtain ⟨hsh, hlt, rfl⟩ := Tt_dimRep_iff.mp hd
        obtain ⟨sl,read,hsl⟩ := spec_imp_exists (range_of_deref_spec heap.dims dv hsp)
        obtain ⟨c,hc,copy⟩ := dimension_copy_checked sl
        refine ⟨some ⟨.Num r,c⟩,?_,?_⟩
        · refine ⟨fun stride => rationalWrites r ++ freshEvents sl.val.length stride,fun stride => ?_,?_⟩
          · simp only [hc]
            exact .numeric writes len
          intro M trace limbs dims state prior stride numbers dimensions live
          simp only [eval.cells.try_operand_of,given_index_cell heap v _ h,bind_ok,← List.append_assoc]
          apply (rational_read heap hr0 numbers live).thenCall
          · intro t grant here
            simp only [grant,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
              eval.heap.Heap.dims_of,read]
            apply (copy dimensions here).map
            · intro u success
              simp [success,uncurry]
            · intro u reason failure
              simp [failure,uncurry,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
          · intro t reason fail
            simp [fail,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
        rw [hsl] at hc
        simp [Ir.view,OperandOf,primitives.Operand.Ok,primitives.Sc.Valid,primitives.Sc.IsNum,
          primitives.Operand.view,primitives.Sc.toIr,hv,hq,hc,hsh,HeapSpec.dimListRep_length hd]
        refine ⟨fun a b hab => hlt (a,b) hab,?_⟩
        intro hb
        exact dimBound_of_rep hd hb
  | @text _ s ps h hs hp =>
    obtain ⟨sl,read,hsl⟩ := spec_imp_exists (words_of_spec heap s hs)
    obtain ⟨c,hc,copy⟩ := fresh_slice_checked core.marker.CopyU32 sl
    refine ⟨some ⟨.Text c,alloc.vec.Vec.new _⟩,?_,?_⟩
    · refine ⟨fun _ => freshEvents sl.val.length 4,fun stride => ?_,?_⟩
      · simp only [hc]
        exact .words
      intro M trace limbs dims state prior stride numbers dimensions live
      simp only [eval.cells.try_operand_of,given_index_cell heap v _ h,read,bind_ok]
      apply (copy numbers live).map
      · intro t grant
        simp [grant,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      · intro t reason fail
        simp [fail,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    rw [hsl] at hc
    simp [Ir.view,OperandOf,primitives.Operand.Ok,primitives.Sc.Valid,primitives.Sc.IsNum,DimShape,
      DimBound,alloc.vec.Vec.new,primitives.Operand.view,primitives.Sc.toIr,dimOf,hc,hp]
  | range h _ _ | list h _ _ | inst h _ | keyed h _ _ _ =>
    refine ⟨none,.immediate ?_,?_⟩
    · intros; simp [eval.cells.try_operand_of,given_index_cell heap v _ h]
    simp [Ir.view]

/-- What a primitive reads of the value of a cell. -/
theorem operand_of_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} {v : Usize}
    {x : Value} (hv : ValueRep nodes heap v.val x) :
    eval.cells.operand_of heap v ⦃ r =>
      match Ir.view x with
      | none => r = none
      | some _ => ∃ o, r = some o ∧ OperandOf x o ⦄ := by
  obtain ⟨answer,read,meaning⟩ := operand_of_checked hv
  rw [read.direct]
  exact (by simpa only [spec_ok] using meaning)

/-- The value that an operand stands for, as a cell: one cell at most. The measures of its
dimension are below the limit of names. -/
theorem value_of_operand_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap)
    (hlen : heap.cells.val.length + 2 ≤ Usize.max) {o : primitives.Operand}
    (hok : primitives.Operand.Ok o) (hk : ∀ p ∈ o.dimension.val, p.1.val < measureLimit) :
    eval.cells.value_of_operand heap o ⦃ r => Lists.Grew nodes heap r.2 1 ∧
      ValueRep nodes r.2 r.1.val o.toValue ⦄ := by
  obtain ⟨hsc, hsh, hnum⟩ := hok
  rw [primitive_value]
  obtain ⟨sc, dim⟩ := o
  simp only at hsc hsh hnum hk ⊢
  cases sc with
  | Bool b =>
    simp only [primitives.Operand.toValue, primitives.Sc.toIr, make]
    exact Lists.value_bool_spec heap b hwf (by omega)
  | Num r =>
    have hr : Rational.Valid r := hsc
    simp only [alloc.vec.Vec.is_empty, bind_ok]
    by_cases he : dim.val = []
    · have hl0 : alloc.vec.Vec.length dim = 0 := by simp [alloc.vec.Vec.length, he]
      simp only [hl0, decide_true, ↓reduceIte]
      have hv : (primitives.Operand.mk (primitives.Sc.Num r) dim).toValue = .num (Rational.toQ r) := by
        simp [primitives.Operand.toValue, primitives.Sc.toIr, make, he, dimOf]
      rw [hv]
      exact Lists.value_num_spec heap r _ hwf (by omega) hr rfl
    · have hl0 : ¬ alloc.vec.Vec.length dim = 0 := by simpa [alloc.vec.Vec.length] using he
      simp only [hl0, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hne : dimOf dim.val ≠ 0 := fun h => he ((dimOf_eq_zero_iff hsh).mp h)
      have hv : (primitives.Operand.mk (primitives.Sc.Num r) dim).toValue =
          .amt (Rational.toQ r) (.dimension (dimOf dim.val)) := by
        simp [primitives.Operand.toValue, primitives.Sc.toIr, make, hne]
      rw [hv]
      have hrep : HeapSpec.MeasDraftRep (.Dimension (alloc.vec.Vec.deref dim))
          (.dimension (dimOf dim.val)) :=
        Tt_dimRep_iff.mpr ⟨by simpa [Lemma.Proofs.deref_val] using hsh,
          fun p hp => hk p (by simpa [Lemma.Proofs.deref_val] using hp), by simp⟩
      rw [HeapSpec.number_draft_eq, bind_ok]
      exact Lists.amount_spec heap r _ _ _ hwf (by omega) hr rfl hrep
  | Ratio r =>
    have hr : Rational.Valid r := hsc
    have hd : dim.val = [] := hnum (by simp [primitives.Sc.IsNum])
    simp only [primitives.Operand.toValue, primitives.Sc.toIr, make]
    rw [HeapSpec.number_draft_eq, bind_ok]
    exact Lists.amount_spec heap r .Ratio _ .ratio hwf (by omega) hr rfl trivial
  | Text v =>
    simp only [primitives.Operand.toValue, primitives.Sc.toIr, make]
    obtain ⟨i, heap', hi, hint, hrep⟩ := s1_value_text hwf (by omega) (alloc.vec.Vec.deref v) (v.val.map (·.val))
      (by simp)
    rw [hi]
    simp only [spec_ok]
    exact ⟨⟨hint.1, hint.2.1, hint.2.2.2.1, fun hs => s1_small_of_interned hs hint
      (by simp [HeapSpec.DraftSmall])⟩, hrep⟩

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

end Lemma.Link.F1
