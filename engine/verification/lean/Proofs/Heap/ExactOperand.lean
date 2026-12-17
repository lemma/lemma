module
public import Proofs.Steps.GrowBase
public import Proofs.Heap.Exact
public import Proofs.Steps.ListsCells

/-! Exact operands survive heap interning and subsequent unrelated writes. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.ExactHeap

open Lists

variable {nodes : List ir.program.Node} {h : eval.heap.Heap} {d e : ℚ}

/-- Each new object increases the held count. Hits preserve both sides. -/
theorem Writes.grow {w : eval.heap.Heap} {xs S : List RoomLedger.SObj}
    (writes : Writes nodes h w xs) (cover : ∀ x ∈ xs, x ∈ S) : Grow nodes S 0 h w := by
  induction writes with
  | @one h w draft i v hi hv =>
    have found : (∃ j, RoomLedger.ObjRep nodes h j (.val v)) → w = h := by
      rintro ⟨j,hj⟩
      rcases hi.2.2.2.2.1 with same | ⟨c,_,idx⟩
      · exact same
      have eq := hi.2.1.2.2.2.1 _ _ v hv (heapExtends_value hi.1 hj)
      have := value_lt (v := v) hj
      omega
    simpa only [Grow,Nat.add_zero] using
      intern_held (cover (.val v) List.mem_cons_self) hi.1 hi.2.2.2.2.1 hv found
  | append left right ih jh =>
    exact grow_trans (ih fun x hx => cover x (List.mem_append_left _ hx))
      (jh fun x hx => cover x (List.mem_append_right _ hx))

theorem quadratic_operand_slots {x : math.quadratic.Quadratic} {a : Ir.Quadratic d}
    (hx : Quadratic.Rep x a) (dim : alloc.vec.Vec (Usize × I64))
    (width : dim.val.length ≤ Ir.nameLimit)
    (hw : WfHeap nodes h) (room : h.cells.val.length + 5 ≤ Usize.max) :
    ∃ i w, eval.cells.value_of_operand h ⟨.Radical x,dim⟩ = ok (i,w) ∧ Grew nodes h w 4 ∧
      (∀ D, DimListRep dim.val D → ValueRep nodes w i.val (.radical (.single d a) D) ∧
        Writes nodes h w (scalarParts (.single d a) ++ [.val (.radical (.single d a) D)])) ∧
      ∀ f, HeapExtends w f → eval.cells.operand_of f i = ok (some ⟨.Radical x,dim⟩) := by
  obtain ⟨id,b,store,grew,slots,parts,read⟩ := store_read_slots hx hw (by omega)
  have size := grew.2.2.1
  have below := And.intro (value_lt slots.constant) (value_lt slots.coefficient)
  have size0 := value_lt slots.basis
  obtain ⟨i,w,intern,hi⟩ :=
    s1_intern grew.2.1 (.Radical id dim.deref) (fun h => False.elim h)
      (by simp [draftParts,below.1,below.2,size0]) trivial trivial trivial (by omega)
  have g := interned_grew hi (by simpa [DraftSmall] using width)
  obtain ⟨c,slot,view⟩ := hi.2.2.1
  refine ⟨i,w,?_,grew.trans g,?_,?_⟩
  · simp only [eval.cells.value_of_operand, store, bind_ok, uncurry_apply_pair, intern]
  · intro D dm
    suffices rep : ValueRep nodes w i.val (.radical (.single d a) D) from
      ⟨rep, parts.append (.one hi rep)⟩
    apply (valueRep_iff_view slot view).mpr
    exact ⟨by simpa using dm,slots.nonneg,
      heapExtends_value g.1 slots.constant,
      heapExtends_value g.1 slots.coefficient,
      heapExtends_value g.1 slots.basis⟩
  intro f hf
  have indexed := given_index_cell f i c (hf.cell slot)
  have desc := (view_eq_ok_iff ..).mp (view_extend hf view)
  cases c <;> simp only [CellDraft] at desc
  obtain ⟨rfl,span⟩ := desc
  have dims := (dims_of_eq_ok_iff _ _ _).mpr span
  obtain ⟨ds,copy,same⟩ := spec_imp_exists (copy_dimension_spec dim.deref)
  have eq : ds = dim := (alloc.vec.Vec.eq_iff ds dim).mpr (by simpa using same)
  subst ds
  simp only [eval.cells.operand_of, indexed, bind_ok, eval.orders.sc_of,
    read f (heapExtends_trans g.1 hf), core.option.Option.expect, ofOption, dims, copy]

theorem quadratic_operand {x : math.quadratic.Quadratic} {a : Ir.Quadratic d}
    (hx : Quadratic.Rep x a) (dim : alloc.vec.Vec (Usize × I64))
    (width : dim.val.length ≤ Ir.nameLimit)
    (hw : WfHeap nodes h) (room : h.cells.val.length + 5 ≤ Usize.max) :
    ∃ i w, eval.cells.value_of_operand h ⟨.Radical x,dim⟩ = ok (i,w) ∧ Grew nodes h w 4 ∧
      ∀ f, HeapExtends w f → eval.cells.operand_of f i = ok (some ⟨.Radical x,dim⟩) := by
  obtain ⟨i,w,call,grew,_,read⟩ := quadratic_operand_slots hx dim width hw room
  exact ⟨i,w,call,grew,read⟩

theorem biquadratic_operand_slots {x : math.biquadratic.Biquadratic} {a : Ir.Biquadratic d e}
    (hx : Biquadratic.Rep x a) (dim : alloc.vec.Vec (Usize × I64))
    (width : dim.val.length ≤ Ir.nameLimit)
    (hw : WfHeap nodes h) (room : h.cells.val.length + 8 ≤ Usize.max) :
    ∃ i w, eval.cells.value_of_operand h ⟨.Pair x,dim⟩ = ok (i,w) ∧ Grew nodes h w 7 ∧
      (∀ D, DimListRep dim.val D → ValueRep nodes w i.val (.radical (.pair d e a) D) ∧
        Writes nodes h w (scalarParts (.pair d e a) ++ [.val (.radical (.pair d e a) D)])) ∧
      ∀ f, HeapExtends w f → eval.cells.operand_of f i = ok (some ⟨.Pair x,dim⟩) := by
  obtain ⟨id,b,store,grew,slots,parts,read⟩ := store_read_pair_slots hx hw (by omega)
  have size := grew.2.2.1
  have below := And.intro (value_lt slots.base.constant) (value_lt slots.base.coefficient)
  have size0 := value_lt slots.base.basis
  have size1 := value_lt slots.coefficient
  have size2 := value_lt slots.mixed
  have size3 := value_lt slots.basis
  obtain ⟨i,w,intern,hi⟩ :=
    s1_intern grew.2.1 (.Pair id dim.deref) (fun h => False.elim h)
      (by simp [draftParts,below.1,below.2,size0,size1,size2,size3]) trivial trivial trivial (by omega)
  have g := interned_grew hi (by simpa [DraftSmall] using width)
  obtain ⟨c,slot,view⟩ := hi.2.2.1
  refine ⟨i,w,?_,grew.trans g,?_,?_⟩
  · simp only [eval.cells.value_of_operand, store, bind_ok, uncurry_apply_pair, intern]
  · intro D dm
    suffices rep : ValueRep nodes w i.val (.radical (.pair d e a) D) from
      ⟨rep, parts.append (.one hi rep)⟩
    apply (valueRep_iff_view slot view).mpr
    exact ⟨by simpa using dm,slots.base.nonneg,slots.nonneg,
      heapExtends_value g.1 slots.base.constant,
      heapExtends_value g.1 slots.base.coefficient,
      heapExtends_value g.1 slots.base.basis,
      heapExtends_value g.1 slots.coefficient,
      heapExtends_value g.1 slots.mixed,
      heapExtends_value g.1 slots.basis⟩
  intro f hf
  have indexed := given_index_cell f i c (hf.cell slot)
  have desc := (view_eq_ok_iff ..).mp (view_extend hf view)
  cases c <;> simp only [CellDraft] at desc
  obtain ⟨rfl,span⟩ := desc
  have dims := (dims_of_eq_ok_iff _ _ _).mpr span
  obtain ⟨ds,copy,same⟩ := spec_imp_exists (copy_dimension_spec dim.deref)
  have eq : ds = dim := (alloc.vec.Vec.eq_iff ds dim).mpr (by simpa using same)
  subst ds
  simp only [eval.cells.operand_of, indexed, bind_ok, eval.orders.sc_of,
    read f (heapExtends_trans g.1 hf), core.option.Option.expect, ofOption, dims, copy]

theorem biquadratic_operand {x : math.biquadratic.Biquadratic} {a : Ir.Biquadratic d e}
    (hx : Biquadratic.Rep x a) (dim : alloc.vec.Vec (Usize × I64))
    (width : dim.val.length ≤ Ir.nameLimit)
    (hw : WfHeap nodes h) (room : h.cells.val.length + 8 ≤ Usize.max) :
    ∃ i w, eval.cells.value_of_operand h ⟨.Pair x,dim⟩ = ok (i,w) ∧ Grew nodes h w 7 ∧
      ∀ f, HeapExtends w f → eval.cells.operand_of f i = ok (some ⟨.Pair x,dim⟩) := by
  obtain ⟨i,w,call,grew,_,read⟩ := biquadratic_operand_slots hx dim width hw room
  exact ⟨i,w,call,grew,read⟩

end Lemma.Link.ExactHeap
