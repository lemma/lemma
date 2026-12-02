module
public import Proofs.Steps.PureOutcomes
public import Proofs.Heap.Intern

/-! Package S1: interning a cell, as the functions of `core/src/eval/cells.rs` and the rules use it:
the heap is extended, it stays well formed, and the cell is where `intern` says it is; the cells
stand for what their parts stand for. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- What interning a cell gives. -/
def S1Interned (nodes : List ir.program.Node) (heap : eval.heap.Heap) (cell : eval.heap.Cell)
    (id : Usize) (heap' : eval.heap.Heap) : Prop :=
  HeapExtends heap heap' ∧ WfHeap nodes heap'.cells.val ∧ heap'.cells.val[id.val]? = some cell ∧
    heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
    (∀ c ∈ heap'.cells.val, c ∈ heap.cells.val ∨ c = cell) ∧
    (heap'.cells.val = heap.cells.val ∨ heap'.cells.val = heap.cells.val ++ [cell]) ∧
    ((∃ j : Nat, heap.cells.val[j]? = some cell) → heap' = heap)

/-- A cell that is not a long list, table or frame. -/
def S1CellSmall (n : Nat) : eval.heap.Cell → Prop
  | .List ts => ts.val.length ≤ 2 ^ 30
  | .Keyed rs => rs.val.length ≤ 2 ^ 30
  | .Frame _ bs _ => bs.val.length ≤ n
  | _ => True

theorem s1_small_of_interned {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {cell : eval.heap.Cell} {id : Usize} (hs : CellsSmall heap)
    (hi : S1Interned nodes heap cell id heap') (hc : S1CellSmall heap'.cells.val.length cell) :
    CellsSmall heap' := by
  intro c hmem
  rcases hi.2.2.2.2.1 c hmem with h | rfl
  · have h1 := hs c h
    have hl := hi.1.length_le
    cases c with
    | Frame j bs o => simp only at h1 ⊢; omega
    | List ts => exact h1
    | Keyed rs => exact h1
    | _ => trivial
  · cases c <;> simp_all [S1CellSmall]

open Classical in
theorem s1_intern {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap.cells.val) (hwe : WfExprs nodes) (cell : eval.heap.Cell)
    (hparts : ∀ j ∈ cellParts cell, j < heap.cells.val.length) (hvalid : CellValid cell)
    (hrange : CellInRange nodes.length cell) (hroom : heap.cells.val.length + 1 ≤ Usize.max) :
    ∃ id heap', eval.heap.Heap.intern heap cell = ok (id, heap') ∧
      S1Interned nodes heap cell id heap' := by
  obtain ⟨id, heap', hint, hext, hid, hget, hwf', _⟩ :=
    HeapSpec.heap_intern_spec heap cell hwf hwe hparts hvalid hrange (by omega)
  have hva := hwf.2.2.2.2.2.2.2.2.2.1
  have hP : ∀ c ∈ heap.cells.val, eval.heap.same_cell c cell = ok (decide (c = cell)) := by
    intro c hc
    have := HeapSpec.same_cell_spec c cell (hva _ _ (List.mem_iff_getElem?.mp hc).choose_spec) hvalid
    obtain ⟨b, hb, hq⟩ := spec_imp_exists this
    rw [hb]
    congr 1
    cases b <;> simp_all
  have hg := given_intern heap cell (fun c => decide (c = cell)) hP (by omega)
  obtain ⟨r, hr, hpost⟩ := spec_imp_exists hg
  rw [hint] at hr
  have hrr : (id, heap') = r := by simpa using hr
  subst hrr
  refine ⟨id, heap', hint, hext, hwf', hget, ?_⟩
  rcases hpost with ⟨hfind, hh⟩ | ⟨hfind, hidl, hcells⟩
  · simp only at hh
    subst hh
    exact ⟨by omega, fun c hc => Or.inl hc, Or.inl rfl, fun _ => rfl⟩
  · simp only at hcells
    refine ⟨by rw [hcells]; simp, fun c hc => ?_, Or.inr hcells, ?_⟩
    · rw [hcells] at hc
      simpa using hc
    · rintro ⟨j, hj⟩
      exfalso
      have := (List.findIdx?_eq_none_iff.mp hfind) cell (List.mem_of_getElem? hj)
      simp at this

theorem s1_expr_lt {nodes : List ir.program.Node} {i : Nat} {x : Expr} (h : ExprRep nodes i x) :
    i < nodes.length := by
  cases h <;> exact (List.getElem?_eq_some_iff.mp ‹_›).1

theorem s1_interned_ext {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {cell : eval.heap.Cell} {id : Usize} (h : S1Interned nodes heap cell id heap') :
    heap.cells.val <+: heap'.cells.val := h.1

theorem s1_value_bool {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap.cells.val) (hwe : WfExprs nodes)
    (hroom : heap.cells.val.length + 1 ≤ Usize.max) (b : Bool) :
    ∃ v heap', eval.cells.value_bool heap b = ok (v, heap') ∧
      S1Interned nodes heap (.Bool b) v heap' ∧ ValueRep nodes heap'.cells.val v.val (.bool b) := by
  obtain ⟨id, heap', hi, hint⟩ := s1_intern hwf hwe (.Bool b) (by simp [cellParts])
    (by simp [CellValid]) (by simp [CellInRange]) hroom
  exact ⟨id, heap', by unfold eval.cells.value_bool; exact hi, hint, .bool hint.2.2.1⟩

theorem s1_value_num {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap.cells.val) (hwe : WfExprs nodes)
    (hroom : heap.cells.val.length + 1 ≤ Usize.max) (r : math.rationals.Rational)
    (hv : Rational.Valid r) :
    ∃ v heap', eval.cells.value_num heap r = ok (v, heap') ∧
      S1Interned nodes heap (.Num r) v heap' ∧
      ValueRep nodes heap'.cells.val v.val (.num (Rational.toQ r)) := by
  obtain ⟨id, heap', hi, hint⟩ := s1_intern hwf hwe (.Num r) (by simp [cellParts])
    (by simpa [CellValid] using hv) (by simp [CellInRange]) hroom
  exact ⟨id, heap', by unfold eval.cells.value_num; exact hi, hint, .num hint.2.2.1 hv rfl⟩

theorem s1_value_inst {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap.cells.val) (hwe : WfExprs nodes)
    (hroom : heap.cells.val.length + 1 ≤ Usize.max) (j : Usize) (I : Instance)
    (hj : InstanceRep nodes heap.cells.val j.val I) :
    ∃ v heap', eval.cells.value_inst heap j = ok (v, heap') ∧
      S1Interned nodes heap (.Inst j) v heap' ∧ ValueRep nodes heap'.cells.val v.val (.inst I) := by
  obtain ⟨id, heap', hi, hint⟩ := s1_intern hwf hwe (.Inst j)
    (by simpa [cellParts] using Lists.instance_lt hj) (by simp [CellValid])
    (by simp [CellInRange]) hroom
  exact ⟨id, heap', by unfold eval.cells.value_inst; exact hi, hint,
    .inst hint.2.2.1 (Lists.instanceMono hint.1 hj)⟩

theorem s1_value_text {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap.cells.val) (hwe : WfExprs nodes)
    (hroom : heap.cells.val.length + 1 ≤ Usize.max) (v : alloc.vec.Vec U32) (ps : List Nat)
    (hp : v.val.map (·.val) = ps) :
    ∃ i heap', eval.heap.Heap.intern heap (.Text v) = ok (i, heap') ∧
      S1Interned nodes heap (.Text v) i heap' ∧ ValueRep nodes heap'.cells.val i.val (.text ps) := by
  obtain ⟨id, heap', hi, hint⟩ := s1_intern hwf hwe (.Text v) (by simp [cellParts])
    (by simp [CellValid]) (by simp [CellInRange]) hroom
  exact ⟨id, heap', hi, hint, .text hint.2.2.1 hp⟩

theorem s1_value_range {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap.cells.val) (hwe : WfExprs nodes)
    (hroom : heap.cells.val.length + 1 ≤ Usize.max) (a b : Usize) (x y : Value)
    (ha : ValueRep nodes heap.cells.val a.val x) (hb : ValueRep nodes heap.cells.val b.val y) :
    ∃ i heap', eval.heap.Heap.intern heap (.Range a b) = ok (i, heap') ∧
      S1Interned nodes heap (.Range a b) i heap' ∧
      ValueRep nodes heap'.cells.val i.val (.range x y) := by
  obtain ⟨id, heap', hi, hint⟩ := s1_intern hwf hwe (.Range a b)
    (by
      simp only [cellParts, List.mem_cons, List.not_mem_nil, or_false]
      rintro j (rfl | rfl)
      · exact Lists.value_lt ha
      · exact Lists.value_lt hb)
    (by simp [CellValid]) (by simp [CellInRange]) hroom
  exact ⟨id, heap', hi, hint, .range hint.2.2.1 (Lists.repMono hint.1 ha) (Lists.repMono hint.1 hb)⟩

theorem s1_make_frame {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap.cells.val) (hwe : WfExprs nodes)
    (hroom : heap.cells.val.length + 1 ≤ Usize.max) (j : Usize) (I : Instance)
    (hj : InstanceRep nodes heap.cells.val j.val I) (o : Option Usize) (ol : Option Nat)
    (ho : OptNatRep o ol) :
    ∃ f heap', eval.cells.make_frame heap j o = ok (f, heap') ∧
      S1Interned nodes heap (.Frame j (alloc.vec.Vec.new eval.heap.Bind) o) f heap' ∧
      FrameRep nodes heap'.cells.val f.val (.mk I [] ol) := by
  obtain ⟨id, heap', hi, hint⟩ := s1_intern hwf hwe (.Frame j (alloc.vec.Vec.new eval.heap.Bind) o)
    (by
      intro x hx
      have hnew : (alloc.vec.Vec.new eval.heap.Bind).val = [] := rfl
      simp only [cellParts, hnew, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact Lists.instance_lt hj)
    (by simp [CellValid]) (by simp [CellInRange, alloc.vec.Vec.new]) hroom
  exact ⟨id, heap', by unfold eval.cells.make_frame; exact hi, hint,
    .mk hint.2.2.1 (Lists.instanceMono hint.1 hj) .nil ho⟩

end Lemma.Link
