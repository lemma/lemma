module
public import Proofs.Steps.PureOutcomes
public import Proofs.Heap.Intern

/-! Package S1: interning a draft, as the functions of `engine/src/core/eval/cells.rs` and the rules use
it: the heap is extended, it stays well formed, and the cell at the id is the draft; the cells stand
for what their parts stand for (`heap_intern_spec` and the views of `Proofs/Heap/Draft.lean`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link

open Lemma.Ir

/-- What interning a draft gives. -/
def S1Interned (nodes : List ir.program.Node) (heap : eval.heap.Heap) (d : eval.heap.Draft)
    (id : Usize) (heap' : eval.heap.Heap) : Prop :=
  HeapExtends heap heap' ∧ WfHeap nodes heap' ∧
    (∃ c, heap'.cells.val[id.val]? = some c ∧ eval.heap.view heap' c = ok d) ∧
    heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
    (heap' = heap ∨ ∃ c, heap'.cells.val = heap.cells.val ++ [c] ∧ id.val = heap.cells.val.length) ∧
    ((∃ (j : Nat) (c : eval.heap.Cell), heap.cells.val[j]? = some c ∧
      eval.heap.view heap c = ok d) → heap' = heap)

theorem s1_small_of_interned {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {d : eval.heap.Draft} {id : Usize} (hs : CellsSmall heap)
    (hi : S1Interned nodes heap d id heap') (hd : DraftSmall heap.cells.val.length d) : CellsSmall heap' :=
  cellsSmall_intern hs hd hi.2.2.1 hi.2.2.2.2.1

theorem s1_intern {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (d : eval.heap.Draft) (hwe : NeedsExprs d → WfExprs nodes)
    (hparts : ∀ j ∈ draftParts d, j < heap.cells.val.length) (hvalid : DraftValid heap d)
    (hrange : DraftInRange nodes.length d) (hk : KeysFit d)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) :
    ∃ id heap', eval.heap.Heap.intern heap d = ok (id, heap') ∧
      S1Interned nodes heap d id heap' := by
  obtain ⟨id, heap', hint, hext, hwf', hlen, hcell, hsame, hcase⟩ :=
    heap_intern_spec heap d hwf hwe hroom hvalid hparts hrange hk
  exact ⟨id, heap', hint, hext, hwf', hcell, hlen, hcase, hsame⟩

theorem s1_expr_lt {nodes : List ir.program.Node} {i : Nat} {x : Expr} (h : ExprRep nodes i x) :
    i < nodes.length := by
  cases h <;> exact (List.getElem?_eq_some_iff.mp ‹_›).1

theorem s1_interned_ext {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {d : eval.heap.Draft} {id : Usize} (h : S1Interned nodes heap d id heap') :
    HeapExtends heap heap' := h.1

theorem s1_value_bool {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max) (b : Bool) :
    ∃ v heap', eval.cells.value_bool heap b = ok (v, heap') ∧
      S1Interned nodes heap (.Bool b) v heap' ∧ ValueRep nodes heap' v.val (.bool b) := by
  obtain ⟨id, heap', hi, hint⟩ := s1_intern hwf (.Bool b) (fun h => False.elim h)
    (by simp [draftParts]) trivial trivial trivial hroom
  obtain ⟨c, hc, hv⟩ := hint.2.2.1
  exact ⟨id, heap', by unfold eval.cells.value_bool; exact hi, hint,
    (valueRep_iff_view hc hv).mpr rfl⟩

theorem s1_value_num {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (r : math.rationals.Rational) (hv : Rational.Valid r) :
    ∃ v heap', eval.cells.value_num heap r = ok (v, heap') ∧
      S1Interned nodes heap (.Num (numDraft r)) v heap' ∧
      ValueRep nodes heap' v.val (.num (Rational.toQ r)) := by
  obtain ⟨id, heap', hi, hint⟩ := s1_intern hwf (.Num (numDraft r)) (fun h => False.elim h)
    (by simp [draftParts]) ⟨r, rfl, hv⟩ trivial trivial hroom
  obtain ⟨c, hc, hv'⟩ := hint.2.2.1
  refine ⟨id, heap', ?_, hint, (valueRep_iff_view hc hv').mpr ⟨r, rfl, hv, rfl⟩⟩
  unfold eval.cells.value_num
  rw [number_draft_eq, bind_ok]
  exact hi

theorem s1_value_inst {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max) (j : Usize)
    (I : Instance) (hj : InstanceRep nodes heap j.val I) :
    ∃ v heap', eval.cells.value_inst heap j = ok (v, heap') ∧
      S1Interned nodes heap (.Inst j) v heap' ∧ ValueRep nodes heap' v.val (.inst I) := by
  obtain ⟨id, heap', hi, hint⟩ := s1_intern hwf (.Inst j) (fun h => False.elim h)
    (by simpa [draftParts] using Lists.instance_lt hj) trivial trivial trivial hroom
  obtain ⟨c, hc, hv⟩ := hint.2.2.1
  exact ⟨id, heap', by unfold eval.cells.value_inst; exact hi, hint,
    (valueRep_iff_view hc hv).mpr (Lists.instanceMono hint.1 hj)⟩

theorem s1_value_text {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max) (v : Slice U32)
    (ps : List Nat) (hp : v.val.map (·.val) = ps) :
    ∃ i heap', eval.heap.Heap.intern heap (.Text v) = ok (i, heap') ∧
      S1Interned nodes heap (.Text v) i heap' ∧ ValueRep nodes heap' i.val (.text ps) := by
  obtain ⟨id, heap', hi, hint⟩ := s1_intern hwf (.Text v) (fun h => False.elim h)
    (by simp [draftParts]) trivial trivial trivial hroom
  obtain ⟨c, hc, hv⟩ := hint.2.2.1
  exact ⟨id, heap', hi, hint, (valueRep_iff_view hc hv).mpr hp⟩

theorem s1_value_range {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max) (a b : Usize)
    (x y : Value) (ha : ValueRep nodes heap a.val x) (hb : ValueRep nodes heap b.val y) :
    ∃ i heap', eval.heap.Heap.intern heap (.Range a b) = ok (i, heap') ∧
      S1Interned nodes heap (.Range a b) i heap' ∧
      ValueRep nodes heap' i.val (.range x y) := by
  obtain ⟨id, heap', hi, hint⟩ := s1_intern hwf (.Range a b) (fun h => False.elim h)
    (by
      simp only [draftParts, List.mem_cons, List.not_mem_nil, or_false]
      rintro j (rfl | rfl)
      · exact Lists.value_lt ha
      · exact Lists.value_lt hb)
    trivial trivial trivial hroom
  obtain ⟨c, hc, hv⟩ := hint.2.2.1
  exact ⟨id, heap', hi, hint,
    (valueRep_iff_view hc hv).mpr ⟨Lists.repMono hint.1 ha, Lists.repMono hint.1 hb⟩⟩

theorem s1_make_frame {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max) (j : Usize)
    (I : Instance) (hj : InstanceRep nodes heap j.val I) (o : Option Usize) (ol : Option Nat)
    (ho : OptNatRep o ol) :
    ∃ f heap', eval.cells.make_frame heap j o = ok (f, heap') ∧
      S1Interned nodes heap (.FrameRoot j o) f heap' ∧
      FrameRep nodes heap' f.val (.mk I [] ol) := by
  obtain ⟨id, heap', hi, hint⟩ := s1_intern hwf (.FrameRoot j o) (fun h => False.elim h)
    (by simpa [draftParts] using Lists.instance_lt hj) trivial trivial trivial hroom
  obtain ⟨c, hc, hv⟩ := hint.2.2.1
  exact ⟨id, heap', by unfold eval.cells.make_frame; exact hi, hint,
    (frameRep_iff_view hc hv).mpr ⟨Lists.instanceMono hint.1 hj, ho⟩⟩

end Lemma.Link
