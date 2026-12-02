module
public import Proofs.Heap.Intern
public import Proofs.Steps.GivenSpecs

/-! Package M (the machine): `Heap::intern` as the machine uses it, for the table of expressions of
its context. `GvIntern` of `Proofs.Steps.GivenSpecs` is for every table of expressions, but a table in
which an expression has two ids (`WfExprs` is the one-to-one clause) makes the interned thunk or frame
a second id of what the heap already holds, and the heap is then not well formed: the machine takes
the table of its context, which is well formed. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

open Classical in
/-- `GvIntern` for one table of expressions. -/
def GvInternAt (nodes : List ir.program.Node) : Prop :=
  ∀ (heap : eval.heap.Heap) (cell : eval.heap.Cell),
    WfHeap nodes heap.cells.val → heap.cells.val.length < Usize.max →
    (∀ j ∈ cellParts cell, j < heap.cells.val.length) → CellValid cell →
    CellInRange nodes.length cell →
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.heap.Heap.intern heap cell = .ok (id, heap') ∧
      HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      WfHeap nodes heap'.cells.val ∧ heap'.cells.val[id.val]? = some cell ∧
      (heap'.cells.val = heap.cells.val ∨ heap'.cells.val = heap.cells.val ++ [cell]) ∧
      ((∃ j : Nat, heap.cells.val[j]? = some cell) → heap' = heap)

open Classical in
theorem gvInternAt_of {nodes : List ir.program.Node} (hwe : WfExprs nodes) : GvInternAt nodes := by
  intro heap cell hwf hlen hparts hvalid hrange
  obtain ⟨id, heap', hint, hext, hid, hget, hwf', -⟩ :=
    HeapSpec.heap_intern_spec heap cell hwf hwe hparts hvalid hrange hlen
  have hva := hwf.2.2.2.2.2.2.2.2.2.1
  have hP : ∀ c ∈ heap.cells.val, eval.heap.same_cell c cell = ok (decide (c = cell)) := by
    intro c hc
    have := HeapSpec.same_cell_spec c cell (hva _ _ (List.mem_iff_getElem?.mp hc).choose_spec) hvalid
    obtain ⟨b, hb, hq⟩ := spec_imp_exists this
    rw [hb]
    congr 1
    cases b <;> simp_all
  have hg := given_intern heap cell (fun c => decide (c = cell)) hP hlen
  obtain ⟨r, hr, hpost⟩ := spec_imp_exists hg
  rw [hint] at hr
  have hrr : (id, heap') = r := by simpa using hr
  subst hrr
  rcases hpost with ⟨hfind, hh⟩ | ⟨hfind, hidl, hcells⟩
  · simp only at hh
    subst hh
    exact ⟨id, heap', hint, hext, by omega, hwf', hget, Or.inl rfl, fun _ => rfl⟩
  · simp only at hcells
    refine ⟨id, heap', hint, hext, by rw [hcells]; simp, hwf', hget, Or.inr hcells, ?_⟩
    rintro ⟨j, hj⟩
    exfalso
    have := (List.findIdx?_eq_none_iff.mp hfind) cell (List.mem_of_getElem? hj)
    simp at this

end Lemma.Machine
