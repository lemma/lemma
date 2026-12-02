module
public import Proofs.Machine.Found
public import Proofs.Machine.Roots

/-! Package M (the machine): `parts_of_value`, what a value of the heap is made of, for the sweep
(`core/src/eval/machine.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- The place of an element of a list that is an expression in a frame. -/
def pendingOf (cells : List eval.heap.Cell) (t : Usize) : Option eval.outcome.Place :=
  match cells[t.val]? with
  | some (.Pending e f) => some ⟨f, e⟩
  | _ => none

/-- The value of an element of a list that is ready. -/
def readyOf (cells : List eval.heap.Cell) (t : Usize) : Option Usize :=
  match cells[t.val]? with
  | some (.Ready v) => some v
  | _ => none

/-- The cell of an element of a list is a thunk. -/
def IsThunk (cells : List eval.heap.Cell) (t : Usize) : Prop :=
  (∃ e f, cells[t.val]? = some (.Pending e f)) ∨ ∃ v, cells[t.val]? = some (.Ready v)

/-- What a cell holds for the sweep: the places of its pending elements (for the value of a swept
place), its ready elements, and its instances. -/
def partsOf (cells : List eval.heap.Cell) (of_place : Bool) : eval.heap.Cell →
    List eval.outcome.Place × List Usize × List Usize
  | .List ts => ((if of_place then ts.val.filterMap (pendingOf cells) else []),
      ts.val.filterMap (readyOf cells), [])
  | .Inst j => ([], [], [j])
  | .Keyed rows => ([], [], rows.val.map (·.instance))
  | _ => ([], [], [])

theorem element_pending (heap : eval.heap.Heap) (t e f : Usize)
    (h : heap.cells.val[t.val]? = some (.Pending e f)) :
    eval.machine.element heap t = ok (.Pending e f) := by
  unfold eval.machine.element
  rw [given_index_cell heap t _ h]
  simp

theorem element_ready (heap : eval.heap.Heap) (t v : Usize)
    (h : heap.cells.val[t.val]? = some (.Ready v)) :
    eval.machine.element heap t = ok (.Ready v) := by
  unfold eval.machine.element
  rw [given_index_cell heap t _ h]
  simp

/-- The elements of a list of thunks from an index on, as the Rust adds them. -/
def listFrom (cells : List eval.heap.Cell) (ts : List Usize) (of_place : Bool) :
    List eval.outcome.Place × List Usize :=
  ((if of_place then ts.filterMap (pendingOf cells) else []), ts.filterMap (readyOf cells))

theorem list_parts_loop_spec (heap : eval.heap.Heap) (ts : Slice Usize) (of_place : Bool)
    (v : alloc.vec.Vec eval.outcome.Place) (v1 : alloc.vec.Vec Usize) (i : Usize)
    (hth : ∀ t ∈ ts.val, IsThunk heap.cells.val t) (hi : i.val ≤ ts.val.length)
    (hv : v.val.length + (ts.val.length - i.val) ≤ Usize.max)
    (hv1 : v1.val.length + (ts.val.length - i.val) ≤ Usize.max) :
    eval.machine.list_parts_loop heap ts of_place v v1 i ⦃ r =>
      r.1.val = v.val ++ (listFrom heap.cells.val (ts.val.drop i.val) of_place).1 ∧
      r.2.val = v1.val ++ (listFrom heap.cells.val (ts.val.drop i.val) of_place).2 ⦄ := by
  unfold eval.machine.list_parts_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.outcome.Place × alloc.vec.Vec Usize × Usize) =>
      ts.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ ts.val.length ∧
      q.1.val.length + (ts.val.length - q.2.2.val) ≤ Usize.max ∧
      q.2.1.val.length + (ts.val.length - q.2.2.val) ≤ Usize.max ∧
      q.1.val ++ (listFrom heap.cells.val (ts.val.drop q.2.2.val) of_place).1 =
        v.val ++ (listFrom heap.cells.val (ts.val.drop i.val) of_place).1 ∧
      q.2.1.val ++ (listFrom heap.cells.val (ts.val.drop q.2.2.val) of_place).2 =
        v1.val ++ (listFrom heap.cells.val (ts.val.drop i.val) of_place).2)
  · rintro ⟨a, b, j⟩ ⟨hj, ha, hb, hea, heb⟩
    simp only at hj ha hb hea heb ⊢
    unfold eval.machine.list_parts_loop.body
    by_cases hlt : j < Slice.len ts
    · have hj' : j.val < ts.val.length := by simpa using hlt
      simp only [hlt, ite_true]
      step as ⟨t, ht⟩
      have hmem : t ∈ ts.val := by rw [ht]; exact List.getElem_mem hj'
      have hdrop : ts.val.drop j.val = t :: ts.val.drop (j.val + 1) := by
        rw [List.drop_eq_getElem_cons hj', ht]
      rcases hth t hmem with ⟨e, f, hc⟩ | ⟨w, hc⟩
      · rw [element_pending heap t e f hc]
        simp only [bind_ok]
        by_cases hop : of_place = true
        · subst hop
          simp only [ite_true]
          step with alloc.vec.Vec.push_spec a ({ frame := f, expr := e } : eval.outcome.Place)
            (by omega) as ⟨a1, ha1⟩
          step as ⟨j1, hj1⟩
          have hl1 : a1.val.length = a.val.length + 1 := by rw [ha1]; simp
          refine ⟨by omega, by omega, by omega, ?_, ?_, by omega⟩
          · rw [ha1, ← hea, hdrop]
            simp [listFrom, pendingOf, hc, hj1]
          · rw [← heb, hdrop]
            simp [listFrom, readyOf, hc, hj1]
        · have hop' : of_place = false := by simpa using hop
          subst hop'
          simp only [Bool.false_eq_true, ite_false, bind_ok]
          step as ⟨j1, hj1⟩
          refine ⟨by omega, by omega, by omega, ?_, ?_, by omega⟩
          · rw [← hea, hdrop]
            simp [listFrom, hj1]
          · rw [← heb, hdrop]
            simp [listFrom, readyOf, hc, hj1]
      · rw [element_ready heap t w hc]
        simp only [bind_ok]
        step with alloc.vec.Vec.push_spec b w (by omega) as ⟨b1, hb1⟩
        step as ⟨j1, hj1⟩
        have hl1 : b1.val.length = b.val.length + 1 := by rw [hb1]; simp
        refine ⟨by omega, by omega, by omega, ?_, ?_, by omega⟩
        · rw [← hea, hdrop]
          simp [listFrom, pendingOf, hc, hj1]
        · rw [hb1, ← heb, hdrop]
          simp [listFrom, readyOf, hc, hj1]
    · have hj' : ts.val.length ≤ j.val := by simpa using hlt
      simp only [hlt, ite_false, spec_ok]
      have hjn : j.val = ts.val.length := by omega
      rw [hjn] at hea heb
      simp only [List.drop_length, listFrom, List.filterMap_nil, List.append_nil, ite_self] at hea heb
      exact ⟨hea, heb⟩
  · exact ⟨hi, hv, hv1, rfl, rfl⟩

theorem row_instances_loop_spec (rows : Slice eval.heap.Row) (instances : alloc.vec.Vec Usize)
    (i : Usize) (hi : i.val ≤ rows.val.length)
    (hv : instances.val.length + (rows.val.length - i.val) ≤ Usize.max) :
    eval.machine.row_instances_loop rows instances i ⦃ r =>
      r.val = instances.val ++ (rows.val.drop i.val).map (·.instance) ⦄ := by
  unfold eval.machine.row_instances_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => rows.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ rows.val.length ∧
      q.1.val.length + (rows.val.length - q.2.val) ≤ Usize.max ∧
      q.1.val ++ (rows.val.drop q.2.val).map (·.instance) =
        instances.val ++ (rows.val.drop i.val).map (·.instance))
  · rintro ⟨a, j⟩ ⟨hj, ha, hea⟩
    simp only at hj ha hea ⊢
    unfold eval.machine.row_instances_loop.body
    by_cases hlt : j < Slice.len rows
    · have hj' : j.val < rows.val.length := by simpa using hlt
      simp only [hlt, ite_true]
      step as ⟨r, hr⟩
      step with alloc.vec.Vec.push_spec a r.instance (by omega) as ⟨a1, ha1⟩
      step as ⟨j1, hj1⟩
      have hl1 : a1.val.length = a.val.length + 1 := by rw [ha1]; simp
      have hdrop : rows.val.drop j.val = r :: rows.val.drop (j.val + 1) := by
        rw [List.drop_eq_getElem_cons hj', hr]
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [← hea, hdrop, ha1, hj1]
      simp
    · have hj' : rows.val.length ≤ j.val := by simpa using hlt
      simp only [hlt, ite_false, spec_ok]
      have hjn : j.val = rows.val.length := by omega
      rw [hjn] at hea
      simpa using hea
  · exact ⟨hi, hv, rfl⟩

theorem parts_of_value_spec (heap : eval.heap.Heap) (x : Usize) (of_place : Bool)
    (cell : eval.heap.Cell) (hx : heap.cells.val[x.val]? = some cell)
    (hth : ∀ ts, cell = .List ts → ∀ t ∈ ts.val, IsThunk heap.cells.val t) :
    eval.machine.parts_of_value heap x of_place ⦃ r =>
      (r.places.val, r.values.val, r.instances.val) = partsOf heap.cells.val of_place cell ⦄ := by
  unfold eval.machine.parts_of_value
  rw [given_index_cell heap x _ hx]
  simp only [bind_ok]
  cases cell with
  | List ts =>
    dsimp only
    unfold eval.machine.list_parts
    have hlist := list_parts_loop_spec heap (alloc.vec.Vec.deref ts) of_place (alloc.vec.Vec.new eval.outcome.Place)
      (alloc.vec.Vec.new Usize) 0#usize (fun t ht => hth ts rfl t (by simpa [alloc.vec.Vec.deref] using ht)) (by simp) (by simp) (by simp)
    step with hlist as ⟨v, v1, h1, h2⟩
    simp only [alloc.vec.Vec.new, List.drop_zero, listFrom] at h1 h2
    simp [partsOf, h1, h2]
  | Inst j =>
    step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) j (by simp [alloc.vec.Vec.new]; scalar_tac) as ⟨v, hv⟩
    simp [partsOf, hv]
  | Keyed rows =>
    dsimp only
    have hrows := row_instances_loop_spec (alloc.vec.Vec.deref rows) (alloc.vec.Vec.new Usize)
      0#usize (by simp) (by simp)
    unfold eval.machine.row_instances
    step with hrows as ⟨v, hv⟩
    simp [partsOf, hv]
  | _ => simp [partsOf]

end Lemma.Machine
