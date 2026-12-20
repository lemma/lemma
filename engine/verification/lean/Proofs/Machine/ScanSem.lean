module
public import Proofs.Machine.ScanAbsorb
public import Proofs.Machine.Parts
public import Proofs.Machine.Found
public import Proofs.Steps.ListsHeapFun
public import Specification.Link.Steps
public import Proofs.CommonRust
public import Proofs.Plan.TypingMachineFun

/-! The ids that a value of the heap reaches through the ready
elements of its lists (`ReadyReach`), and how they stand for `Inside` of the Lean. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- The ready elements of the list that a cell is, as ids. -/
def readyKidsOf (heap : eval.heap.Heap) (y : Usize) : List Usize :=
  match heap.cells.val[y.val]? with
  | some c => (partsOf heap false c).2.1
  | none => []

/-- The instances that a cell holds, as ids. -/
def heldInstsOf (heap : eval.heap.Heap) (y : Usize) : List Usize :=
  match heap.cells.val[y.val]? with
  | some c => (partsOf heap false c).2.2
  | none => []

/-- The ids that are the value or are ready elements of lists reached from it. -/
inductive ReadyReach (heap : eval.heap.Heap) (x : Usize) : Usize → Prop where
  | refl : ReadyReach heap x x
  | step {y k : Usize} (h : ReadyReach heap x y) (hk : k ∈ readyKidsOf heap y) : ReadyReach heap x k

theorem scan_rowsRep_mem_left {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {vs : List Nat} {rows : List eval.heap.Row} {rl : List (Instance × List Value)}
    (h : RowsRep nodes heap vs rows rl) {r : eval.heap.Row} (hr : r ∈ rows) :
    ∃ I ks, (I, ks) ∈ rl ∧ InstanceRep nodes heap r.instance.val I := by
  induction rows generalizing rl with
  | nil => simp at hr
  | cons r0 rs ih =>
    cases h with
    | cons hi _ hk hrest =>
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨_, _, List.mem_cons_self, hi⟩
      · obtain ⟨I, ks, hm, hI⟩ := ih hrest hr
        exact ⟨I, ks, List.mem_cons_of_mem _ hm, hI⟩

theorem scan_rowsRep_mem_right {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {vs : List Nat} {rows : List eval.heap.Row} {rl : List (Instance × List Value)}
    (h : RowsRep nodes heap vs rows rl) {I : Instance} {ks : List Value} (hr : (I, ks) ∈ rl) :
    ∃ r ∈ rows, InstanceRep nodes heap r.instance.val I := by
  induction rl generalizing rows with
  | nil => simp at hr
  | cons p rest ih =>
    cases h with
    | cons hi _ hk hrest =>
      rcases List.mem_cons.mp hr with h | hr
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, List.mem_cons_self, hi⟩
      · obtain ⟨r, hm, hI⟩ := ih hrest hr
        exact ⟨r, List.mem_cons_of_mem _ hm, hI⟩

/-- The ready elements of a list are values. -/
theorem kids_rep {nodes : List ir.program.Node} {heap : eval.heap.Heap} {y : Usize}
    {w : Value} (h : ValueRep nodes heap y.val w) {k : Usize} (hk : k ∈ readyKidsOf heap y) :
    ∃ ts w', w = .list ts ∧ Thunk.ready w' ∈ ts ∧ ValueRep nodes heap k.val w' := by
  cases h with
  | list hc _ ht =>
    simp only [readyKidsOf, hc, partsOf, List.mem_filterMap] at hk
    obtain ⟨t, htv, hr⟩ := hk
    have hcell : heap.cells.val[t.val]? = some (.Ready k) := by
      unfold readyOf at hr
      cases hx : heap.cells.val[t.val]? with
      | none => simp [hx] at hr
      | some c =>
        cases c <;> simp [hx] at hr
        rw [hr]
    obtain ⟨th, hth, hrep⟩ := Lemma.Link.QuerySearch.forall₂_mem_left ht
      (show t.val ∈ spanIds heap _ from List.mem_map.mpr ⟨t, htv, rfl⟩)
    cases hrep with
    | ready hc' hv =>
      rw [hcell] at hc'
      cases hc'
      exact ⟨_, _, rfl, hth, hv⟩
    | pending hc' he hf =>
      rw [hcell] at hc'
      cases hc'
  | _ => simp_all [readyKidsOf, partsOf]

theorem kids_lt {nodes : List ir.program.Node} {heap : eval.heap.Heap} {y : Usize}
    {w : Value} (h : ValueRep nodes heap y.val w) {k : Usize} (hk : k ∈ readyKidsOf heap y) :
    k.val < heap.cells.val.length := by
  obtain ⟨_, _, _, _, hv⟩ := kids_rep h hk
  exact Lemma.Link.ValueRep.lt hv

/-- The instances that a value holds are instances of the heap. -/
theorem insts_rep {nodes : List ir.program.Node} {heap : eval.heap.Heap} {y : Usize}
    {w : Value} (h : ValueRep nodes heap y.val w) {j : Usize} (hj : j ∈ heldInstsOf heap y) :
    ∃ I, InstanceRep nodes heap j.val I ∧
      (w = .inst I ∨ ∃ rl ks, w = .keyed rl ∧ (I, ks) ∈ rl) := by
  cases h with
  | inst hc hi =>
    simp only [heldInstsOf, hc, partsOf, List.mem_singleton] at hj
    subst hj
    exact ⟨_, hi, Or.inl rfl⟩
  | keyed hc _ _ hr =>
    simp only [heldInstsOf, hc, partsOf, List.mem_map] at hj
    obtain ⟨r, hrm, rfl⟩ := hj
    obtain ⟨I, ks, hm, hI⟩ := scan_rowsRep_mem_left hr hrm
    exact ⟨I, hI, Or.inr ⟨_, ks, rfl, hm⟩⟩
  | _ => simp_all [heldInstsOf, partsOf]

/-- What is reached is inside the value. -/
theorem reach_inside {nodes : List ir.program.Node} {heap : eval.heap.Heap} {x : Usize}
    {v : Value} (hx : ValueRep nodes heap x.val v) {y : Usize} (h : ReadyReach heap x y) :
    ∃ w, ValueRep nodes heap y.val w ∧ Inside v w := by
  induction h with
  | refl => exact ⟨v, hx, .refl⟩
  | step _ hk ih =>
    obtain ⟨w, hw, hin⟩ := ih
    obtain ⟨ts, w', rfl, hts, hv⟩ := kids_rep hw hk
    exact ⟨w', hv, .ready hin hts rfl⟩

/-- What is inside the value is reached, or is an instance of a row of a table that is reached. -/
theorem inside_reach {nodes : List ir.program.Node} {heap : eval.heap.Heap} {x : Usize}
    {v : Value} (hx : ValueRep nodes heap x.val v) {w : Value} (h : Inside v w) :
    (∃ y, ReadyReach heap x y ∧ ValueRep nodes heap y.val w) ∨
      ∃ J, w = .inst J ∧ ∃ y j, ReadyReach heap x y ∧ j ∈ heldInstsOf heap y ∧
        InstanceRep nodes heap j.val J := by
  induction h with
  | refl => exact Or.inl ⟨x, .refl, hx⟩
  | ready h ht hr ih =>
    rcases ih with ⟨y, hy, hv⟩ | ⟨J, hJ, -⟩
    · cases hv with
      | list hc _ hth =>
        obtain ⟨id, hid, hrep⟩ := Lemma.Ir.FFold.forall₂_right_mem hth (hr ▸ ht)
        obtain ⟨t, htv, rfl⟩ := List.mem_map.mp (show id ∈ (spanOf heap.ids.val _).map (·.val) from hid)
        cases hrep with
        | ready hc' hv' =>
          refine Or.inl ⟨_, .step hy ?_, hv'⟩
          simp only [readyKidsOf, hc, partsOf, List.mem_filterMap]
          exact ⟨t, htv, by simp [readyOf, hc']⟩
    · cases hJ
  | row h hr ih =>
    rcases ih with ⟨y, hy, hv⟩ | ⟨J, hJ, -⟩
    · cases hv with
      | keyed hc _ _ hrows =>
        obtain ⟨r, hrm, hI⟩ := scan_rowsRep_mem_right hrows hr
        refine Or.inr ⟨_, rfl, y, r.instance, hy, ?_, hI⟩
        simp only [heldInstsOf, hc, partsOf, List.mem_map]
        exact ⟨r, hrm, rfl⟩
    · cases hJ

/-- An instance of the heap that a reached cell holds is inside the value. -/
theorem reach_inst_inside {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {x : Usize} {v : Value} (hx : ValueRep nodes heap x.val v) {y j : Usize}
    (hy : ReadyReach heap x y) (hj : j ∈ heldInstsOf heap y) {J : Instance}
    (hJ : InstanceRep nodes heap j.val J) : Inside v (.inst J) := by
  obtain ⟨w, hw, hin⟩ := reach_inside hx hy
  obtain ⟨I, hI, hcase⟩ := insts_rep hw hj
  have hIJ := instanceFun hI J hJ
  subst hIJ
  rcases hcase with rfl | ⟨rl, ks, rfl, hm⟩
  · exact hin
  · exact .row hin hm

end Lemma.Machine
