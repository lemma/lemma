module
public import Proofs.Steps.GrowWalk
public import Proofs.Steps.ListsIntern

/-! sl-run-16: the cells of a ready thunk and of a list value (`thunk_ready`, `value_list`),
relative to the object each interns. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link

open Lemma.Ir Lemma.Link.Lists
open Lemma.Link.RoomLedger (SObj ObjRep)

/-- **The raises of reading a supplied value** of the member of type `Tm` in the frame `Φ`: the
subject of the frame, and the source of `shape Tm`, `withinExactLimit mul` and
`withinExactLimit pow` with the violation of each. -/
def givenRaises (c : Ctx) (Φ : Frame) (Tm : Ty) : List SObj :=
  [.subj (c.subject Φ),
    .src ⟨c.subject Φ, .shape Tm⟩, .srcs [⟨c.subject Φ, .shape Tm⟩],
    .src ⟨c.subject Φ, .withinExactLimit .mul⟩, .srcs [⟨c.subject Φ, .withinExactLimit .mul⟩],
    .src ⟨c.subject Φ, .withinExactLimit .pow⟩, .srcs [⟨c.subject Φ, .withinExactLimit .pow⟩]]

theorem givenRaises_length (c : Ctx) (Φ : Frame) (Tm : Ty) : (givenRaises c Φ Tm).length = 7 := rfl

/-- The raise of `shape Tm`, `withinExactLimit mul` or `withinExactLimit pow` has its objects in
`givenRaises`. -/
theorem raiseObjs_sub_givenRaises (c : Ctx) (Φ : Frame) (Tm : Ty) {r : Requirement}
    (hr : r = .shape Tm ∨ r = .withinExactLimit .mul ∨ r = .withinExactLimit .pow) :
    ∀ x ∈ raiseObjs c Φ r, x ∈ givenRaises c Φ Tm := by
  rcases hr with rfl | rfl | rfl <;> simp [raiseObjs, reqInterns, givenRaises]

/-- `held` of a concatenation. -/
theorem held_append (nodes : List ir.program.Node) (heap : eval.heap.Heap) (S R : List SObj) :
    held nodes heap (S ++ R) = held nodes heap S + held nodes heap R := by
  unfold held; exact List.countP_append

/-- **A growth of no cell relative to `S ++ R` is a growth of at most `|R|` cells relative to
`S`.** -/
theorem grow_flat_of_append {nodes : List ir.program.Node} {S R : List SObj}
    {heap heap' : eval.heap.Heap} (h : Grow nodes (S ++ R) 0 heap heap') :
    Grow nodes S R.length heap heap' := by
  unfold Grow at h ⊢
  rw [held_append, held_append] at h
  have := held_le nodes heap' R
  omega

/-- A run of a function of the reading that adds no cell besides the objects of `X`. -/
def ReadsGrow (nodes : List ir.program.Node) (heap : eval.heap.Heap) (X : List SObj)
    {α : Type} (run : Result (α × eval.heap.Heap)) : Prop :=
  ∀ st heap', run = .ok (st, heap') → ∀ S : List SObj, (∀ x ∈ X, x ∈ S) →
    Grow nodes S 0 heap heap'


/-- `thunk_ready` of a value: no cell besides its ready thunk. -/
theorem thunk_ready_grow {nodes : List ir.program.Node} (heap : eval.heap.Heap) (v : Usize)
    (x : Value) {S : List SObj} (hwf : WfHeap nodes heap)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) (hv : ValueRep nodes heap v.val x)
    (hS : SObj.thunk (.ready x) ∈ S) :
    eval.cells.thunk_ready heap v ⦃ r => Grew nodes heap r.2 1 ∧
      ThunkRep nodes r.2 r.1.val (.ready x) ∧ Grow nodes S 0 heap r.2 ⦄ := by
  unfold eval.cells.thunk_ready
  apply spec_mono (Apply.intern_grew_case heap (.Ready v) hwf (fun h => False.elim h) hroom
    (by simpa [draftParts] using value_lt hv) trivial trivial trivial trivial)
  rintro r ⟨hg, ⟨c, hc, hv'⟩, hcase⟩
  have hrep : ThunkRep nodes r.2 r.1.val (.ready x) := (thunkRep_iff_view hc hv').mpr (repMono hg.1 hv)
  exact ⟨hg, hrep, grow_of_one hg.2.1 hg.1 hcase (o := .thunk (.ready x)) hrep hS⟩

/-- `value_list` of thunks: no cell besides the list. -/
theorem value_list_grow {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (thunks : alloc.vec.Vec Usize) (ts : List Ir.Thunk) {S : List SObj} (hwf : WfHeap nodes heap)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) (hl30 : thunks.val.length ≤ 2 ^ 30)
    (hts : List.Forall₂ (ThunkRep nodes heap) (ids thunks) ts)
    (hS : SObj.val (.list ts) ∈ S) :
    eval.cells.value_list heap thunks ⦃ r => Grew nodes heap r.2 1 ∧
      ValueRep nodes r.2 r.1.val (.list ts) ∧ Grow nodes S 0 heap r.2 ⦄ := by
  unfold eval.cells.value_list
  apply spec_mono (Apply.intern_grew_case heap (.List (alloc.vec.Vec.deref thunks)) hwf
    (fun h => False.elim h) hroom (fun j hj => forall₂_lt (fun _ _ h => thunk_lt h) hts j
      (by simpa [draftParts, ids, alloc.vec.Vec.deref] using hj)) trivial trivial trivial
    (by simpa [DraftSmall, alloc.vec.Vec.deref] using hl30))
  rintro r ⟨hg, ⟨c, hc, hv⟩, hcase⟩
  have hrep : ValueRep nodes r.2 r.1.val (.list ts) := (valueRep_iff_view hc hv).mpr (by
    simpa [ValueDraftRep, ids, alloc.vec.Vec.deref] using thunksMono hg.1 hts)
  exact ⟨hg, hrep, grow_of_one hg.2.1 hg.1 hcase (o := .val (.list ts)) hrep hS⟩

end Lemma.Link
