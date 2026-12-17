module
public import Proofs.Heap.Mono

/-! **The growth of a heap relative to a list of objects** (`Grow`, Objects.lean), its
algebra (moved here from GivenObjects.lean, statements unchanged), low enough that the loop of the
search (`RustSearchLoop.lean`) counts its cells in this form: an object of the list is paid once,
whatever the number of steps that intern it. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Link.HeapSpec
open Lemma.Link.RoomLedger (SObj ObjRep)

/-- An object a heap holds is held by the same cell in a heap that extends it. -/
theorem RoomLedger.ObjRep.mono {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (he : HeapExtends h h') {i : Nat} {o : SObj} (hr : ObjRep nodes h i o) : ObjRep nodes h' i o := by
  cases o with
  | key k => exact heapExtends_path he hr
  | val v => exact heapExtends_value he hr
  | thunk t => exact heapExtends_thunk he hr
  | inst I => exact heapExtends_instance he hr
  | frame Φ => exact heapExtends_frame he hr
  | subj s => exact heapExtends_subject he hr
  | src s => exact heapExtends_source he hr
  | srcs ss => exact heapExtends_sources he hr

/-- One more object held, of the list. -/
theorem countP_succ_le {α : Type} {p q : α → Bool} :
    ∀ {S : List α}, (∀ y ∈ S, p y = true → q y = true) → ∀ {x : α}, x ∈ S → p x = false →
      q x = true → S.countP p + 1 ≤ S.countP q
  | [], _, _, hx, _, _ => by simp at hx
  | y :: S, hpq, x, hx, hpx, hqx => by
    have hS : ∀ z ∈ S, p z = true → q z = true := fun z hz => hpq z (List.mem_cons_of_mem _ hz)
    have hmono : S.countP p ≤ S.countP q := List.countP_mono_left fun z hz => hS z hz
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp only [List.countP_cons, hpx, hqx]
      simp
      omega
    · have ih := countP_succ_le hS hx' hpx hqx
      simp only [List.countP_cons]
      cases hpy : p y <;> cases hqy : q y
      · simp; omega
      · simp; omega
      · have := hpq y List.mem_cons_self hpy
        rw [hqy] at this
        cases this
      · simp; omega

/-- **An intern of an object of `S`**: the heap either stays, or grows by the one cell `id`, which
stands for `x`, and then the heap before did not hold `x`. So the cells it adds are within the
objects of `S` it newly holds. -/
theorem intern_held {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap} {id : Nat}
    {S : List SObj} {x : SObj} (hxS : x ∈ S) (hx : HeapExtends heap heap')
    (hcase : heap' = heap ∨ ∃ c, heap'.cells.val = heap.cells.val ++ [c] ∧ id = heap.cells.val.length)
    (hrep : ObjRep nodes heap' id x) (hfound : (∃ j, ObjRep nodes heap j x) → heap' = heap) :
    heap'.cells.val.length + held nodes heap S ≤ heap.cells.val.length + held nodes heap' S := by
  rcases hcase with rfl | ⟨c, hc, -⟩
  · exact le_refl _
  · have hlen : heap'.cells.val.length = heap.cells.val.length + 1 := by rw [hc]; simp
    have hnot : ¬ ∃ j, ObjRep nodes heap j x := by
      intro h
      have := hfound h
      subst this
      omega
    have hlt : held nodes heap S + 1 ≤ held nodes heap' S := by
      unfold held
      refine countP_succ_le (fun y _ hp => ?_) hxS (by simpa using hnot) (by simpa using ⟨id, hrep⟩)
      simp only [decide_eq_true_eq] at hp ⊢
      obtain ⟨j, hj⟩ := hp
      exact ⟨j, RoomLedger.ObjRep.mono hx hj⟩
    omega

theorem held_le (nodes : List ir.program.Node) (heap : eval.heap.Heap) (S : List SObj) :
    held nodes heap S ≤ S.length :=
  List.countP_le_length

theorem held_mono {nodes : List ir.program.Node} {h h' : eval.heap.Heap} (hx : HeapExtends h h')
    (S : List SObj) : held nodes h S ≤ held nodes h' S := by
  unfold held
  refine List.countP_mono_left fun x _ hp => ?_
  simp only [decide_eq_true_eq] at hp ⊢
  obtain ⟨j, hj⟩ := hp
  exact ⟨j, RoomLedger.ObjRep.mono hx hj⟩

theorem grow_refl (nodes : List ir.program.Node) (S : List SObj) (heap : eval.heap.Heap) :
    Grow nodes S 0 heap heap := by
  unfold Grow; omega

theorem grow_mono_c {nodes : List ir.program.Node} {S : List SObj} {c c' : Nat}
    {heap heap' : eval.heap.Heap} (h : Grow nodes S c heap heap') (hc : c ≤ c') :
    Grow nodes S c' heap heap' := by
  unfold Grow at h ⊢; omega

/-- Two growths in a row. -/
theorem grow_trans {nodes : List ir.program.Node} {S : List SObj} {c c' : Nat}
    {h1 h2 h3 : eval.heap.Heap} (h : Grow nodes S c h1 h2) (h' : Grow nodes S c' h2 h3) :
    Grow nodes S (c + c') h1 h3 := by
  unfold Grow at h h' ⊢; omega

/-- A heap that grows by at most `c` cells grows by at most `c` relative to any list of objects
(`held` only grows). -/
theorem grow_of_len {nodes : List ir.program.Node} {S : List SObj} {c : Nat}
    {heap heap' : eval.heap.Heap} (hx : HeapExtends heap heap')
    (hc : heap'.cells.val.length ≤ heap.cells.val.length + c) : Grow nodes S c heap heap' := by
  have := held_mono (nodes := nodes) hx S
  unfold Grow; omega

/-- A growth relative to `S` bounds the cells: at most `c` and the objects of `S`. -/
theorem grow_len {nodes : List ir.program.Node} {S : List SObj} {c : Nat}
    {heap heap' : eval.heap.Heap} (h : Grow nodes S c heap heap') :
    heap'.cells.val.length ≤ heap.cells.val.length + c + S.length := by
  have := held_le nodes heap' S
  unfold Grow at h; omega

/-- **The objects of `S` the heap does not hold yet**: what a growth relative to `S` may still add
besides its charge (`grow_len_unheld`). -/
noncomputable def unheld (nodes : List ir.program.Node) (heap : eval.heap.Heap) (S : List SObj) :
    Nat :=
  S.length - held nodes heap S

/-- A growth relative to `S` bounds the cells by `c` and the objects of `S` not held before. -/
theorem grow_len_unheld {nodes : List ir.program.Node} {S : List SObj} {c : Nat}
    {heap heap' : eval.heap.Heap} (h : Grow nodes S c heap heap') :
    heap'.cells.val.length ≤ heap.cells.val.length + c + unheld nodes heap S := by
  have := held_le nodes heap' S
  have := held_le nodes heap S
  unfold Grow at h; unfold unheld; omega

/-- With no objects a growth is a bound on the cells. -/
theorem grow_nil {nodes : List ir.program.Node} {c : Nat} {heap heap' : eval.heap.Heap} :
    Grow nodes [] c heap heap' ↔ heap'.cells.val.length ≤ heap.cells.val.length + c := by
  unfold Grow held; simp

/-- At most every object of `S` is not held. -/
theorem unheld_le_length (nodes : List ir.program.Node) (heap : eval.heap.Heap) (S : List SObj) :
    unheld nodes heap S ≤ S.length := by
  unfold unheld; omega

theorem unheld_nil (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    unheld nodes heap [] = 0 := by
  unfold unheld held; simp

/-- **Objects of `X` charged as cells**: a growth relative to `S ++ X` is a growth relative to `S`
with the objects of `X` among its cells. -/
theorem grow_drop {nodes : List ir.program.Node} {S X : List SObj} {c : Nat}
    {heap heap' : eval.heap.Heap} (hx : HeapExtends heap heap') (h : Grow nodes (S ++ X) c heap heap') :
    Grow nodes S (c + X.length) heap heap' := by
  have h1 := held_mono (nodes := nodes) hx X
  have h2 := held_le nodes heap' X
  unfold Grow at h ⊢
  unfold held at h h1 h2 ⊢
  rw [List.countP_append, List.countP_append] at h
  omega

/-- The objects not held of `S ++ X` are at most those of `S` and `X`. -/
theorem unheld_append_le (nodes : List ir.program.Node) (heap : eval.heap.Heap) (S X : List SObj) :
    unheld nodes heap (S ++ X) ≤ unheld nodes heap S + X.length := by
  have h1 := held_le nodes heap S
  unfold unheld held at *
  rw [List.countP_append, List.length_append]
  omega

end Lemma.Link
