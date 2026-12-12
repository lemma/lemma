module
public import Proofs.Steps.GivenOps
public import Proofs.Steps.ListsMono
public import Proofs.Query.RoomLedgerStep
public import Proofs.Steps.GrowBase

/-! sl-run-6, decision A, the base: **the objects a heap holds**, and the intern of an object.
(sl-run-7: the objects are those of the ledger, `RoomLedger.SObj`, so that the violations a reading
raises are objects too; the growth of a heap relative to a list of objects, `Grow`, and the new
objects of the ledger (`NewObjs`) as such a growth.)

The heap is hash-consed and canonical (`WfHeap`: a key, a value, a thunk, an instance, a frame has
at most one cell). So the cells of a heap that stand for the objects of a finite list `S` are at
most `|S|` (`held_le`), and `held` only grows with the heap (`held_mono`). An intern of an object of
`S` adds a cell only when the heap did not hold that object, and then holds it
(`intern_held`): `|heap'| + held heap ≤ |heap| + held heap'`. Summed over a run, the cells such
interns add are at most `|S|`, once, whatever the number of steps (the telescoping the ledger
needs). `path_push_held` is the instance for a path (a key of the request and its rows). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine Classical
open Lemma.Link.RoomLedger (SObj ObjRep objRep_inj)
open Lemma.Link.QueryWorld (objRep_mono objRep_lt NewObjs)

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
      exact ⟨j, objRep_mono hx hj⟩
    omega

/-- **`path_push` of a key of `S`**: as `gv_path_push`, and the cells it adds are within the
objects of `S` it newly holds. -/
theorem path_push_held {nodes : List ir.program.Node} (hI : GvInternAt nodes) {heap : eval.heap.Heap}
    {p : Usize} {s : eval.heap.Seg} {k : Key} {g : Segment} {S : List SObj}
    (hw : WfHeap nodes heap) (hr : heap.cells.val.length + 2 ≤ Usize.max)
    (hp : PathRep heap p.val k) (hs : SegRep s g) (hS : SObj.key (k ++ [g]) ∈ S) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.cells.path_push heap p s = .ok (id, heap') ∧
      HeapExtends heap heap' ∧ WfHeap nodes heap' ∧ PathRep heap' id.val (k ++ [g]) ∧
      heap'.cells.val.length + held nodes heap S ≤ heap.cells.val.length + held nodes heap' S := by
  unfold eval.cells.path_push
  obtain ⟨id, heap', hint, hext, -, hwf, ⟨c, hc, hv⟩, hcase, hfound⟩ :=
    hI heap (.PathPush p s) hw hr (by simp [HeapSpec.draftParts]; exact Lists.path_lt hp)
      (by simp [HeapSpec.DraftValid]) (by simp [HeapSpec.DraftInRange])
      (by simp [HeapSpec.KeysFit])
  have hrep : PathRep heap' id.val (k ++ [g]) :=
    (HeapSpec.pathRep_iff_view hc hv).mpr ⟨k, g, rfl, Lists.pathMono hext hp, hs⟩
  refine ⟨id, heap', hint, hext, hwf, hrep, intern_held hS hext ?_ hrep ?_⟩
  · rcases hcase with h | ⟨c', h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨c', h1, h2⟩
  · rintro ⟨j, hj⟩
    have hj' : PathRep heap j (k ++ [g]) := hj
    generalize hkg : k ++ [g] = kk at hj'
    cases hj' with
    | nil h0 => simp at hkg
    | @push i' p' s' k' g' hj2 hp' hs' =>
      obtain ⟨hk, hg⟩ := List.append_inj' hkg rfl
      simp only [List.cons.injEq, and_true] at hg
      subst hk hg
      have hpp : p' = p := UScalar.eq_of_val_eq (hw.2.2.1 _ _ _ hp' hp)
      have hss := HeapSpec.seg_ext hs' hs
      subst hpp hss
      exact hfound ⟨j, _, hj2, (HeapSpec.view_eq_ok_iff _ _ _).mpr (by simp [HeapSpec.CellDraft])⟩

/-! ## The growth of a heap relative to a list of objects (sl-run-7, decision A) -/

/-- Distinct members of `S` that satisfy `q` are at most `S.countP q`. -/
theorem nodup_length_le_countP {α : Type} {os S : List α} {q : α → Bool} (hn : os.Nodup)
    (hs : ∀ o ∈ os, o ∈ S ∧ q o = true) : os.length ≤ S.countP q := by
  rw [List.countP_eq_length_filter]
  exact (hn.subperm fun o ho => List.mem_filter.mpr (hs o ho)).length_le

/-- `S.countP p + S.countP (q ∧ ¬ p) = S.countP q` when `p` implies `q` on `S`. -/
theorem countP_split {α : Type} {p q : α → Bool} : ∀ {S : List α}, (∀ y ∈ S, p y = true → q y = true) →
    S.countP p + S.countP (fun y => q y && !p y) = S.countP q
  | [], _ => by simp
  | y :: S, h => by
    have ih := countP_split (S := S) fun z hz => h z (List.mem_cons_of_mem _ hz)
    have hy := h y List.mem_cons_self
    simp only [List.countP_cons]
    cases hp : p y <;> cases hq : q y <;> simp_all <;> omega

/-- **New objects of `S` are a growth of no cell**: a heap whose new cells stand for distinct
objects of `S` that the heap before did not hold (`NewObjs`, the form of the ledger) grows by no
cell relative to `S`. -/
theorem grow_of_newObjs {nodes : List ir.program.Node} {S : List SObj}
    {heap heap' : eval.heap.Heap} (hx : HeapExtends heap heap')
    (hn : NewObjs nodes (· ∈ S) heap heap') : Grow nodes S 0 heap heap' := by
  obtain ⟨os, hnd, hS, hheld, hnew, hlen⟩ := hn
  have hsplit := countP_split (S := S) (p := fun x => decide (∃ j, ObjRep nodes heap j x))
    (q := fun x => decide (∃ j, ObjRep nodes heap' j x)) (fun y _ hp => by
      simp only [decide_eq_true_eq] at hp ⊢
      obtain ⟨j, hj⟩ := hp
      exact ⟨j, objRep_mono hx hj⟩)
  have hos := nodup_length_le_countP (S := S)
    (q := fun y => decide (∃ j, ObjRep nodes heap' j y) && !decide (∃ j, ObjRep nodes heap j y))
    hnd fun o ho => ⟨hS o ho, by
      have h1 := hheld o ho
      have h2 : ¬ ∃ j, ObjRep nodes heap j o := fun ⟨j, hj⟩ => hnew o ho j hj
      simp [h1, h2]⟩
  unfold Grow held
  omega

/-- **Interning one object of `S`** as the ledger states it (`newObjs_one`): no cell relative to
`S`. -/
theorem grow_of_one {nodes : List ir.program.Node} {S : List SObj} {heap heap' : eval.heap.Heap}
    (hw' : WfHeap nodes heap') (hx : HeapExtends heap heap') {id : Nat}
    (hcase : heap' = heap ∨
      ∃ c, heap'.cells.val = heap.cells.val ++ [c] ∧ id = heap.cells.val.length)
    {o : SObj} (ho : ObjRep nodes heap' id o) (hoS : o ∈ S) : Grow nodes S 0 heap heap' := by
  obtain ⟨os, hnd, hX, h1, h2, h3⟩ := QueryWorld.newObjs_one hw' hx hcase ho
  exact grow_of_newObjs hx ⟨os, hnd, fun x hx' => (hX x hx') ▸ hoS, h1, h2, h3⟩

end Lemma.Link
