module
public import Proofs.Heap.Intern

/-! Reconstruction of the admitted path heap when the runtime restarts evaluation. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution
open Lemma.eval

/-- Only path extensions may occur between the initial empty path and the
first cell allocated by evaluation. -/
def replayPath (h : heap.Heap) (cell : heap.Cell) : Result heap.Heap := do
  match cell with
  | .PathPush parent part =>
    let (_,next) ← cells.path_push h parent part
    ok next
  | _ => fail .panic

def requestHeap (h : heap.Heap) (paths : Nat) : Result heap.Heap := do
  let fresh ← heap.Heap.new
  ((h.cells.val.take paths).drop 1).foldlM replayPath fresh

/-- Replaying the distinct cells in insertion order recovers the physical
heap, including its hash slots. A request can reuse a prefix any number of times. -/
structure RequestPaths (h : heap.Heap) : Prop where
  valid : WfHeap [] h
  paths : ∀ c ∈ h.cells.val, c = .PathEnd ∨ ∃ p s, c = .PathPush p s
  args : h.args.val = []
  doubled : 4 * h.cells.val.length ≤ Usize.max →
    Lemma.Bytes.Doubled h.cells.val.length h.index.slots.val.length
  replay : requestHeap h h.cells.val.length = ok h

theorem requestPaths_new :
    heap.Heap.new ⦃ h => RequestPaths h ⦄ := by
  obtain ⟨h,call,entries,_,args,slots,valid⟩ := heap_new_spec
  rw [call,spec_ok]
  refine ⟨valid [],?_,args,?_,by simp [requestHeap,call,entries]; rfl⟩
  · intro c member
    exact .inl (by simpa [entries] using member)
  · simp [Lemma.Bytes.Doubled,entries,slots]

theorem RequestPaths.push {h : heap.Heap} (before : RequestPaths h)
    (parent : Usize) (part : heap.Seg) (inside : parent.val < h.cells.val.length)
    (room : h.cells.val.length + 2 ≤ Usize.max) :
    cells.path_push h parent part ⦃ r => RequestPaths r.2 ∧
      r.1.val < r.2.cells.val.length ∧ r.2.cells.val.length ≤ h.cells.val.length + 1 ⦄ := by
  obtain ⟨id,w,call,_,valid,size,⟨c,atId,view⟩,_,added⟩ :=
    heap_intern_spec h (.PathPush parent part) before.valid (fun bad => False.elim bad)
      room trivial (by simpa [draftParts] using inside) trivial trivial
  have push : cells.path_push h parent part = ok (id,w) := call
  rw [push,spec_ok]
  refine ⟨?_,lt_of_cell atId,size⟩
  rcases added with rfl | ⟨d,written,pos⟩
  · exact before
  have diff : w ≠ h := by
    intro same
    have := congrArg List.length written
    simp [same] at this
  have count : w.cells.val.length = h.cells.val.length + 1 := by simp [written]
  have args : w.args.val = [] := by
    rcases intern_args before.valid.inv.index room call with same | ⟨ix,x,out,place,eq⟩
    · exact (diff same).elim
    simp only [heap.Heap.place,ok.injEq,Prod.mk.injEq] at place
    rw [eq,← place.2]
    exact before.args
  have doubled : 4 * w.cells.val.length ≤ Usize.max →
      Lemma.Bytes.Doubled w.cells.val.length w.index.slots.val.length := by
    intro small
    obtain ⟨r,returned,_,growth,_⟩ := spec_imp_exists (Lemma.Bytes.intern_slots_spec h
      (.PathPush parent part) before.valid.inv.index before.valid.inv.few room trivial)
    obtain rfl := ok_injective (returned.symm.trans call)
    have := before.valid.inv.index.1
    rw [count]
    exact (before.doubled (by omega)).add (by omega) (growth.resolve_left diff) (by omega)
  rw [written,pos,List.getElem?_append_right (le_refl _),Nat.sub_self,
    List.getElem?_cons_zero,Option.some.injEq] at atId
  subst d
  have draft := (view_eq_ok_iff _ _ _).mp view
  cases c <;> simp only [CellDraft] at draft
  obtain ⟨rfl,rfl⟩ := draft
  refine ⟨valid,?_,args,doubled,?_⟩
  · intro c member
    rw [written,List.mem_append,List.mem_singleton] at member
    rcases member with left | rfl
    · exact before.paths c left
    · exact .inr ⟨_,_,rfl⟩
  obtain ⟨fresh,start,_⟩ := spec_imp_exists requestPaths_new
  have replay := before.replay
  simp only [requestHeap,start,bind_ok,List.take_length] at replay ⊢
  rw [written,List.drop_append_of_le_length (by omega : 1 ≤ h.cells.val.length),
      List.foldlM_append,replay]
  simp [replayPath,push]

theorem RequestPaths.of_prefix {h : heap.Heap} (before : RequestPaths h)
    (segs : Slice heap.Seg) (count : Usize) (len : count.val ≤ segs.val.length)
    (room : h.cells.val.length + count.val < Usize.max) :
    cells.path_of_prefix h segs count ⦃ r => RequestPaths r.2 ∧
      r.1.val < r.2.cells.val.length ∧ r.2.cells.val.length ≤ h.cells.val.length + count.val ⦄ := by
  unfold cells.path_of_prefix cells.path_of_prefix_loop
  apply loop.spec_decr_nat
    (measure := fun (q : heap.Heap × Usize × Usize) => count.val - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ count.val ∧ RequestPaths q.1 ∧
      q.2.1.val < q.1.cells.val.length ∧ q.1.cells.val.length ≤ h.cells.val.length + q.2.2.val)
  · rintro ⟨w,parent,i⟩ ⟨le,paths,inside,bound⟩
    dsimp only at le paths inside bound ⊢
    unfold cells.path_of_prefix_loop.body
    by_cases more : i < count
    · have lt : i.val < count.val := by simpa using more
      simp only [more,↓reduceIte]
      step as ⟨part,get⟩
      refine spec_bind (paths.push parent part inside (by omega)) ?_
      rintro ⟨id,dst⟩ ⟨next,found,growth⟩
      dsimp only at next found growth
      step as ⟨j,inc⟩
      exact ⟨by omega,next,found,by omega,by omega⟩
    · simp only [more,↓reduceIte,spec_ok]
      exact ⟨paths,inside,by omega⟩
  · exact ⟨by simp,before,by simpa using lt_of_cell before.valid.pathEnd,by simp⟩

theorem RequestPaths.restore {h w : heap.Heap} (before : RequestPaths h)
    (ext : HeapExtends h w) : requestHeap w h.cells.val.length = ok h := by
  have same := before.replay
  obtain ⟨tail,eq⟩ := ext.cells
  simpa only [requestHeap,← eq,List.take_left,List.take_length] using same

end Lemma.Ir.Execution
