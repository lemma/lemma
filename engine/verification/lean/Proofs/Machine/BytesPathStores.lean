module
public import Proofs.Machine.BytesStoreRun

/-! The cell count at the exit of a path loop pays for every intermediate
push. A repeated prefix takes the hit branch without growing the stores. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.eval.heap Lemma.eval.query.canon

namespace Lemma.Machine.GlobalBytes

def EmptyInstance (h : Heap) (d p id : Usize) (hv : Heap) :=
  eval.cells.make_instance h d p (alloc.vec.Vec.new _) = ok (id,hv) ∧
  DraftCall h (.Instance d p (alloc.vec.Vec.deref (alloc.vec.Vec.new _))) id hv

theorem emptyInstance {h d p id hv}
    (call : eval.cells.make_instance h d p (alloc.vec.Vec.new _) = ok (id,hv))
    (bytes : HeapBytes hv) : EmptyInstance h d p id hv :=
  ⟨call,draftCall call (storePrefix (heapExtends_refl _) bytes)⟩

abbrev PathWrite (h : Heap) (p : Usize) (seg : Seg) (key : Usize) (hv : Heap) :=
  DraftCall h (.PathPush p seg) key hv

theorem pathStore {h p seg key hv}
    (call : eval.cells.path_push h p seg = ok (key,hv)) (cap : hv.cells.val.length ≤ 2^55) :
    PathWrite h p seg key hv := by
  apply scalarDraft call cap
  intro before c placed step
  cases Result.ok_injective step
  rfl

abbrev PathCursor := Heap × Usize × Usize

abbrev pathBody (segs : Slice Seg) (z : PathCursor) :=
  path_of_loop.body segs z.1 z.2.1 z.2.2

def PathTurn (segs : Slice Seg) (z : PathCursor) (step : ControlFlow PathCursor (Usize × Heap)) :=
  match step with
  | .done result => ¬ z.2.2 < segs.len ∧ result = (z.2.1,z.1)
  | .cont next => ∃ seg, segs.index_usize z.2.2 = ok seg ∧
      PathWrite z.1 z.2.1 seg next.2.1 next.1 ∧ z.2.2 + 1#usize = ok next.2.2

def PathBuilt (h : Heap) (segs : Slice Seg) (id : Usize) (hv : Heap) :=
  path_of h segs = ok (id,hv) ∧
  History (pathBody segs) (PathTurn segs) (h,0#usize,0#usize) (id,hv)

theorem pathBuiltWith {h segs id hv} (call : path_of h segs = ok (id,hv))
    (cap : hv.cells.val.length ≤ 2^55 ∨ hv = h) : PathBuilt h segs id hv := by
  refine ⟨call,?_⟩
  let trace := History (pathBody segs) (PathTurn segs)
  let bound := max (2^55) h.cells.val.length
  have limit : hv.cells.val.length ≤ bound := by
    rcases cap with le | rfl
    · exact le.trans (le_max_left ..)
    exact le_max_right ..
  suffices ∀ y, loop (pathBody segs) (h,0#usize,0#usize) = ok y →
      y.2.cells.val.length ≤ bound → trace (h,0#usize,0#usize) y from this _ call limit
  intro y run
  refine QueryCanon.loop_ok_inv
    (fun z => h.cells.val.length ≤ z.1.cells.val.length ∧
      ∀ y, z.1.cells.val.length ≤ bound → trace z y → trace (h,0#usize,0#usize) y)
    (fun y => y.2.cells.val.length ≤ bound → trace (h,0#usize,0#usize) y)
    ?_ ⟨le_rfl,fun _ _ path => path⟩ run
  rintro ⟨a,p,i⟩ ⟨len,pre⟩ r eq
  have body := eq
  simp only [pathBody,path_of_loop.body] at body
  split at body
  · obtain ⟨seg,read,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨k,b⟩,push,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have grow := Replay.intern_ok_len push
    refine ⟨len.trans grow,?_⟩
    intro y le rest
    refine pre y (grow.trans le) (.more eq ⟨seg,read,?_,inc⟩ rest)
    change b.cells.val.length ≤ bound at le
    change h.cells.val.length ≤ a.cells.val.length at len
    by_cases small : b.cells.val.length ≤ 2^55
    · exact pathStore push small
    have result := Replay.intern_ok_shape push
    rcases result with hit | ⟨-,more,-⟩
    · exact ⟨push,.inl hit,push,.inl hit⟩
    unfold bound at le
    omega
  · rename_i done
    cases Result.ok_injective body
    exact fun bound => pre _ bound (.stop eq ⟨done,rfl⟩)

theorem pathBuilt {h segs id hv} (call : path_of h segs = ok (id,hv))
    (cap : hv.cells.val.length ≤ 2^55) : PathBuilt h segs id hv :=
  pathBuiltWith call (.inl cap)

end Lemma.Machine.GlobalBytes
