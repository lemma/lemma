module
public import Proofs.Steps.CursorBase
public import Proofs.Machine.BytesCompare
public import Proofs.Machine.BytesPayload

/-! A scalar owns its text or large number. Each key occurrence builds
its own payload, even when two positions read the same heap cell. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Link Lemma.Proofs
open Lemma.eval.orders Lemma.eval.keyed

namespace Lemma.Machine.GlobalBytes

def ScalarValid : primitives.Sc → Prop
  | .Num r | .Ratio r => Rational.Valid r
  | .Bool _ | .Text _ => True

def ScalarRead (h : eval.heap.Heap) (i : Usize) (o : Option primitives.Sc) :=
  sc_of h i = ok o ∧ (∀ x, o = some x → ScalarValid x) ∧
  ∃ c, h.cells.val[i.val]? = some c ∧
    match c with
    | .Num n | .Amount n _ => ∃ r, NumberRead h n r
    | .Text s => ∃ xs w, h.words_of s = ok xs ∧ eval.copies.copy_words xs = ok w ∧
        w.val = xs.val ∧ CountedPushPath (copyBody xs) xs.val.length wordBytes (alloc.vec.Vec.new _) w
    | _ => True

theorem readValid {h : eval.heap.Heap} {n r}
    (valid : ∃ q, NumberRep h n q ∧ Rational.Valid q) (call : h.rational n = ok r) :
    Rational.Valid r := by
  obtain ⟨q,rep,good⟩ := valid
  rwa [spec_at (rational_spec h rep) call]

theorem scalarRead {nodes h i o} (wf : WfHeap nodes h) (small : CellsSmall h)
    (call : sc_of h i = ok o) : ScalarRead h i o := by
  refine ⟨call,?_⟩
  unfold sc_of at call
  obtain ⟨c,idx,call⟩ := (bind_eq_ok ..).mp call
  have pos := QueryCanon.vec_index_eq_ok idx
  have valid := wf.inv.valid _ _ pos
  have size := small _ (List.mem_of_getElem? pos)
  refine And.intro ?_ ⟨c,pos,?_⟩
  · intro x eq
    subst o
    cases c <;> try cases Result.ok_injective call
    case Bool.refl => trivial
    case' Amount n m => cases m
    all_goals
      first
      | obtain ⟨r,get,done⟩ := (bind_eq_ok ..).mp call
        cases Option.some.inj (Result.ok_injective done)
        exact readValid valid get
      | obtain ⟨xs,-,call⟩ := (bind_eq_ok ..).mp call
        obtain ⟨w,-,done⟩ := (bind_eq_ok ..).mp call
        cases Option.some.inj (Result.ok_injective done)
        trivial
  · cases c <;> try trivial
    case' Amount n m => cases m
    case Text s =>
      obtain ⟨xs,read,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨w,copy,-⟩ := (bind_eq_ok ..).mp call
      obtain ⟨inside,eq⟩ := (range_of_eq_ok_iff h.words s xs).mp read
      have le : xs.val.length ≤ 2^32 := by
        rw [eq,spanOf_length inside]
        exact Nat.le_of_lt (show s.len.val < 2^32 from size)
      exact ⟨xs,w,read,copy,by have eq := spec_at (kd_copy_words_spec xs) copy; exact eq,
        copyPath le (by decide) copy⟩
    all_goals
      obtain ⟨r,get,-⟩ := (bind_eq_ok ..).mp call
      exact ⟨r,numberRead valid get⟩

abbrev scalarBody (h : eval.heap.Heap) (keys : Slice Usize) (z : RawCursor primitives.Sc) :=
  scalars_of_loop.body h keys z.1 z.2

def ScalarEdge (h : eval.heap.Heap) (keys : Slice Usize) (z : RawCursor primitives.Sc)
    (r : ControlFlow (RawCursor primitives.Sc) (Option (alloc.vec.Vec primitives.Sc))) :=
  z.1.val.length = z.2.val ∧ z.2.val ≤ keys.val.length ∧ GraphRoom z.1.val.length 80 ∧
    if z.2.val < keys.val.length then
      ∃ i x w j, keys.val[z.2.val]? = some i ∧ ScalarRead h i (some x) ∧
        z.1.push x = ok w ∧ j.val = z.2.val+1 ∧ r = .cont (w,j)
    else r = .done (some z.1)

def ScalarPath (h : eval.heap.Heap) (keys : Slice Usize) (v : alloc.vec.Vec primitives.Sc) :=
  scalars_of h keys = ok (some v) ∧
  History (scalarBody h keys) (ScalarEdge h keys) (alloc.vec.Vec.new _,0#usize) (some v) ∧
  v.val.length = keys.val.length ∧ GraphRoom v.val.length 80 ∧ ∀ x ∈ v.val, ScalarValid x

/-- A non-scalar would finish the loop with none. Retain the successful
suffix at each cursor to exclude that exit before charging a push. -/
theorem scalarPath {nodes h keys v} (wf : WfHeap nodes h) (small : CellsSmall h)
    (cap : (keys : Slice Usize).val.length ≤ 2^30)
    (call : scalars_of h keys = ok (some v)) : ScalarPath h keys v := by
  let body := scalarBody h keys
  refine ⟨call,?_⟩
  have run : loop body (alloc.vec.Vec.new _,0#usize) = ok (some v) := call
  refine (historyOfCall (fun z : RawCursor primitives.Sc =>
    z.1.val.length = z.2.val ∧ z.2.val ≤ keys.val.length ∧
    (∀ x ∈ z.1.val, ScalarValid x) ∧ loop body z = ok (some v))
    (fun y => ∀ w, y = some w → w.val.length = keys.val.length ∧
      GraphRoom w.val.length 80 ∧ ∀ x ∈ w.val, ScalarValid x)
    (work := ScalarEdge h keys) run ⟨rfl,by simp,by simp,run⟩ ?_).imp_right (fun endAt => endAt v rfl)
  rintro ⟨u,i⟩ ⟨len,le,valid,tail⟩ r edge
  dsimp only at len le valid
  rw [Cursor.cursor_loop_eq,edge,bind_ok] at tail
  have room : GraphRoom u.val.length 80 := graphRoomWide (by unfold VecFits isizeMax; omega) (by decide)
  dsimp only [body,scalarBody,scalars_of_loop.body] at edge
  dsimp only [ScalarEdge]
  split at edge
  · have lt : i.val < keys.val.length := by scalar_tac
    rw [ite_eq_left lt]
    obtain ⟨id,idx,edge⟩ := (bind_eq_ok ..).mp edge
    obtain ⟨o,read,edge⟩ := (bind_eq_ok ..).mp edge
    cases o with
    | none => cases Result.ok_injective edge; cases Result.ok_injective tail
    | some x =>
      obtain ⟨w,push,edge⟩ := (bind_eq_ok ..).mp edge
      obtain ⟨j,inc,edge⟩ := (bind_eq_ok ..).mp edge
      cases Result.ok_injective edge
      have next : j.val = i.val+1 := by simpa using (usize_add_eq_ok.mp inc).2
      have paid := scalarRead wf small read
      refine ⟨⟨len,le,room,id,x,w,j,QueryCanon.slice_index_eq_ok idx,paid,push,next,rfl⟩,
        ?_,by dsimp only; omega,?_,tail⟩
      · simp [Replay.vec_push_ok_val push,len,next]
      · simp only [Replay.vec_push_ok_val push,List.mem_append,List.mem_singleton]
        rintro y (mem | rfl)
        · exact valid y mem
        · exact paid.2.1 _ rfl
  · cases Result.ok_injective edge
    rw [ite_eq_right (by scalar_tac)]
    refine ⟨⟨len,le,room,rfl⟩,?_⟩
    intro w same
    cases Option.some.inj same
    exact ⟨by scalar_tac,room,valid⟩

end Lemma.Machine.GlobalBytes
