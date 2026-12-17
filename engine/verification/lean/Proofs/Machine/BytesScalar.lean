module
public import Proofs.Steps.CursorBase
public import Proofs.Machine.BytesReduction
public import Proofs.Machine.BytesPayload

/-! A scalar owns its text or large number. Each key occurrence builds
its own payload, even when two positions read the same heap cell. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Link Lemma.Proofs
open Lemma.eval.orders Lemma.eval.keyed

namespace Lemma.Machine.GlobalBytes

def ClonePath (q : math.rationals.Rational) :=
  math.rationals.Rational.Insts.CoreCloneClone.clone q = ok q ∧ RationalRoom q ∧
  match q with
  | .Small _ => True
  | .Large p => PushRoom p.numerator.limbs.val.length wordBytes ∧
      PushRoom p.denominator.limbs.val.length wordBytes ∧
      math.rationals.Parts.Insts.CoreCloneClone.clone p = ok p ∧
      LimbCopy p.numerator ∧ LimbCopy p.denominator

theorem clonePath {q} (room : RationalRoom q) : ClonePath q := by
  refine ⟨rational_clone_eq _,room,?_⟩
  cases q with
  | Small => trivial
  | Large p =>
    obtain ⟨-,-,num,den⟩ := room
    exact ⟨pushRoom num.1 (by decide),pushRoom den.1 (by decide),parts_clone_eq _,
      ⟨natural_clone_eq _,num⟩,natural_clone_eq _,den⟩

def ExactNumberRead (h : eval.heap.Heap) (i : Usize) (r : math.rationals.Rational) :=
  eval.exact.number h i = ok r ∧ ProbeNumber h i r

def QuadraticRead (h : eval.heap.Heap) (id : eval.exact.StoredQuadratic) (x : math.quadratic.Quadratic) :=
  eval.exact.read h id = ok x ∧ ExactNumberRead h id.constant x.constant ∧
  ExactNumberRead h id.coefficient x.coefficient ∧ ExactNumberRead h id.radicand x.radicand

def PairRead (h : eval.heap.Heap) (id : eval.exact.StoredPair) (x : math.biquadratic.Biquadratic) :=
  eval.exact.read_pair h id = ok x ∧ QuadraticRead h id.base x.constant ∧
  ExactNumberRead h id.coefficient x.coefficient.constant ∧
  ExactNumberRead h id.mixed x.coefficient.coefficient ∧ ClonePath x.constant.radicand ∧
  x.coefficient.radicand = x.constant.radicand ∧ ExactNumberRead h id.radicand x.radicand

def SingleValid (x : math.quadratic.Quadratic) :=
  Rational.Valid x.constant ∧ Rational.Valid x.coefficient ∧ Rational.Valid x.radicand

def ScalarValid : primitives.Sc → Prop
  | .Num r | .Ratio r => Rational.Valid r
  | .Radical x => SingleValid x
  | .Pair x => SingleValid x.constant ∧ SingleValid x.coefficient ∧ Rational.Valid x.radicand
  | .Bool _ | .Text _ => True

def ScalarRead (h : eval.heap.Heap) (i : Usize) (o : Option primitives.Sc) :=
  sc_of h i = ok o ∧ (∀ x, o = some x → ScalarValid x) ∧
  ∃ c, h.cells.val[i.val]? = some c ∧
    match c with
    | .Radical id _ => ∃ x, o = some (.Radical x) ∧ QuadraticRead h id x
    | .Pair id _ => ∃ x, o = some (.Pair x) ∧ PairRead h id x
    | .Num n | .Amount n _ => ∃ r, NumberRead h n r
    | .Text s => ∃ xs w, h.words_of s = ok xs ∧ eval.copies.copy_words xs = ok w ∧
        w.val = xs.val ∧ CountedPushPath (copyBody xs) xs.val.length wordBytes (alloc.vec.Vec.new _) w
    | _ => True

theorem readValid {h : eval.heap.Heap} {n r}
    (valid : ∃ q, NumberRep h n q ∧ Rational.Valid q) (call : h.rational n = ok r) :
    Rational.Valid r := by
  obtain ⟨q,rep,good⟩ := valid
  rwa [spec_at (rational_spec h rep) call]

def SizeRead (h : eval.heap.Heap) (i : Usize) (q : math.rationals.Rational) :=
  eval.cells.num_of h i = ok (some q) ∧ ProbeNumber h i q

theorem sizeRead {h hv nodes i q} (ext : HeapExtends h hv) (post : WfHeap nodes hv)
    (call : eval.cells.num_of h i = ok (some q)) : SizeRead h i q := by
  refine ⟨call,?_⟩
  unfold eval.cells.num_of at call
  obtain ⟨c,idx,call⟩ := (bind_eq_ok ..).mp call
  have pos := QueryCanon.vec_index_eq_ok idx
  have valid := post.inv.valid _ _ (QueryCanon.vec_index_eq_ok (Replay.rx_cell ext idx))
  cases c <;> try cases Result.ok_injective call
  all_goals
    obtain ⟨r,read,done⟩ := (bind_eq_ok ..).mp call
    cases Option.some.inj (Result.ok_injective done)
    refine ⟨readValid valid (Replay.rx_rational ext read),_,_,pos,?_,numberReadExt ext valid read⟩
    first | exact .inl rfl | exact .inr ⟨_,rfl⟩

theorem exactNumberRead {nodes h i r} (wf : WfHeap nodes h)
    (call : eval.exact.number h i = ok r) : ExactNumberRead h i r := by
  refine ⟨call,?_⟩
  unfold eval.exact.number at call
  obtain ⟨o,get,call⟩ := (bind_eq_ok ..).mp call
  cases o with
  | none => exact False.elim (fail_not_ok call)
  | some q =>
    cases Result.ok_injective call
    exact (sizeRead (heapExtends_refl _) wf get).2

theorem quadraticRead {nodes h id x} (wf : WfHeap nodes h)
    (call : eval.exact.read h id = ok x) : QuadraticRead h id x := by
  refine ⟨call,?_⟩
  unfold eval.exact.read at call
  obtain ⟨_,a,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨_,b,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨_,c,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  exact ⟨exactNumberRead wf a,exactNumberRead wf b,exactNumberRead wf c⟩

theorem QuadraticRead.valid {h id x} (r : QuadraticRead h id x) : SingleValid x :=
  ⟨r.2.1.2.1,r.2.2.1.2.1,r.2.2.2.2.1⟩

theorem pairRead {nodes h id x} (wf : WfHeap nodes h)
    (call : eval.exact.read_pair h id = ok x) : PairRead h id x := by
  refine ⟨call,?_⟩
  unfold eval.exact.read_pair at call
  obtain ⟨base,a,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨_,b,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨_,c,call⟩ := (bind_eq_ok ..).mp call
  rw [rational_clone_eq,bind_ok] at call
  obtain ⟨_,d,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  have r := quadraticRead wf a
  exact ⟨r,exactNumberRead wf b,exactNumberRead wf c,
    clonePath (rationalRoom r.valid.2.2),rfl,exactNumberRead wf d⟩

theorem PairRead.valid {h id x} (r : PairRead h id x) : ScalarValid (.Pair x) := by
  obtain ⟨_,a,b,c,_,eq,d⟩ := r
  exact ⟨a.valid,⟨b.2.1,c.2.1,eq.symm ▸ a.valid.2.2⟩,d.2.1⟩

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
    case Radical =>
      obtain ⟨_,get,done⟩ := (bind_eq_ok ..).mp call
      cases Option.some.inj (Result.ok_injective done)
      exact (quadraticRead wf get).valid
    case Pair =>
      obtain ⟨_,get,done⟩ := (bind_eq_ok ..).mp call
      cases Option.some.inj (Result.ok_injective done)
      exact (pairRead wf get).valid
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
    case Radical =>
      obtain ⟨x,read,last⟩ := (bind_eq_ok ..).mp call
      exact ⟨x,(Result.ok_injective last).symm,quadraticRead wf read⟩
    case Pair =>
      obtain ⟨x,read,last⟩ := (bind_eq_ok ..).mp call
      exact ⟨x,(Result.ok_injective last).symm,pairRead wf read⟩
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
