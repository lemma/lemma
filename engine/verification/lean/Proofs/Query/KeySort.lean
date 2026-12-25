module
import all Aeneas.Std.Scalar.Core
import all Aeneas.Std.Scalar.SaturatingOps
public import Proofs.Query.KeyOrder
public import Proofs.Query.HeapSort
public import Proofs.Query.Contract
public import Proofs.Query.RequiredLoop

/-! **The sort of the keys of `required`** (`engine/src/core/eval/query/order.rs`). `before` decides
`Key.Before` of the keys of two path ids (`before_spec`), `ascending` sorts path ids by it
(`ascending_spec`, over the heap of `Proofs/Query/HeapSort.lean`), and `in_order` turns the keys as
they were found into the answer (`in_order_ok`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir Lemma.Link.HeapSpec
open Lemma.HeapSort

namespace Lemma.Link.KeySort

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

theorem bind_run {α β : Type} {r : Result α} {f : α → Result β} {x : α} (h : r = ok x) :
    (do let y ← r; f y) = f x := by
  subst h
  exact bind_ok x f

theorem loop_cont {α β : Type} {f : α → Result (ControlFlow α β)} {x y : α}
    (go : f x = ok (cont y)) : loop f x = loop f y := by
  rw [loop.eq_1, go]; simp only [bind_ok]

theorem loop_done {α β : Type} {f : α → Result (ControlFlow α β)} {x : α} {r : β}
    (stop : f x = ok (done r)) : loop f x = ok r := by
  rw [loop.eq_1, stop]; simp only [bind_ok]

/-! ## The comparison of two paths -/

theorem step_nil {i : Usize} (h : PathRep heap i.val []) :
    eval.cells.path_step heap i = ok none := by
  generalize eq : ([] : Key) = k at h
  cases h with
  | nil hc => simp [eval.cells.path_step, given_index_cell heap i _ hc]
  | push => simp at eq

theorem step_push {i : Usize} {k : Key} {g : Segment} (h : PathRep heap i.val (k ++ [g])) :
    ∃ p s, eval.cells.path_step heap i = ok (some (p,s)) ∧ PathRep heap p.val k ∧ SegRep s g := by
  generalize eq : k ++ [g] = l at h
  cases h with
  | nil => simp at eq
  | @push _ p s k' g' hc hp hs =>
    obtain ⟨rfl,one⟩ := List.append_inj' eq rfl
    obtain rfl : g = g' := by simpa using one
    exact ⟨p,s,by simp [eval.cells.path_step, given_index_cell heap i _ hc],hp,hs⟩

theorem length_loop (n : Nat) : ∀ {i count : Usize} {k : Key}, k.length = n →
    PathRep heap i.val k → count.val + k.length ≤ Usize.max →
    eval.query.order.length_loop i heap count ⦃ r => r.val = count.val + k.length ⦄ := by
  induction n with
  | zero =>
    intro i count k len path room
    obtain rfl := List.eq_nil_of_length_eq_zero len
    rw [show eval.query.order.length_loop i heap count = ok count from loop_done (by
      simp only [eval.query.order.length_loop.body, step_nil path, bind_ok])]
    simp
  | succ n ih =>
    intro i count k len path room
    obtain ⟨k,g,rfl⟩ := List.eq_nil_or_concat' k |>.resolve_left (by rintro rfl; simp at len)
    simp only [List.length_append, List.length_singleton] at len room ⊢
    obtain ⟨p,s,step,rest,_⟩ := step_push path
    obtain ⟨c,add,eq⟩ := usize_add_ok (x := count) (y := 1#usize) (by scalar_tac)
    have one : c.val = count.val + 1 := by scalar_tac
    have tail := ih (count := c) (by omega) rest (by omega)
    rw [show eval.query.order.length_loop i heap count = eval.query.order.length_loop p heap c from
      loop_cont (by simp only [eval.query.order.length_loop.body, step, bind_ok, add]; rfl)]
    refine spec_mono tail fun r h => ?_
    omega

theorem shortened_loop {s : Key} : ∀ {i parts : Usize} {k : Key}, parts.val = s.length →
    PathRep heap i.val (k ++ s) →
    eval.query.order.shortened_loop heap i parts ⦃ r => PathRep heap r.val k ⦄ := by
  induction s using List.reverseRecOn with
  | nil =>
    intro i parts k len path
    have zero : ¬ parts > 0#usize := by simp at len; scalar_tac
    rw [show eval.query.order.shortened_loop heap i parts = ok i from loop_done (by
      simp only [eval.query.order.shortened_loop.body, zero, ↓reduceIte])]
    simpa using path
  | append_singleton s g ih =>
    intro i parts k len path
    simp only [List.length_append, List.length_singleton] at len
    rw [← List.append_assoc] at path
    obtain ⟨p,t,step,rest,_⟩ := step_push path
    have more : parts > 0#usize := by scalar_tac
    obtain ⟨m,sub,eq⟩ := usize_sub_ok (x := parts) (y := 1#usize) (by scalar_tac)
    have less : m.val = s.length := by scalar_tac
    have tail := ih less rest
    rwa [show eval.query.order.shortened_loop heap i parts =
      eval.query.order.shortened_loop heap p m from loop_cont (by
        simp only [eval.query.order.shortened_loop.body, more, ↓reduceIte, step, bind_ok, sub]; rfl)]

theorem rank_spec {s : eval.heap.Seg} {g : Segment} (h : SegRep s g) :
    ∃ i x, eval.query.order.rank s = ok (i,x) ∧ i.val = g.kind ∧ x.val = g.number := by
  cases s <;> cases g <;> simp only [SegRep] at h
  all_goals
    refine ⟨_,_,rfl,rfl,?_⟩
    simp_all [NatRep, WordRep, Segment.number]

open Classical in
theorem before_loop (wf : WfHeap nodes heap) (n : Nat) : ∀ {a b : Usize} {k l : Key} {first : Bool},
    k.length = n → l.length = n → PathRep heap a.val k → PathRep heap b.val l →
    eval.query.order.before_loop heap a b first =
      ok (decide (Key.Before k l ∨ k = l ∧ first = true)) := by
  induction n with
  | zero =>
    intro a b k l first hk hl pa pb
    obtain rfl := List.eq_nil_of_length_eq_zero hk
    obtain rfl := List.eq_nil_of_length_eq_zero hl
    have same : a = b := UScalar.eq_of_val_eq (given_pathRep_inj wf pa pb)
    subst same
    rw [show eval.query.order.before_loop heap a a first = ok first from loop_done (by
      simp [eval.query.order.before_loop.body])]
    simp [Key.before_irrefl]
  | succ n ih =>
    intro a b k l first hk hl pa pb
    by_cases same : a = b
    · subst same
      obtain rfl := given_pathRep_functional pa pb
      rw [show eval.query.order.before_loop heap a a first = ok first from loop_done (by
        simp [eval.query.order.before_loop.body])]
      simp [Key.before_irrefl]
    obtain ⟨k,g,rfl⟩ := List.eq_nil_or_concat' k |>.resolve_left (by rintro rfl; simp at hk)
    obtain ⟨l,g',rfl⟩ := List.eq_nil_or_concat' l |>.resolve_left (by rintro rfl; simp at hl)
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hk hl
    obtain ⟨p,s,stepA,restA,segA⟩ := step_push pa
    obtain ⟨q,t,stepB,restB,segB⟩ := step_push pb
    obtain ⟨i,x,rankA,kindA,numA⟩ := rank_spec segA
    obtain ⟨j,y,rankB,kindB,numB⟩ := rank_spec segB
    have tail := fun first => ih (first := first) hk hl restA restB
    have key (first' : Bool) (same : first' = true ↔ g.Before g' ∨ g = g' ∧ first = true) :
        decide (Key.Before k l ∨ k = l ∧ first' = true) =
          decide (Key.Before (k ++ [g]) (l ++ [g']) ∨ k ++ [g] = l ++ [g'] ∧ first = true) := by
      rw [decide_eq_decide, Key.before_snoc (hk.trans hl.symm), same]
      have split : k ++ [g] = l ++ [g'] ↔ k = l ∧ g = g' := by
        constructor
        · intro eq
          obtain ⟨h,h'⟩ := List.append_inj' eq rfl
          exact ⟨h,by simpa using h'⟩
        · rintro ⟨rfl,rfl⟩; rfl
      rw [split]
      tauto
    have go : (a != b) = true := by simpa using same
    have next (first' : Bool) (eq : eval.query.order.before_loop.body heap a b first =
        ok (cont (p,q,first'))) (same : first' = true ↔ g.Before g' ∨ g = g' ∧ first = true) :
        eval.query.order.before_loop heap a b first =
          ok (decide (Key.Before (k ++ [g]) (l ++ [g']) ∨ k ++ [g] = l ++ [g'] ∧ first = true)) := by
      rw [show eval.query.order.before_loop heap a b first =
        eval.query.order.before_loop heap p q first' from loop_cont eq, tail, key _ same]
    by_cases kinds : i = j
    · have eqKind : g.kind = g'.kind := by rw [← kindA, ← kindB, kinds]
      by_cases nums : x = y
      · have eqNum : g.number = g'.number := by rw [← numA, ← numB, nums]
        obtain rfl := Segment.ext_rank eqKind eqNum
        refine next first ?_ (by simp [Segment.before_irrefl.irrefl])
        simp only [eval.query.order.before_loop.body, go, ↓reduceIte, stepA, stepB, bind_ok]
        simp [rankA, rankB, kinds, nums, uncurry]
      · have ne : g ≠ g' := by
          rintro rfl
          exact nums (UScalar.eq_of_val_eq (numA.trans numB.symm))
        refine next (x < y) ?_ ?_
        · have apart : ¬ x.val = y.val := fun eq => nums (UScalar.eq_of_val_eq eq)
          simp only [eval.query.order.before_loop.body, go, ↓reduceIte, stepA, stepB, bind_ok]
          simp [rankA, rankB, kinds, apart, uncurry]
        simp only [decide_eq_true_eq, ne, false_and, or_false, Segment.Before, eqKind, lt_self_iff_false,
          false_or, true_and, ← numA, ← numB]
        exact UScalar.lt_equiv ..
    · have ne : g ≠ g' := by
        rintro rfl
        exact kinds (UScalar.eq_of_val_eq (kindA.trans kindB.symm))
      have apart : g.kind ≠ g'.kind := fun eq =>
        kinds (UScalar.eq_of_val_eq (kindA.trans (eq.trans kindB.symm)))
      refine next (i < j) ?_ ?_
      · have differ : ¬ i.val = j.val := fun eq => kinds (UScalar.eq_of_val_eq eq)
        simp only [eval.query.order.before_loop.body, go, ↓reduceIte, stepA, stepB, bind_ok]
        simp [rankA, rankB, differ, uncurry]
      simp only [decide_eq_true_eq, ne, false_and, or_false, Segment.Before, apart]
      rw [← kindA, ← kindB]
      exact UScalar.lt_equiv ..

open Classical in
/-- `before` of two path ids decides the order of their keys. -/
theorem before_spec (wf : WfHeap nodes heap) {a b : Usize} {k l : Key}
    (pa : PathRep heap a.val k) (pb : PathRep heap b.val l) :
    eval.query.order.before heap a b = ok (decide (Key.Before k l)) := by
  have room (i : Usize) (k : Key) (p : PathRep heap i.val k) :
      (0#usize).val + k.length ≤ Usize.max := by
    have := pathRep_length_le wf p
    scalar_tac
  obtain ⟨m,lenA,hm⟩ := spec_imp_exists (length_loop (count := 0#usize) _ rfl pa (room a k pa))
  obtain ⟨n,lenB,hn⟩ := spec_imp_exists (length_loop (count := 0#usize) _ rfl pb (room b l pb))
  have hm : m.val = k.length := by simpa using hm
  have hn : n.val = l.length := by simpa using hn
  have cut (x y : Usize) : ∃ d : Usize, core.num.Usize.saturating_sub x y = d ∧
      d.val = x.val - y.val := by
    refine ⟨_,rfl,?_⟩
    have fits : x.val < 2 ^ UScalarTy.Usize.numBits := x.bv.isLt
    unfold core.num.Usize.saturating_sub UScalar.saturating_sub
    rw [UScalar.val, BitVec.toNat_ofNat, Nat.zero_max, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨i,cutA,hi⟩ := cut m n
  obtain ⟨j,cutB,hj⟩ := cut n m
  obtain ⟨left,shortA,ra⟩ := spec_imp_exists (shortened_loop (s := k.drop (min k.length l.length))
    (k := k.take (min k.length l.length)) (parts := i) (by rw [List.length_drop]; omega)
    (by rwa [List.take_append_drop]))
  obtain ⟨right,shortB,rb⟩ := spec_imp_exists (shortened_loop (s := l.drop (min k.length l.length))
    (k := l.take (min k.length l.length)) (parts := j) (by rw [List.length_drop]; omega)
    (by rwa [List.take_append_drop]))
  simp only [eval.query.order.before, eval.query.order.length, eval.query.order.shortened, lenA, lenB,
    lift, bind_ok, cutA, cutB, shortA, shortB]
  rw [before_loop wf (min k.length l.length) (by simp) (by simp) ra rb]
  congr 1
  rw [decide_eq_decide]
  have whole := Key.before_cut (k := k.take (min k.length l.length))
    (l := l.take (min k.length l.length)) (r := k.drop (min k.length l.length))
    (s := l.drop (min k.length l.length)) (by simp)
    (by simp only [List.drop_eq_nil_iff]; omega)
  rw [List.take_append_drop, List.take_append_drop] at whole
  rw [whole]
  have shorter : decide (m < n) = true ↔ l.drop (min k.length l.length) ≠ [] := by
    rw [decide_eq_true_eq, ne_eq, List.drop_eq_nil_iff, UScalar.lt_equiv]
    omega
  rw [shorter]

/-! ## The sort -/

open Classical in
/-- The key that an id stands for, and the empty key when it stands for none. -/
noncomputable def keyOf (heap : eval.heap.Heap) (i : Usize) : Key :=
  if h : ∃ k, PathRep heap i.val k then h.choose else []

theorem keyOf_eq {i : Usize} {k : Key} (h : PathRep heap i.val k) : keyOf heap i = k := by
  have some : ∃ k, PathRep heap i.val k := ⟨k,h⟩
  rw [keyOf, dite_eq_left some]
  exact given_pathRep_functional some.choose_spec h

/-- The order of the keys of two ids. -/
def Earlier (heap : eval.heap.Heap) (a b : Usize) : Prop := Key.Before (keyOf heap a) (keyOf heap b)

theorem earlier_weak : Weak (Earlier heap) := by
  refine ⟨fun a => Key.before_irrefl _, fun a b => Key.before_asymm, fun a b c h k ac => ?_⟩
  by_cases ba : Key.Before (keyOf heap b) (keyOf heap a)
  · exact k (Key.before_trans ba ac)
  · exact k (by rwa [Earlier, Key.before_tri h ba] at ac)

/-- Every id of a list stands for a key. -/
def Paths (heap : eval.heap.Heap) (l : List Usize) : Prop := ∀ i ∈ l, ∃ k, PathRep heap i.val k

open Classical in
theorem before_ids (wf : WfHeap nodes heap) {l : List Usize} (paths : Paths heap l) {a b : Usize}
    (ha : a ∈ l) (hb : b ∈ l) :
    eval.query.order.before heap a b = ok (decide (Earlier heap a b)) := by
  obtain ⟨k,pa⟩ := paths a ha
  obtain ⟨j,pb⟩ := paths b hb
  rw [before_spec wf pa pb, Earlier, keyOf_eq pa, keyOf_eq pb]

theorem getD_some {l : List Usize} {i : Nat} (h : i < l.length) :
    l[i]? = some (l.getD i 0#usize) := by simp [h]

theorem getD_mem {l : List Usize} {i : Nat} (h : i < l.length) : l.getD i 0#usize ∈ l :=
  List.mem_of_getElem? (getD_some h)

/-- `swap` of two keys, as two writes. -/
theorem swap_ok {keys : alloc.vec.Vec Usize} {a b : Usize} (ha : a.val < keys.val.length)
    (hb : b.val < keys.val.length) :
    ∃ s, core.slice.Slice.swap (alloc.vec.Vec.deref_mut keys).1 a b = ok s ∧
      (alloc.vec.Vec.deref_mut keys).2 s =
        (keys.set a (keys.val.getD b.val 0#usize)).set b (keys.val.getD a.val 0#usize) := by
  obtain ⟨x,readA,hx⟩ := spec_imp_exists (Slice.index_usize_spec keys.slice a ha)
  obtain ⟨y,readB,hy⟩ := spec_imp_exists (Slice.index_usize_spec keys.slice b hb)
  obtain ⟨s,writeA,hs⟩ := spec_imp_exists (Slice.update_spec keys.slice a y ha)
  obtain ⟨r,writeB,hr⟩ := spec_imp_exists (Slice.update_spec s b x
    (by rw [hs, Slice.set_length]; exact hb))
  refine ⟨r,(bind_run readA).trans ((bind_run readB).trans ((bind_run writeA).trans writeB)),?_⟩
  have left : keys.val.getD a.val 0#usize = x := by
    rw [hx]; exact (List.getElem_eq_getD (h := ha) _).symm
  have right : keys.val.getD b.val 0#usize = y := by
    rw [hy]; exact (List.getElem_eq_getD (h := hb) _).symm
  rw [left, right, hr, hs]
  rfl

theorem sink_spec (wf : WfHeap nodes heap) {start : Nat} {last : Usize} :
    ∀ (n : Nat) {keys : alloc.vec.Vec Usize} {spot : Usize}, last.val - spot.val = n →
    Paths heap keys.val → last.val ≤ keys.val.length → start ≤ spot.val →
    Under (Earlier heap) 0#usize keys.val start last.val spot.val →
    eval.query.order.sink_loop heap keys spot last ⦃ r =>
      Kept 0#usize last.val keys.val r.val ∧ Heap (Earlier heap) 0#usize r.val start last.val ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro keys spot size paths inside low under
  classical
  obtain ⟨half,div,hv⟩ := UScalar.div_spec last (y := 2#usize) (by simp)
  have halfEq : half.val = last.val / 2 := by simpa using hv
  by_cases more : spot < half
  case neg =>
    rw [show eval.query.order.sink_loop heap keys spot last = ok keys from loop_done (by
      simp only [eval.query.order.sink_loop.body, div, bind_ok, more, ↓reduceIte]), spec_ok]
    exact ⟨.refl, under.leaf (by scalar_tac)⟩
  have far : spot.val < last.val / 2 := by scalar_tac
  have cap := keys.property
  obtain ⟨two,mul,twoEq⟩ := spec_imp_exists
    (UScalar.mul_spec (x := 2#usize) (y := spot) (by scalar_tac))
  have twoEq : two.val = 2 * spot.val := by simpa using twoEq
  obtain ⟨c,add,cEq⟩ := usize_add_ok (x := two) (y := 1#usize) (by scalar_tac)
  have cEq : c.val = 2 * spot.val + 1 := by scalar_tac
  obtain ⟨c',add',cEq'⟩ := usize_add_ok (x := c) (y := 1#usize) (by scalar_tac)
  have cEq' : c'.val = 2 * spot.val + 2 := by scalar_tac
  have pick : ∃ u : Usize, (if c' < last then do
        let i3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) keys c
        let i4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) keys c'
        let b ← eval.query.order.before heap i3 i4
        if b then ok c' else ok c
      else ok c) = ok u ∧ Latest (Earlier heap) 0#usize keys.val last.val spot.val u.val := by
    by_cases both : c' < last
    · have in' : c'.val < last.val := by scalar_tac
      rw [ite_eq_left both, vec_index_ok (getD_some (show c.val < keys.val.length by omega)),
        bind_ok, vec_index_ok (getD_some (show c'.val < keys.val.length by omega)), bind_ok,
        before_ids wf paths (getD_mem (by omega)) (getD_mem (by omega)), bind_ok]
      by_cases later : Earlier heap (keys.val.getD c.val 0#usize) (keys.val.getD c'.val 0#usize)
      · rw [ite_eq_left (decide_eq_true later)]
        refine ⟨_,rfl,by omega,in',by omega,fun i pos below up => ?_⟩
        rcases (show i = c.val ∨ i = c'.val by omega) with rfl | rfl
        · exact earlier_weak.2.1 _ _ later
        · exact earlier_weak.1 _
      · rw [ite_eq_right (by simpa using later)]
        refine ⟨_,rfl,by omega,by omega,by omega,fun i pos below up => ?_⟩
        rcases (show i = c.val ∨ i = c'.val by omega) with rfl | rfl
        · exact earlier_weak.1 _
        · exact later
    · have out : last.val ≤ c'.val := by scalar_tac
      rw [ite_eq_right both]
      refine ⟨_,rfl,by omega,by omega,by omega,fun i pos below up => ?_⟩
      obtain rfl : i = c.val := by omega
      exact earlier_weak.1 _
  obtain ⟨u,picked,top⟩ := pick
  have uIn := top.2.1
  have uUp := top.2.2.1
  have uPos := top.1
  have compared := before_ids wf paths (getD_mem (show spot.val < keys.val.length by omega))
    (getD_mem (show u.val < keys.val.length by omega))
  have readSpot := vec_index_ok (getD_some (show spot.val < keys.val.length by omega))
  have readUnder := vec_index_ok (getD_some (show u.val < keys.val.length by omega))
  by_cases late : Earlier heap (keys.val.getD spot.val 0#usize) (keys.val.getD u.val 0#usize)
  case neg =>
    rw [show eval.query.order.sink_loop heap keys spot last = ok keys from loop_done (by
      simp only [eval.query.order.sink_loop.body, div, bind_ok, more, ↓reduceIte, mul, add, add']
      rw [picked]
      simp only [bind_ok, readSpot, readUnder, compared, late, decide_false, Bool.false_eq_true,
        ↓reduceIte]), spec_ok]
    exact ⟨.refl, under.stay earlier_weak top late⟩
  obtain ⟨s,swapped,back⟩ := swap_ok (keys := keys) (a := spot) (b := u) (by omega) (by omega)
  rw [show eval.query.order.sink_loop heap keys spot last = eval.query.order.sink_loop heap
      ((keys.set spot (keys.val.getD u.val 0#usize)).set u (keys.val.getD spot.val 0#usize)) u last
      from loop_cont (by
    simp only [eval.query.order.sink_loop.body, div, bind_ok, more, ↓reduceIte, mul, add, add']
    rw [picked]
    simp only [bind_ok, readSpot, readUnder, compared, late, decide_true, ↓reduceIte, lift]
    exact (bind_run (f := fun s => ok (cont ((alloc.vec.Vec.deref_mut keys).2 s, u))) swapped).trans
      (by rw [back]))]
  have moved : ((keys.set spot (keys.val.getD u.val 0#usize)).set u
      (keys.val.getD spot.val 0#usize)).val = swap 0#usize keys.val spot.val u.val := by
    simp [swap]
  have kept : Kept 0#usize last.val keys.val (swap 0#usize keys.val spot.val u.val) :=
    .swap (by omega) uIn inside
  have next := ih (last.val - u.val) (by omega)
    (keys := (keys.set spot (keys.val.getD u.val 0#usize)).set u (keys.val.getD spot.val 0#usize))
    (spot := u) rfl
    (by rw [moved]; exact fun i mem => paths i (kept.perm.mem_iff.mp mem))
    (by rw [moved, swap_length]; exact inside) (by omega)
    (by rw [moved]; exact under.swap earlier_weak top inside low late)
  refine spec_mono next ?_
  rintro r ⟨more,done⟩
  rw [moved] at more
  exact ⟨kept.trans more,done⟩

theorem build_spec (wf : WfHeap nodes heap) : ∀ (n : Nat) {keys : alloc.vec.Vec Usize}
    {start : Usize}, start.val = n → Paths heap keys.val → n ≤ keys.val.length →
    Heap (Earlier heap) 0#usize keys.val n keys.val.length →
    eval.query.order.ascending_loop0 heap keys start ⦃ r =>
      r.val.Perm keys.val ∧ Heap (Earlier heap) 0#usize r.val 0 r.val.length ⦄ := by
  intro n
  induction n with
  | zero =>
    intro keys start zero paths _ held
    have done : ¬ start > 0#usize := by scalar_tac
    rw [show eval.query.order.ascending_loop0 heap keys start = ok keys from loop_done (by
      simp only [eval.query.order.ascending_loop0.body, done, ↓reduceIte]), spec_ok]
    exact ⟨.refl _,held⟩
  | succ n ih =>
    intro keys start eq paths inside held
    have more : start > 0#usize := by scalar_tac
    obtain ⟨s,sub,sEq⟩ := usize_sub_ok (x := start) (y := 1#usize) (by scalar_tac)
    have sEq : s.val = n := by scalar_tac
    have lenEq : (alloc.vec.Vec.len keys).val = keys.val.length := by simp
    obtain ⟨mid,run,kept,better⟩ := spec_imp_exists (sink_spec wf (start := n)
      (last := alloc.vec.Vec.len keys) _ (spot := s) rfl paths (by omega) (by omega)
      (by rw [sEq, lenEq]; exact Under.build held))
    rw [lenEq] at better
    have same := kept.perm.length_eq
    have next := ih (keys := mid) (start := s) sEq
      (fun i mem => paths i (kept.perm.mem_iff.mp mem)) (by omega) (by rw [same]; exact better)
    rw [show eval.query.order.ascending_loop0 heap keys start =
      eval.query.order.ascending_loop0 heap mid s from loop_cont (by
        simp only [eval.query.order.ascending_loop0.body, more, ↓reduceIte, sub, bind_ok,
          eval.query.order.sink, run])]
    exact spec_mono next fun r h => ⟨h.1.trans kept.perm,h.2⟩

theorem order_spec (wf : WfHeap nodes heap) : ∀ (n : Nat) {keys : alloc.vec.Vec Usize}
    {last : Usize}, last.val = n → Paths heap keys.val → n ≤ keys.val.length →
    Heap (Earlier heap) 0#usize keys.val 0 n → Done (Earlier heap) 0#usize keys.val n →
    eval.query.order.ascending_loop1 heap keys last ⦃ r =>
      r.val.Perm keys.val ∧ r.val.Pairwise fun a b => ¬ Earlier heap b a ⦄ := by
  intro n
  induction n with
  | zero =>
    intro keys last eq _ _ _ all
    have done : ¬ last > 1#usize := by scalar_tac
    rw [show eval.query.order.ascending_loop1 heap keys last = ok keys from loop_done (by
      simp only [eval.query.order.ascending_loop1.body, done, ↓reduceIte]), spec_ok]
    exact ⟨.refl _,all.pairwise (by omega)⟩
  | succ n ih =>
    intro keys last eq paths inside held all
    by_cases more : last > 1#usize
    case neg =>
      rw [show eval.query.order.ascending_loop1 heap keys last = ok keys from loop_done (by
        simp only [eval.query.order.ascending_loop1.body, more, ↓reduceIte]), spec_ok]
      exact ⟨.refl _,all.pairwise (by scalar_tac)⟩
    have pos : 0 < n := by scalar_tac
    obtain ⟨e,sub,eEq⟩ := usize_sub_ok (x := last) (y := 1#usize) (by scalar_tac)
    have eEq : e.val = n := by scalar_tac
    obtain ⟨s,swapped,back⟩ := swap_ok (keys := keys) (a := e) (b := 0#usize) (by omega)
      (show 0 < keys.val.length by omega)
    have moved : ((keys.set e (keys.val.getD 0 0#usize)).set 0#usize (keys.val.getD e.val 0#usize)).val =
        swap 0#usize keys.val n 0 := by
      simp [swap, eEq]
    obtain ⟨later,under⟩ := Done.next earlier_weak held all inside pos
    have perm : (swap 0#usize keys.val n 0).Perm keys.val := swap_perm (by omega) (by omega)
    have paths' : Paths heap (swap 0#usize keys.val n 0) :=
      fun i mem => paths i (perm.mem_iff.mp mem)
    obtain ⟨mid,run,kept,better⟩ := spec_imp_exists (sink_spec wf (start := 0) (last := e) _
      (keys := (keys.set e (keys.val.getD 0 0#usize)).set 0#usize (keys.val.getD e.val 0#usize))
      (spot := 0#usize) rfl (by rw [moved]; exact paths')
      (by rw [moved, swap_length]; omega) (by simp)
      (by rw [moved, eEq]; exact under))
    rw [moved, eEq] at kept
    rw [eEq] at better
    have next := ih (keys := mid) (last := e) eEq
      (fun i mem => paths' i (kept.perm.mem_iff.mp mem))
      (by rw [kept.perm.length_eq, swap_length]; omega) better (kept.done later)
    rw [show eval.query.order.ascending_loop1 heap keys last =
      eval.query.order.ascending_loop1 heap mid e from loop_cont (by
        simp only [eval.query.order.ascending_loop1.body, more, ↓reduceIte, sub, bind_ok,
          eval.query.order.sink, lift]
        refine (bind_run (f := fun s => Bind.bind
          (eval.query.order.sink_loop heap ((alloc.vec.Vec.deref_mut keys).2 s) 0#usize e)
          fun k => ok (cont (k, e))) swapped).trans ?_
        rw [back]
        exact bind_run (f := fun k => ok (cont (k, e))) run)]
    exact spec_mono next fun r h => ⟨(h.1.trans kept.perm).trans perm,h.2⟩

/-- `ascending` returns the ids that it is given, none after an id of a later key. -/
theorem ascending_spec (wf : WfHeap nodes heap) {keys : alloc.vec.Vec Usize}
    (paths : Paths heap keys.val) :
    eval.query.order.ascending heap keys ⦃ r =>
      r.val.Perm keys.val ∧ r.val.Pairwise fun a b => ¬ Earlier heap b a ⦄ := by
  have lenEq (v : alloc.vec.Vec Usize) : (alloc.vec.Vec.len v).val = v.val.length := by simp
  obtain ⟨half,div,hv⟩ := 
    UScalar.div_spec (alloc.vec.Vec.len keys) (y := 2#usize) (by simp)
  have halfEq : half.val = keys.val.length / 2 := by simpa using hv
  obtain ⟨mid,run,perm,held⟩ := spec_imp_exists (build_spec wf _ (start := half) rfl paths (by omega)
    (.start (by omega)))
  simp only [eval.query.order.ascending, div, bind_ok, run]
  exact spec_mono (order_spec wf _ (last := alloc.vec.Vec.len mid) rfl
    (fun i mem => paths i (perm.mem_iff.mp mem)) (by rw [lenEq])
    (by rw [lenEq]; exact held) (by rw [lenEq]; exact .start))
    fun r h => ⟨h.1.trans perm,h.2⟩

theorem in_order_err {reason : eval.storage.Stop} :
    eval.query.order.in_order heap (.Err reason) = ok (.Err reason) := rfl

/-- **The keys that the search found, in ascending order.** -/
theorem in_order_ok (wf : WfHeap nodes heap) {required : Key → Prop}
    {found : eval.query.machine.RequiredKeys} (good : KeyFound required heap found) :
    ∃ sorted, eval.query.order.in_order heap (.Ok found) = ok (.Ok sorted) ∧
      KeyAnswer required heap sorted := by
  cases found with
  | All => exact ⟨_,rfl,good⟩
  | Keys ids =>
    obtain ⟨once,⟨xs,reads⟩,members⟩ := good
    have paths : Paths heap ids.val := fun i mem => by
      obtain ⟨k,_,path⟩ := forall₂_mem_left reads mem
      exact ⟨k,path⟩
    obtain ⟨r,run,perm,sorted⟩ := spec_imp_exists (ascending_spec wf paths)
    refine ⟨.Keys r,by simp only [eval.query.order.in_order, run, bind_ok],
      RequiredLoop.forall₂_exists fun i mem => paths i (perm.mem_iff.mp mem),fun ys reads' => ⟨?_,?_⟩⟩
    · have once' : r.val.Nodup := perm.nodup_iff.mpr once
      clear run perm
      generalize r.val = rs at sorted once' reads'
      induction reads' with
      | nil => exact .nil
      | @cons i k is ks path rest ih =>
        obtain ⟨least,sorted⟩ := List.pairwise_cons.mp sorted
        obtain ⟨new,once'⟩ := List.nodup_cons.mp once'
        refine List.pairwise_cons.mpr ⟨fun l mem => ?_,ih sorted once'⟩
        obtain ⟨j,inside,path'⟩ := forall₂_mem_right rest mem
        have no := least j inside
        rw [Earlier, keyOf_eq path, keyOf_eq path'] at no
        by_contra bad
        obtain rfl := Key.before_tri bad no
        have same : i = j := UScalar.eq_of_val_eq (given_pathRep_inj wf path path')
        exact new (same ▸ inside)
    · intro k
      rw [members xs reads k, RequiredLoop.forall₂_mem reads k, RequiredLoop.forall₂_mem reads' k]
      simp only [perm.mem_iff]

end Lemma.Link.KeySort
