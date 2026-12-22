module
public import Proofs.Machine.SuppliedLeaf
public import Proofs.Steps.GivenReadsPure
public import Proofs.F1.StepPrim

/-! Numeric range endpoints are interned in the supplied order. The
comparison decides their order in the resulting interval. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Ir HeapSpec Lists Lemma.eval

variable {ctx : context.Ctx} {h out : heap.Heap} {memo : outcome.Memo}
    {known : given.KnownPaths} {src : given.Sup} {rv a b id : Usize}

/-- Reading the endpoints separately only changes the ordered list of places. -/
theorem range_with_reads (h : heap.Heap) (x y : outcome.Outcome) (room : 2 ≤ Usize.max)
    {ra rb full : alloc.vec.Vec outcome.Place}
    (join : given.reads_elem_loop rb ra 0#usize = ok full) :
    gvrRangeFin h ra rb x y = (do
      let (pair,dst) ← outcomes.strict h (Array.to_slice (Array.make 2#usize [x,y]))
      match pair with
      | .Values vs =>
        let (r,out) ← lists.range_out dst vs.deref
        match r with
        | none => fail Error.panic
        | some o => ok (.Done full o,out)
      | .Violation o => ok (.Done full o,dst)) := by
  obtain ⟨os,push,one⟩ := s1_spec_exists
    (alloc.vec.Vec.push_spec (alloc.vec.Vec.new outcome.Outcome) x (by change 0 < Usize.max; omega))
  obtain ⟨pair,put,two⟩ := s1_spec_exists
    (alloc.vec.Vec.push_spec os y (by rw [one]; change 1 < Usize.max; omega))
  have slice : pair.deref = Array.to_slice (Array.make 2#usize [x,y]) := by
    apply Slice.ext
    simp [deref_val,two,one,alloc.vec.Vec.new,Array.to_slice,Array.make]
  simp only [gvrRangeFin,join,push,put,slice,bind_ok]
  rfl

/-- Empty read sets leave just the two outcomes in their original order. -/
theorem range_finish (h : heap.Heap) (x y : outcome.Outcome) (room : 2 ≤ Usize.max) :
    gvrRangeFin h (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) x y = (do
      let (pair,dst) ← outcomes.strict h (Array.to_slice (Array.make 2#usize [x,y]))
      match pair with
      | .Values vs =>
        let (r,out) ← lists.range_out dst vs.deref
        match r with
        | none => fail Error.panic
        | some o => ok (.Done (alloc.vec.Vec.new _) o,out)
      | .Violation o => ok (.Done (alloc.vec.Vec.new _) o,dst)) := by
  let empty := alloc.vec.Vec.new outcome.Place
  obtain ⟨reads,join,len⟩ := s1_spec_exists (gvr_append_elem empty empty (by simp [empty]))
  have eq : reads = empty := by
    apply alloc.vec.Vec.ext
    simpa [empty,alloc.vec.Vec.new] using len
  subst reads
  exact range_with_reads h x y room join

theorem range_without_reads (h : heap.Heap) (x y : outcome.Outcome) (room : 2 ≤ Usize.max)
    {ra rb full : alloc.vec.Vec outcome.Place} {result : outcome.Stepped}
    (join : given.reads_elem_loop rb ra 0#usize = ok full)
    (ordinary : gvrRangeFin h ra rb x y = ok (result,out)) :
    ∃ o, result = .Done full o ∧
      gvrRangeFin h (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) x y =
        ok (.Done (alloc.vec.Vec.new _) o,out) := by
  rw [range_with_reads h x y room join] at ordinary
  rw [range_finish h x y room]
  obtain ⟨⟨pair,dst⟩,strict,rest⟩ := (bind_eq_ok ..).mp ordinary
  simp only [strict,bind_ok,uncurry] at rest ⊢
  cases pair with
  | Violation o =>
    cases ok_injective rest
    exact ⟨o,rfl,rfl⟩
  | Values vs =>
    obtain ⟨⟨outcome,next⟩,value,done⟩ := (bind_eq_ok ..).mp rest
    cases outcome with
    | none => simp [uncurry] at done
    | some o =>
      cases ok_injective done
      exact ⟨o,rfl,by simp [value,uncurry]⟩

theorem value_pair (room : 2 ≤ Usize.max) (ordered : orders.ordered_range h a b = ok (id,out)) :
    gvrRangeFin h (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (.Val a) (.Val b) =
      ok (.Done (alloc.vec.Vec.new _) (.Val id),out) := by
  obtain ⟨vs,call,ids⟩ := strict_pair_values h a b (Array.to_slice (Array.make 2#usize [.Val a,.Val b])) (by
    simp [Array.to_slice,Array.make])
  have pairLen : vs.deref.len = 2#usize := by
    apply UScalar.eq_of_val_eq
    simp [ids,Array.to_slice,Array.make]
  have first : Slice.index_usize vs.deref 0#usize = ok a := by
    simp [ids,Slice.index_usize,Array.to_slice,Array.make]
  have second : Slice.index_usize vs.deref 1#usize = ok b := by
    simp [ids,Slice.index_usize,Array.to_slice,Array.make]
  simp [range_finish h _ _ room,call,lists.range_out,pairLen,first,second,ordered,uncurry]

theorem failed_pair {x y : outcome.Outcome} {step : outcome.Stepped} (room : 2 ≤ Usize.max)
    (failure : S1IsVal x = false ∨ S1IsVal y = false)
    (ordinary : gvrRangeFin h (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) x y = ok (step,out)) :
    ∃ o, step = .Done (alloc.vec.Vec.new _) o ∧
      outcomes.combined h (Array.to_slice (Array.make 2#usize [x,y])) = ok (some o,out) := by
  simp only [range_finish h _ _ room,outcomes.strict,pair_not_values failure,Bool.false_eq_true,↓reduceIte,
    bind_ok,Std.bind_assoc] at ordinary
  obtain ⟨⟨value,dest⟩,merge,done⟩ := (bind_eq_ok ..).mp ordinary
  cases value with
  | none => simp [uncurry] at done
  | some value =>
    simp [uncurry] at done
    obtain ⟨rfl,rfl⟩ := done
    exact ⟨value,rfl,merge⟩

def NumberRange (nodes : List ir.program.Node) (h : heap.Heap) (x y : math.rationals.Rational)
    (id : Usize) (out : heap.Heap) : Prop :=
  ∃ left h1 right h2,
    h.intern (.Num (numDraft x)) = ok (left,h1) ∧ Grew nodes h h1 1 ∧
    h1.intern (.Num (numDraft y)) = ok (right,h2) ∧ Grew nodes h1 h2 1 ∧
    ValueRep nodes h2 left.val (.num (Rational.toQ x)) ∧
    ValueRep nodes h2 right.val (.num (Rational.toQ y)) ∧
    orders.ordered_range h2 left right = ok (id,out) ∧ Grew nodes h2 out 1

theorem number_range {c : Ctx} (env : GvPure ctx h c)
    {x y : math.rationals.Rational}
    (node : ctx.request.values.val[rv.val]? = some (.Range a b))
    (left : ctx.request.values.val[a.val]? = some (.Num x))
    (right : ctx.request.values.val[b.val]? = some (.Num y))
    (vx : Rational.Valid x) (vy : Rational.Valid y)
    (room : h.cells.val.length + 4 ≤ Usize.max) :
    ∃ id out, NumberRange ctx.program.exprs.nodes.val h x y id out ∧
      ItemRead ctx h memo known src (.Range .Number) rv (.Range a b) id out := by
  obtain ⟨i,h1,read1,g1,x1⟩ := s1_value_num env.2.2.1 (by omega) x vx
  have one := g1.2.2.2.1
  obtain ⟨j,h2,read2,g2,y2⟩ := s1_value_num g1.2.1 (by omega) y vy
  have two := g2.2.2.2.1
  have x2 := heapExtends_value g2.1 x1
  have grows1 : Grew ctx.program.exprs.nodes.val h h1 1 :=
    ⟨g1.1,g1.2.1,one,fun small => s1_small_of_interned small g1 (by simp [DraftSmall])⟩
  have grows2 : Grew ctx.program.exprs.nodes.val h1 h2 1 :=
    ⟨g2.1,g2.2.1,two,fun small => s1_small_of_interned small g2 (by simp [DraftSmall])⟩
  have pure2 : GvPure ctx h2 c :=
    ⟨env.1,env.2.1,g2.2.1,env.2.2.2.1,(grows1.trans grows2).2.2.2 env.2.2.2.2.1,
      env.2.2.2.2.2⟩
  obtain ⟨k,dst,ordered,ext,wf,few,small,value⟩ := s1_spec_exists_pair
    (gv_ordered_range pure2 i j _ _ (by omega) x2 y2)
  obtain ⟨bx,callX,goodX⟩ := rationals_fits_ok (Rational.valid_iff.mp vx).1
  obtain ⟨by',callY,goodY⟩ := rationals_fits_ok (Rational.valid_iff.mp vy).1
  obtain rfl := goodX.mpr (Rational.valid_iff.mp vx).2
  obtain rfl := goodY.mpr (Rational.valid_iff.mp vy).2
  have check : given.shape_elem ctx known src (.Range .Number) (.Range a b) = ok true := by
    simp [given.shape_elem,given.try_shape_elem,given.range_end_elem,vec_index_ok left,
      vec_index_ok right,given.try_shape_leaf,callX,callY,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,given.direct_shape]
  refine ⟨k,dst,⟨i,h1,j,h2,?_,grows1,?_,grows2,x2,y2,ordered,ext,wf,few,fun _ => small⟩,
    check,?_,(grows1.trans grows2).trans ⟨ext,wf,few,fun _ => small⟩,_,value⟩
  · rwa [cells.value_num,number_draft_eq,bind_ok] at read1
  · rwa [cells.value_num,number_draft_eq,bind_ok] at read2
  simp only [given.reads_elem,vec_index_ok node,check,bind_ok,ite_true,given.range_end_elem,
    given.reads_leaf,vec_index_ok left,vec_index_ok right,given.shape_leaf,
    given.try_shape_leaf,callX,callY,rational_clone_eq,read1,read2,uncurry,given.direct_shape,
    given.split]
  exact value_pair (by omega) ordered

end Lemma.Machine
