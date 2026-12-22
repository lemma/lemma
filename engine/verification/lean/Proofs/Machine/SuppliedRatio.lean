module
public import Proofs.Machine.SuppliedRange
public import Proofs.Steps.GivenReadsLeaf
public import Proofs.Steps.GivenCloseRatio

/-! The two ends of a supplied ratio interval use the ordinary ratio
reader, independently of the direction of the interval. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine
open Lemma.Link Lemma.Ir HeapSpec Lists Lemma.eval

variable {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
    {known : given.KnownPaths} {src : given.Sup} {rv a b : Usize}
    {c : Ctx} {d label : Nat} {t : Ty} {value : ReqVal}

theorem ratio_range_values
    (rep : ReqValRep ctx.request.values.val h rv.val value)
    (shape : Shape c d label (.elem (.range (.measure .ratio))) value)
    (node : ctx.request.values.val[rv.val]? = some (.Range a b)) :
    64 ≤ value.cost ∧ ∃ x u y v,
      ctx.request.values.val[a.val]? = some (.Ratio x u) ∧ Rational.Valid x ∧
      ctx.request.values.val[b.val]? = some (.Ratio y v) ∧ Rational.Valid y := by
  cases shape with
  | range left right =>
    cases rep with
    | range get px py =>
      rw [node] at get
      cases Option.some.inj get
      cases left with
      | ratio fitsX =>
        cases right with
        | ratio fitsY =>
          cases px with
          | ratio first wfX x =>
            cases py with
            | ratio second wfY y =>
              exact ⟨le_rfl,_,_,_,_,first,Rational.valid_iff.mpr ⟨wfX,by rw [x]; exact fitsX⟩,
                second,Rational.valid_iff.mpr ⟨wfY,by rw [y]; exact fitsY⟩⟩

theorem ratio_range_read {x y : math.rationals.Rational} {u v : request.RatioUnit}
    (node : ctx.request.values.val[rv.val]? = some (.Range a b))
    (first : ctx.request.values.val[a.val]? = some (.Ratio x u)) (vx : Rational.Valid x)
    (second : ctx.request.values.val[b.val]? = some (.Ratio y v)) (vy : Rational.Valid y)
    {o1 o2 : outcome.Outcome} {h1 h2 : heap.Heap}
    (readX : given.reads_ratio ctx h src x u = ok (.Done (alloc.vec.Vec.new _) o1,h1))
    (readY : given.reads_ratio ctx h1 src y v = ok (.Done (alloc.vec.Vec.new _) o2,h2)) :
    let e := ir.syntax.Elem.Range (.Measure .Ratio)
    given.shape_elem ctx known src e (.Range a b) = ok true ∧
    given.reads_elem ctx h memo known src e rv =
      gvrRangeFin h2 (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) o1 o2 := by
  obtain ⟨bx,callX,goodX⟩ := rationals_fits_ok (Rational.valid_iff.mp vx).1
  obtain ⟨by',callY,goodY⟩ := rationals_fits_ok (Rational.valid_iff.mp vy).1
  obtain rfl := goodX.mpr (Rational.valid_iff.mp vx).2
  obtain rfl := goodY.mpr (Rational.valid_iff.mp vy).2
  dsimp only
  constructor
  · simp [given.shape_elem,given.try_shape_elem,given.range_end_elem,vec_index_ok first,
      vec_index_ok second,given.try_shape_leaf,callX,callY,core.result.Result.Insts.CoreOpsTry.branch,
      given.direct_shape,uncurry]
  · simp only [given.reads_elem,vec_index_ok node,given.shape_elem,given.try_shape_elem,
      given.range_end_elem,vec_index_ok first,vec_index_ok second,given.try_shape_leaf,
      callX,callY,core.result.Result.Insts.CoreOpsTry.branch,given.direct_shape,bind_ok,uncurry,
      ite_true,given.reads_leaf,given.shape_leaf,readX,readY,given.split]
    rfl

theorem ratio_range_type (ty : TyRep (.Elem (.Range (.Measure .Ratio))) t) :
    t = .elem (.range (.measure .ratio)) := by
  cases t <;> try contradiction
  rename_i e
  cases e <;> try contradiction
  rename_i r
  cases r <;> try contradiction
  rename_i m
  cases m <;> first | rfl | contradiction

end Lemma.Machine
