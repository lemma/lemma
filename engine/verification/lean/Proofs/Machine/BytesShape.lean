module
public import Proofs.Machine.BytesShapeUnits
public import Proofs.Query.GivenTypeSpace

/-! The short circuits in the generated shape checks. A dimension
mismatch discards a fully built dimension, a missing site discards its
segments, and a rejected left endpoint skips the right one. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryWorld
open Lemma.Proofs Lemma.eval.given Lemma.Ir

namespace Lemma.Machine.GlobalBytes

def ShapeLeaf (ctx : eval.context.Ctx) (h : eval.heap.Heap) (s : Sup) (e : ir.syntax.Elem)
    (rv : eval.request.ReqVal) (b : Bool) :=
  shape_leaf ctx h s e rv = ok b ∧
  ∀ dim n fs, e = .Measure (.Dimension dim) → rv = .Amount n fs →
    fs.val.length ≤ 2^28 ∧ ∃ fit, math.rationals.fits n = ok fit ∧
      if fit then ∃ empty, fs.is_empty = ok empty ∧
        if empty then b = false else ∃ pass,
          units_ok ctx h s fs.deref = ok pass ∧ TestsPath ctx h s fs.deref pass ∧
          if pass then ∃ pairs wide, measure_exponents fs.deref = ok pairs ∧
            CountedPushPath (measureBody fs.deref) fs.val.length 16 (alloc.vec.Vec.new _) pairs ∧
            ctx.factors_dimension pairs.deref = ok wide ∧ DimensionPath ctx pairs.deref wide ∧
            eval.context.same_wide_dimension wide.deref dim.deref = ok b
          else b = false
      else b = false

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {h : eval.heap.Heap} {s : Sup}
  {e : ir.syntax.Elem} {rv : eval.request.ReqVal} {b : Bool} {i : Nat} {x : ReqVal}

theorem shapeLeaf (env : DimensionEnv ctx) (wf : WfHeap nodes h)
    (val : ReqValRep ctx.request.values.val h i x) (cap : x.cost + 64 ≤ 2^32)
    (slot : ctx.request.values.val[i]? = some rv) (call : shape_leaf ctx h s e rv = ok b) :
    ShapeLeaf ctx h s e rv b := by
  refine ⟨call,?_⟩
  rintro dim n fs rfl rfl
  cases val with
  | @amount i r v nq fl get valid rat factors =>
    rw [slot] at get
    cases Option.some.inj get
    have rel : List.Forall₂ (ReqFactorRep h) fs.deref.val fl := by simpa using factors
    have size := factorLimit rel cap
    dsimp only [shape_leaf] at call
    obtain ⟨fit,test,call⟩ := (bind_eq_ok ..).mp call
    refine ⟨by simpa using size,fit,test,?_⟩
    split <;> rename_i result
    · rw [ite_eq_left result] at call
      obtain ⟨empty,skip,call⟩ := (bind_eq_ok ..).mp call
      refine ⟨empty,skip,?_⟩
      split <;> rename_i zero
      · rw [ite_eq_left zero] at call
        exact (Result.ok_injective call).symm
      rw [ite_eq_right zero] at call
      obtain ⟨pass,check,call⟩ := (bind_eq_ok ..).mp call
      refine ⟨pass,check,testsPath wf rel cap check,?_⟩
      split <;> rename_i done
      · rw [ite_eq_left done] at call
        obtain ⟨pairs,measure,call⟩ := (bind_eq_ok ..).mp call
        obtain ⟨wide,sum,compare⟩ := (bind_eq_ok ..).mp call
        have path := measurePairs size measure
        have len : pairs.deref.val.length ≤ 2^28 := by simpa [path.2.1] using size
        exact ⟨pairs,wide,measure,by simpa using path,sum,dimensionPath env len sum,compare⟩
      rw [ite_eq_right done] at call
      exact (Result.ok_injective call).symm
    rw [ite_eq_right result] at call
    exact (Result.ok_injective call).symm
  | _ => simp_all only [Option.some.injEq,reduceCtorEq]

def ShapeElement (ctx : eval.context.Ctx) (h : eval.heap.Heap) (s : Sup) (e : ir.syntax.Elem)
    (rv : eval.request.ReqVal) (b : Bool) :=
  shape_elem ctx h s e rv = ok b ∧ ElemSpace e ∧
  match e with
  | .Range r => ∀ lo hi, rv = .Range lo hi → ∃ en a test,
      range_end_elem r = ok en ∧ ElemSpace en ∧ ctx.request.values.val[lo.val]? = some a ∧
      ShapeLeaf ctx h s en a test ∧
      if test then ∃ v, ctx.request.values.val[hi.val]? = some v ∧ ShapeLeaf ctx h s en v b
      else b = false
  | _ => ShapeLeaf ctx h s e rv b

theorem shapeElement (env : DimensionEnv ctx) (wf : WfHeap nodes h) (space : ElemSpace e)
    (val : ReqValRep ctx.request.values.val h i x) (cap : x.cost + 64 ≤ 2^32)
    (slot : ctx.request.values.val[i]? = some rv) (call : shape_elem ctx h s e rv = ok b) :
    ShapeElement ctx h s e rv b := by
  refine ⟨call,space,?_⟩
  cases e with
  | Range r =>
    rintro lo hi rfl
    cases val with
    | range get left right =>
      rw [slot] at get
      cases Option.some.inj get
      rw [ReqVal.cost] at cap
      dsimp only [shape_elem] at call
      obtain ⟨en,copy,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨a,atLo,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨test,first,call⟩ := (bind_eq_ok ..).mp call
      have paid : ElemSpace en := by
        cases r <;> simp only [range_end_elem,copy_meas_ok,bind_ok,Result.ok.injEq] at copy
        · subst en; trivial
        · subst en; exact space
      have getLo := QueryCanon.vec_index_eq_ok atLo
      refine ⟨en,a,test,copy,paid,getLo,shapeLeaf env wf left (by omega) getLo first,?_⟩
      split <;> rename_i condition
      · rw [ite_eq_left condition] at call
        obtain ⟨v,atHi,second⟩ := (bind_eq_ok ..).mp call
        have getHi := QueryCanon.vec_index_eq_ok atHi
        exact ⟨v,getHi,shapeLeaf env wf right (by omega) getHi second⟩
      rw [ite_eq_right condition] at call
      exact (Result.ok_injective call).symm
    | _ => simp_all only [Option.some.injEq,reduceCtorEq]
  | _ => exact shapeLeaf env wf val cap slot call

end Lemma.Machine.GlobalBytes
