module
public import Proofs.Machine.SuppliedStep
public import Proofs.ExecutionLiteral
public import Proofs.Steps.GivenReadsLeaf
public import Proofs.Steps.ListsIntern

/-! The validated primitive leaves of a request have no place reads. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Ir HeapSpec Lists Lemma.eval

variable {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
    {known : given.KnownPaths} {src : given.Sup} {rv : Usize}

/-- A number interval can add both endpoints and the pair. -/
def itemCells : ir.syntax.Elem → Nat
  | .Range .Number => 3
  | .Measure .Ratio => 11
  | .Range (.Measure .Ratio) => 23
  | _ => 1

/-- A leaf that produces a value without consulting the memo. It is
read the same way at a scalar member or inside a list member. -/
structure ItemRead (ctx : context.Ctx) (h : heap.Heap) (memo : outcome.Memo)
    (known : given.KnownPaths) (src : given.Sup) (e : ir.syntax.Elem) (rv : Usize)
    (raw : request.ReqVal) (id : Usize) (out : heap.Heap) : Prop where
  shape : given.shape_elem ctx known src e raw = ok true
  read : given.reads_elem ctx h memo known src e rv = ok (.Done (alloc.vec.Vec.new _) (.Val id),out)
  grows : Grew ctx.program.exprs.nodes.val h out (itemCells e)
  value : ∃ v, ValueRep ctx.program.exprs.nodes.val out id.val v

theorem scalar_bool {b : Bool}
    (node : ctx.request.values.val[rv.val]? = some (.Bool b))
    (valid : WfHeap ctx.program.exprs.nodes.val h) (room : h.cells.val.length + 2 ≤ Usize.max) :
    ∃ id out, h.intern (.Bool b) = ok (id,out) ∧
      ItemRead ctx h memo known src .Boolean rv (.Bool b) id out := by
  obtain ⟨id,out,ordinary,growth,value⟩ := s1_value_bool valid room b
  refine ⟨id,out,ordinary,?_⟩
  have check : given.shape_elem ctx known src .Boolean (.Bool b) = ok true := by
    simp [given.shape_elem,given.try_shape_elem,given.try_shape_leaf,given.leaf_type,
      given.direct_shape,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  refine ⟨check,?_,⟨growth.1,growth.2.1,growth.2.2.2.1,
    fun small => s1_small_of_interned small growth (by simp [DraftSmall])⟩,_,value⟩
  simp [given.reads_elem,vec_index_ok node,given.reads_leaf,given.shape_leaf,
    given.try_shape_leaf,given.leaf_type,given.direct_shape,ordinary,uncurry]

theorem scalar_number {n : math.rationals.Rational}
    (node : ctx.request.values.val[rv.val]? = some (.Num n))
    (numeric : Rational.Valid n)
    (valid : WfHeap ctx.program.exprs.nodes.val h) (room : h.cells.val.length + 2 ≤ Usize.max) :
    ∃ id out, h.intern (.Num (numDraft n)) = ok (id,out) ∧
      ItemRead ctx h memo known src .Number rv (.Num n) id out := by
  obtain ⟨id,out,ordinary,growth,value⟩ := s1_value_num valid room n numeric
  obtain ⟨wf,fit⟩ := Rational.valid_iff.mp numeric
  obtain ⟨b,call,holds⟩ := rationals_fits_ok wf
  obtain rfl := holds.mpr fit
  refine ⟨id,out,?_,?_⟩
  · rwa [cells.value_num,number_draft_eq,bind_ok] at ordinary
  have check : given.shape_elem ctx known src .Number (.Num n) = ok true := by
    simp [given.shape_elem,given.try_shape_elem,given.try_shape_leaf,given.leaf_type,
      given.direct_shape,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  refine ⟨check,?_,⟨growth.1,growth.2.1,growth.2.2.2.1,
    fun small => s1_small_of_interned small growth (by simp [DraftSmall])⟩,_,value⟩
  simp [given.reads_elem,vec_index_ok node,given.reads_leaf,given.shape_leaf,
    given.try_shape_leaf,given.leaf_type,given.direct_shape,call,rational_clone_eq,ordinary,uncurry]

theorem scalar_text {v : alloc.vec.Vec U32} {ps : List Nat}
    (node : ctx.request.values.val[rv.val]? = some (.Text v)) (points : v.val.map (·.val) = ps)
    (good : ∀ x ∈ ps, ScalarOk x)
    (valid : WfHeap ctx.program.exprs.nodes.val h) (room : h.cells.val.length + 2 ≤ Usize.max) :
    ∃ id out, h.intern (.Text v.deref) = ok (id,out) ∧
      ItemRead ctx h memo known src .Text rv (.Text v) id out := by
  obtain ⟨id,out,ordinary,growth,value⟩ := s1_value_text valid room v.deref ps (by rw [deref_val,points])
  obtain ⟨b,call,holds⟩ := spec_imp_exists (gs_valid_text v.deref)
  have yes : b = true := holds.mpr (by simpa only [deref_val,← points,List.forall_mem_map] using good)
  subst b
  refine ⟨id,out,ordinary,?_⟩
  have check : given.shape_elem ctx known src .Text (.Text v) = ok true := by
    simp [given.shape_elem,given.try_shape_elem,given.try_shape_leaf,given.leaf_type,
      given.direct_shape,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  refine ⟨check,?_,⟨growth.1,growth.2.1,growth.2.2.2.1,
    fun small => s1_small_of_interned small growth (by simp [DraftSmall])⟩,_,value⟩
  simp [given.reads_elem,vec_index_ok node,given.reads_leaf,given.shape_leaf,
    given.try_shape_leaf,given.leaf_type,given.direct_shape,call,ordinary,uncurry]

end Lemma.Machine
