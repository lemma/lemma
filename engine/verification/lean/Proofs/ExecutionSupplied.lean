module
public import Proofs.ExecutionScalar
public import Proofs.Machine.SuppliedLeaf

/-! Resolve a supplied value at the heap returned by the path walk. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lemma.Machine

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h : heap.Heap} {ctx : context.Ctx}
    {c : Ctx} {memo : outcome.Memo} {bound : Nat}

inductive Independent : Elem → Prop where
  | boolean : Independent .boolean
  | number : Independent .number
  | text : Independent .text
  | range : Independent (.range .number)

def ScalarResult (host : storage.Storage M) (state : M) (m : Machine)
    (live : M → List Event → Prop) (prior : List Event)
    (bound : Nat) (h : heap.Heap) (value : request.ReqVal)
    (delivered : Usize → heap.Heap → Prop) : Prop :=
  ∃ writes, ScalarWrites bound writes ∧ ∃ next,
    (∃ id out, paths.try_scalar host h value state = ok (.Ok (some id),out,next) ∧
      delivered id out ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
    ∃ reason, paths.try_scalar host h value state = ok (.Err reason,h,next) ∧
      GrowthStop m (prior ++ writes) reason

theorem StrictHost.scalar_result (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {nodes : List ir.program.Node} (valid : WfHeap nodes h)
    (room : h.cells.val.length + 2 ≤ Usize.max) (small : h.cells.val.length ≤ bound)
    {d : heap.Draft} {length : Option Usize} {limit : Nat} {id : Usize} {out : heap.Heap}
    (kind : Literal d length limit) (size : limit ≤ max 2048 bound)
    (intern : h.intern d = ok (id,out)) {value : request.ReqVal} {delivered : Usize → heap.Heap → Prop}
    (read : delivered id out)
    (sim : ∀ result dst next, literalCall host state h d length = ok (result,dst,next) →
      paths.try_scalar host h value state =
        ok ((match result with | .Ok k => .Ok (some k) | .Err reason => .Err reason),dst,next)) :
    ScalarResult host state m live prior bound h value delivered := by
  obtain ⟨_,charge,next,call⟩ := b.scalar_call width here paid valid room small kind size intern
  refine ⟨_,charge,next,?_⟩
  rcases call with ⟨made,alive,pass⟩ | ⟨reason,denied,stop⟩
  · exact .inl ⟨id,out,sim _ _ _ made,read,alive,pass⟩
  · exact .inr ⟨reason,sim _ _ _ denied,stop⟩

theorem StrictHost.supplied_scalar (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (valid : WfHeap ctx.program.exprs.nodes.val h)
    (room : h.cells.val.length + 2 ≤ Usize.max) (small : h.cells.val.length ≤ bound)
    {d l : Nat} {e : ir.syntax.Elem} {E : Elem} {value : ReqVal} {rv : Usize} {src : given.Sup}
    (typed : ElemRep e E) (rep : ReqValRep ctx.request.values.val h rv.val value)
    (fit : value.index ≤ bound) (shape : Shape c d l (.elem E) value)
    (known : given.KnownPaths) (memo : outcome.Memo)
    (single : ∀ a b, ctx.request.values.val[rv.val]? ≠ some (.Range a b)) :
    ∃ raw, ctx.request.values.val[rv.val]? = some raw ∧
      ((¬ Independent E ∧ paths.try_scalar host h raw state = ok (.Ok none,h,state)) ∨
        ScalarResult host state m live prior bound h raw (ItemRead ctx h memo known src e rv raw)) := by
  cases rep with
  | @bool _ flag node =>
    cases shape
    cases e <;> try exact False.elim typed
    obtain ⟨id,out,intern,read⟩ := scalar_bool (known := known) (src := src)
      (memo := memo) node valid room
    refine ⟨_,node,.inr (b.scalar_result width here paid valid room small (.boolean flag)
      (Nat.zero_le _) intern read ?_)⟩
    intro result dst next call
    change h.try_bare host (.Bool flag) state = _ at call
    cases result <;> simp [paths.try_scalar,heap.Heap.try_bool,call,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | @num _ r q node wf eq =>
    cases shape with
    | number fits =>
      cases e <;> try exact False.elim typed
      have good := Rational.valid_iff.mpr ⟨wf,by rw [eq]; exact fits⟩
      obtain ⟨id,out,intern,read⟩ := scalar_number (known := known) (src := src)
        (memo := memo) node good valid room
      obtain ⟨_,charge,next,call⟩ := b.number width here paid valid room small good intern
      refine ⟨_,node,.inr ⟨_,charge,next,?_⟩⟩
      rcases call with ⟨made,alive,pass⟩ | ⟨reason,denied,stop⟩
      · exact .inl ⟨id,out,by simp [paths.try_scalar,made,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch],read,alive,pass⟩
      · exact .inr ⟨reason,by simp [paths.try_scalar,denied,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from],stop⟩
  | @text _ v points node same =>
    cases shape with
    | text _ chars =>
      cases e <;> try exact False.elim typed
      obtain ⟨id,out,intern,read⟩ := scalar_text (known := known) (src := src)
        (memo := memo) node same chars valid room
      have count : v.deref.len.val ≤ bound := by
        simpa [ReqVal.index,← same,deref_val] using fit
      refine ⟨_,node,.inr (b.scalar_result width here paid valid room small
        (.words (.text v.deref) count) (le_max_right _ _) intern read ?_)⟩
      intro result dst next call
      change h.try_payload U32.Insts.Lemma_irEvalHeapPayload host (.Text v.deref) v.deref.len state = _ at call
      cases result <;> simp [paths.try_scalar,heap.Heap.try_text,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  | amount node | ratio node =>
    cases shape
    exact ⟨_,node,.inl ⟨(fun h => by cases h),rfl⟩⟩
  | range node => exact (single _ _ node).elim
  | list node | rows node => cases shape

end Lemma.Ir.Execution
