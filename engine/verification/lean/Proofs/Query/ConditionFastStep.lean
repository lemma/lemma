module
public import Generated.Funs
public import Proofs.Query.ConditionFastPlain
public import Proofs.Query.ConditionSolved
public import Proofs.Steps.StepChoose

@[expose] public section

open Aeneas Aeneas.Std Result WP ControlFlow Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.machine QueryContract

variable {ctx : eval.context.Ctx} {h : heap.Heap} {ps : Slice outcome.Place} {made : Slice Usize}
  {p : outcome.Place} {y : Place} {i j id : Usize} {choice : Bool}

private theorem one_branch {xs : List (Expr × Expr)} {x : Expr} {ty : Ty}
    {bs : alloc.vec.Vec ir.program.Branch} {nodes : List ir.program.Node}
    (branches : BranchesRep nodes bs.val xs)
    (one : singleChoice (.choose x xs ty) = true) : bs.len = 1#usize := by
  apply usize_ext
  have count := s1_branches_length branches
  cases xs with
  | nil => contradiction
  | cons a rest =>
    cases rest with
    | nil => exact count
    | cons => contradiction

/-- Only the false return matters. On that path a single choice sets
    the first bit and requires it to have been clear. -/
def FlagStep (x : Expr) (old next stop : Bool) : Prop :=
  stop = false → probe x = false ∧ (old = true → next = true) ∧
    (singleChoice x = true → old = false ∧ next = true)

set_option maxHeartbeats 850000 in
theorem fast_step (seen : made.val[i.val]? = some id) (loc : ps.val[id.val]? = some p)
    (rep : PlaceRep ctx.program.exprs.nodes.val h p y) (inc : i + 1#usize = ok j)
    (choice : Bool) :
    ∃ next stop, can_split_loop.body ctx.annotations ctx.tables ctx.request ps made
      ctx.program choice false i = ok (cont (ctx.program,next,stop,j)) ∧
      FlagStep y.expr choice next stop := by
  have lt := (slice_len_lt made i).mpr (List.getElem?_eq_some_iff.mp seen).1
  simp only [can_split_loop.body,lt,↓reduceIte,Bool.false_eq_true,slice_index_ok seen,
    slice_index_ok loc,bind_ok,probe_spec rep]
  cases test : probe y.expr
  case true =>
    simp only [↓reduceIte,bind_ok,uncurry,inc]
    exact ⟨_,_,rfl,fun hit => by contradiction⟩
  simp only [Bool.false_eq_true,↓reduceIte]
  have expr := rep.2
  generalize y.expr = x at expr test ⊢
  obtain ⟨node,cell⟩ : ∃ node, ctx.program.exprs.nodes.val[p.expr.val]? = some node := by
    cases expr <;> exact ⟨_,by assumption⟩
  simp only [vec_index_ok cell,bind_ok]
  cases expr <;> (simp_all only [Option.some.injEq]; subst node)
  all_goals try exact ⟨choice,false,by simp only [uncurry,bind_ok],
    fun _ => ⟨test,fun h => h,fun one => by contradiction⟩⟩
  rename_i d bs t x xs ty hd branches ht form
  by_cases one : bs.len = 1#usize
  · exact ⟨true,choice,by simp only [one,↓reduceIte,uncurry,bind_ok],
      fun off => ⟨test,fun _ => rfl,fun _ => ⟨off,rfl⟩⟩⟩
  · exact ⟨choice,false,by simp only [one,↓reduceIte,uncurry,bind_ok],
      fun _ => ⟨test,fun h => h,fun h => (one (one_branch branches h)).elim⟩⟩

end Lemma.Ir.Execution.Conditions
