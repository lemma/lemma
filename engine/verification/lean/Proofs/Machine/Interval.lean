module
public import Proofs.Steps.StepStrict
public import Specification.Ir.StrictStorage

/-! Range operands on the checked stack use local arrays. They identify
exactly the same read places as the vectors of the direct step. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.eval Lemma.Ir.Execution Lemma.Link Lemma.Ir

def intervalOp : ir.program.Node → Option (steps.StrictKind × Slice Usize)
  | .Lower a => some (.Lower,Array.to_slice (Array.make 1#usize [a]))
  | .Upper a => some (.Upper,Array.to_slice (Array.make 1#usize [a]))
  | .Range a b => some (.Range,Array.to_slice (Array.make 2#usize [a,b]))
  | .Member a b => some (.Member,Array.to_slice (Array.make 2#usize [a,b]))
  | _ => none

theorem interval_read {ctx : context.Ctx} {p : outcome.Place} {e : Expr}
    {node : ir.program.Node} {kind : steps.StrictKind} {es : Slice Usize}
    {h : heap.Heap} {memo : outcome.Memo} {atPos : Usize} {keep : Bool}
    (expression : ExprRep ctx.program.exprs.nodes.val p.expr.val e)
    (found : ctx.program.exprs.nodes.val[p.expr.val]? = some node)
    (selected : intervalOp node = some (kind,es)) :
    strictArity e = some es.val.length ∧
    (∃ xs, List.Forall₂ (ExprRep ctx.program.exprs.nodes.val) (es.val.map (·.val)) xs) ∧
    steps.step_with_reads ctx h memo p atPos keep =
      steps.step_strict h memo p kind es := by
  unfold steps.step_with_reads
  rw [s1_node_index ctx p _ found,bind_ok]
  have active : ∀ x, ctx.program.exprs.nodes.val[p.expr.val]? = some x → intervalOp x ≠ none := by
    intro x hx
    rw [Option.some.inj (hx.symm.trans found),selected]; simp
  cases expression with
  | @lower _ a _ hn first | @upper _ a _ hn first =>
    rw [hn] at found
    cases found
    simp only [intervalOp,Option.some.injEq,Prod.mk.injEq] at selected
    obtain ⟨rfl,rfl⟩ := selected
    obtain ⟨v,read,content⟩ := s1_spec_exists (s1_one_id a)
    have same : v.deref = Array.to_slice (Array.make 1#usize [a]) :=
      Slice.ext _ _ (by rw [deref_val,content]; rfl)
    exact ⟨rfl,⟨_,.cons first .nil⟩,by simp only [read,bind_ok,same]⟩
  | @range _ a b _ _ hn first second | @member _ a b _ _ hn first second =>
    rw [hn] at found
    cases found
    simp only [intervalOp,Option.some.injEq,Prod.mk.injEq] at selected
    obtain ⟨rfl,rfl⟩ := selected
    obtain ⟨v,read,content⟩ := s1_spec_exists (s1_two_ids a b)
    have same : v.deref = Array.to_slice (Array.make 2#usize [a,b]) :=
      Slice.ext _ _ (by rw [deref_val,content]; rfl)
    exact ⟨rfl,⟨_,.cons first (.cons second .nil)⟩,by simp only [read,bind_ok,same]⟩
  | _ =>
    clear found
    exact (active _ (by assumption) rfl).elim

end Lemma.Machine
