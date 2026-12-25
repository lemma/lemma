module
public import Proofs.Query.InspectionForms
public import Proofs.Steps.GivenArg

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Inspection

open Lemma.eval query.inspection QueryRequired InspectionScan InspectionMarks Lemma.Link.Lists

variable {memo : outcome.Memo} {nodes : List ir.program.Node} {c : Ctx} {es : List Entry}
    {bound n : Nat} {keys : Set Key} {scan dst : query.inspection.Scan} {h out : heap.Heap} {e : Entry}

variable {M : Type} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event}

open plan.occurrences.Direct.Insts

variable {host : storage.Storage M} {ctx : eval.context.Ctx} {p : outcome.Place}
    {Φ : Frame} {x : Expr} {reads : List Place} {result : Outcome}

variable {l : Nat} {fb : Option Expr} {t inst u : Usize} {actual : Option Usize}

theorem supplied_argument
    (ready : Ready ctx.program.exprs.nodes.val c es memo bound keys (n+1) scan h)
    (answer : IsAnswer c es) (get : es[n]? = some ⟨⟨Φ,.given l fb⟩,result,reads⟩)
    (active : scan.marks.val[n]? = some true) (exprs : WfExprs ctx.program.exprs.nodes.val)
    (scope : cells.frame_instance h p.frame = ok inst)
    (form : ctx.program.exprs.nodes.val[p.expr.val]? = some (.Given u actual))
    (arg : cells.instance_argument h inst u = ok (some t))
    {τ : Thunk} (found : Φ.instance.argument l = some τ)
    (thunk : ThunkRep ctx.program.exprs.nodes.val h t.val τ)
    : MarkOnly ctx memo p scan h c es bound keys n := by
  intro M host state
  obtain ⟨dst,run,len,marked⟩ := spec_imp_exists (binding_read ready.2.1 exprs ready.2.2.1
    answer get (marks := scan.marks.slice) (Nat.le_of_succ_le ready.size.1)
    thunk (fun _ _ eq => .bound (by rw [found,eq])))
  unfold Scan.visit
  simp only [scope,arg,vec_index_ok form,bind_ok,alloc.vec.Vec.deref_mut,lift,uncurry,run]
  refine ⟨_,rfl,rfl,?_⟩
  refine ready.marked answer get active ?_ len ?_ rfl
  · rintro k ⟨j,eq,free,_⟩
    cases eq
    simp [found] at free
  intro j a ha
  refine (marked j a ha).trans ?_
  apply or_congr_right
  constructor
  · rintro ⟨x,Ψ,eq,same⟩
    rw [same]
    exact .bound (by rw [found,eq])
  · intro edge
    generalize a.place = ρ at edge ⊢
    cases edge with
    | bound hit => exact ⟨_,_,Option.some.inj (found.symm.trans hit),rfl⟩
    | strict part => simp [Expr.strictParts,Expr.bodyOp?] at part

theorem no_given_edge (free : Φ.instance.argument l = none) (P : Program) (ρ : Place) :
    ¬Edge P ⟨Φ,.given l fb⟩ ρ := by
  intro edge
  cases edge with
  | bound hit => rw [free] at hit; cases hit
  | strict part => simp [Expr.strictParts,Expr.bodyOp?] at part

theorem fallback {j : Usize}
    (ready : Ready ctx.program.exprs.nodes.val c es memo bound keys (n+1) scan h)
    (answer : IsAnswer c es) (get : es[n]? = some ⟨⟨Φ,.given l (some x)⟩,result,reads⟩)
    (active : scan.marks.val[n]? = some true)
    (scope : cells.frame_instance h p.frame = ok inst)
    (form : ctx.program.exprs.nodes.val[p.expr.val]? = some (.Given u (some j)))
    (arg : cells.instance_argument h inst u = ok none)
    (free : Φ.instance.argument l = none)
    : MarkOnly ctx memo p scan h c es bound keys n := by
  intro M host state
  unfold Scan.visit
  simp only [scope,arg,vec_index_ok form,bind_ok,core.option.Option.is_none,
    Option.isNone_some,Bool.false_eq_true,↓reduceIte]
  refine ⟨_,rfl,rfl,?_⟩
  refine ready.marked answer get active (by simp [Leaf]) rfl ?_ rfl
  intro i a _
  exact (or_iff_left (no_given_edge free c.prog a.place)).symm

end Lemma.Ir.Execution.Inspection
