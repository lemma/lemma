module
public import Proofs.Query.RustCloseRoute
public import Proofs.Query.RustWorldGlobalReq
public import Proofs.Steps.GivenRequest
public import Proofs.Steps.GivenArg

/-! Part C10a of goal 5, run 4: **`Machine::visit_given`**, the `given` of a canonical place of a
node that no argument binds, as an `AGiven` of the closure (`givenAt`): its node, its place, the path
of its instance below the root of the node, its definition, label and fallback, the value the
request supplies at its key (node 0 only) and whether a request of the world may supply it
(`World.Supplies`). The panic `has_zero(rel)` is excluded by the premise that the path has no
position `0` below the root of the node (`hz`), which `Demand.given_noZero` (RustCloseNoZero.lean)
gives for a good place in a frame that satisfies `NoZ` and whose node root is its innermost root. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {L : Limits} {wid : Bool} {G : List Key → Prop}

/-- **The `given` that `visit_given` adds for the place `π` met in the node `n`**: none unless `π`
is a `given` that no argument binds. -/
noncomputable def givenAt (w : World) (a : AClosed) (n : Nat) (π : Place) : List AGiven :=
  match π.expr with
  | .given l fb =>
    if π.frame.instance.argument l = none then
      [⟨n, π, π.frame.instance.path.drop (a.base n).length, π.frame.instance.definition, l,
        fb.isSome, if n = 0 then w.ctx.req (π.frame.keyOf l) else none,
        decide (w.Supplies π.frame l)⟩]
    else []
  | _ => []

/-- A `given` added to the closure. -/
theorem machRep_given {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {ps : List Place}
    {M : eval.query.machine.Machine} {a : AClosed} (h : MachRep vals heap ps M a)
    {x : eval.query.machine.GivenAt} {g : AGiven} (hx : GivenRep vals heap ps x g)
    {v : alloc.vec.Vec eval.query.machine.GivenAt} (hv : v.val = M.out.givens.val ++ [x]) :
    MachRep vals heap ps { M with out := { M.out with givens := v } }
      { a with givens := a.givens ++ [g] } :=
  ⟨⟨h.out.kind, h.out.nodes, h.out.placesLen, h.out.ctx, h.out.edges, h.out.places,
    by rw [hv]; exact List.rel_append h.out.givens (List.Forall₂.cons hx List.Forall₂.nil)⟩,
    h.nodesWf, h.nodesGet, h.nodesAll, h.classesWf, h.classesGet, h.classesAll, h.edgesWf,
    h.edgesGet, h.ctx0, h.work, h.classesNz, h.edgesNd⟩

/-- The node of an expression that is a `given` is a `Given` node. -/
theorem exprRep_given {i : Nat} {l : Nat} {fb : Option Expr} (h : ExprRep nodes i (.given l fb)) :
    ∃ u fb', nodes[i]? = some (.Given u fb') ∧ NatRep u l ∧ (fb'.isSome = fb.isSome) := by
  cases h with
  | givenNone h hl => exact ⟨_, none, h, hl, rfl⟩
  | givenSome h hl _ => exact ⟨_, some _, h, hl, rfl⟩

/-- An expression at a `Given` node is a `given`. -/
theorem exprRep_of_given {i : Nat} {e : Expr} {u : Usize} {fb' : Option Usize}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some (.Given u fb')) :
    ∃ l fb, e = .given l fb := by
  cases h <;> simp_all

theorem exprRep_lt {i : Nat} {e : Expr} (h : ExprRep nodes i e) : i < nodes.length := by
  cases h <;> exact (List.getElem?_eq_some_iff.mp (by assumption)).1

end Lemma.Link.QueryClose
