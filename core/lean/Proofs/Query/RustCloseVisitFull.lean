module
public import Proofs.Query.RustCloseVisit
public import Proofs.Query.RustCloseVisitGlobal

/-! Part C10a of goal 5, run 6: **`Machine::visit`, both branches** (`visit_specL`).

The visited place `π` of the id `c`, met in the node `node`, is the canonical place of a place `ρ`
asked for in the run of the entry `π₀` (`Asked`, `Done`); it is finished (met by `route`) or asked
for itself (met by `globals`, `Asked.global`), so `World::record` is `record_finL` or
`record_specC` (`record_metL`). Then its `given` (`visit_given_specL`), its reads
(`visit_loop_specL`) and, when it is an open `given`, its global reads (`visit_global_specL`).

The post is what the loop of `close` carries: the closure grown (`AExt`, `WorkMet`), the `given`s
exactly those of `a` and the one of `π`, every place met new either the canonical place of a read of
`π` (finished, met in `node` as the read or as the entry of its node) or a place of the `Globals`
(`GlobalMet`), every read of `π` routed or a global read, and every global read placed at the end
of a walk from node 0 (`ClosedCore.globals`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.Closure
  Lemma.Link.QueryTable Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust
  Lemma.Ir.FramesSitedProof

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {L : Limits} {wid : Bool} {G : List Key → Prop}

/-- **A place met new by a visit** of `π` in `node` from `a`, at the table `T'`, `ps'` and world
`W'`, in the closure `a'`: the canonical place of a read of `π` followed (finished, met in `node`
as the read, below the root of `node`, or as the entry of its node), or a place of the `Globals` of `π` (`GlobalMet`). -/
def VisitNew (w : World) (π₀ : Place) (kind : ClosureKind) (π : Place) (node : Nat) (a : AClosed)
    (T' : List Key) (ps' : List Place) (W' : eval.query.world.World) (a' : AClosed) (n : Nat)
    (σ : Place) : Prop :=
  (∃ ρ', MayRead' w π ρ' ∧ Follows w kind ρ' ∧ Done w T' ρ' σ ∧
    (∃ c : Nat, ps'[c]? = some σ ∧ W'.finished.val[c]? = some true) ∧
    ((n = node ∧ σ = ρ' ∧ Innermost ρ'.frame.instance.path (a.base node).length ∧
        a.base node <+: ρ'.frame.instance.path) ∨
      (a'.entry n = some σ ∧ ∃ lbl, (node, lbl, n) ∈ a'.edges))) ∨
  (GlobalMet w π₀ T' ps' a' n σ ∧ OpenRead w π σ ∧ Follows w kind σ ∧ ∃ es C, CWalk a' 0 es n C)

/-- **An edge made by a visit** of `π` in `node`: an edge of `route` for a read `ρ'` of `π` followed,
below the root of `node`, with its canonical place, or a class edge. -/
def VisitEdge (w : World) (kind : ClosureKind) (π : Place) (node : Nat) (a : AClosed)
    (T' : List Key) (a' : AClosed) (e : Nat × Key × Nat) : Prop :=
  (∃ ρ', MayRead' w π ρ' ∧ Follows w kind ρ' ∧ a.base node <+: ρ'.frame.instance.path ∧
    ∃ π', Done w T' ρ' π' ∧ RouteEdge a' node ρ' π' e) ∨ ClassEdgeOK w a' e

end Lemma.Link.QueryClose
