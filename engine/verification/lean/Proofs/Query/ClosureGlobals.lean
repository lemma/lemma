module
public import Proofs.Query.ClosureVisit
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure WorldStorage
open plan.occurrences.Direct.Insts QuerySearch Lemma.Size

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record slot stride pair way : Usize}
    {bound : Nat} {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec}
    {id : Usize} {π : Place} {pi : eval.outcome.Place}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Link.PathsSpec

open Globals

open Aeneas.Std.ControlFlow

variable {C : Caps} {ctx : context.Ctx} {S : Start} {P fee g : Nat} {rt : Rate}

variable {setSize edgeSize : Usize}

open Lemma.Link.Lists TableSpec

open RoomUnit Meas QueryHnf Hnf QueryWorld

theorem WalkHost.closure_globals {header edge Ustride integer pivot : Usize} {abi : InferenceLayout}
    (b : WalkHost host m live word entry place flag record slot stride pair way)
    (layout : WalkLayout m place flag record slot stride pair way bound)
    (sets : SlotsAt IdSet host m live setSize) (edges : SlotsAt StepE host m live edgeSize)
    (setBytes : bound * setSize.val < 2 ^ (m.bits - 1))
    (edgeBytes : bound * edgeSize.val < 2 ^ (m.bits - 1))
    (sites : SiteHost host m live word entry header edge)
    (candidates : CandidateHost host m live word entry Ustride bound)
    (physical : ObservedHost host m live abi) (native : abi.Native)
    (terms : FreshHost (Usize × plan.measures.Wide) host m live abi.term)
    (axes : ColumnHost host m live word measureLimit)
    (headers : FreshHost (alloc.vec.Vec eval.query.hnf.Integer) host m live abi.row)
    (coeff : FreshHost eval.query.hnf.Integer host m live integer) (size : integer.val ≤ 48)
    (limbs : FreshHost U32 host m live 4#usize)
    (pivots : FreshHost eval.query.hnf.Pivot host m live pivot) (pivotSize : pivot.val ≤ 48)
    (V : WideEnv C ctx nodes c S P rt fee) (visit : VisitCalls host m live C ctx nodes c S P rt bound)
    {U : Nat} (cap : UnitsCap ctx U)
    (rows : defRowsFrom ctx.program.definitions.val 0 ≤ bound)
    (work : c.prog.unitWork c.ann ≤ stepRoom)
    (capacity : C.walk + walkAdds C U ≤ bound) (allEdges : C.walk * walkAdds C U ≤ bound) :
    ClosureGlobals host m live C ctx nodes c S P rt fee U bound := by
  intro W heap ps state prior i d l Φ fb rest kind read made defEq member space here paid
  exact b.global_reads layout sets edges setBytes edgeBytes sites candidates physical native terms
    axes headers coeff size limbs pivots pivotSize V visit rest kind read made defEq member cap
    (by rw [rest.held.same]; exact rows) work capacity allEdges space here paid

end Lemma.Ir.Execution
