module
public import Proofs.Query.QueryEntryHost

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure WorldStorage
open plan.occurrences.Direct.Insts QuerySearch Lemma.Size

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record slot stride pair way : Usize}
    {bound : Nat} {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec}
    {π : Place} {pi : eval.outcome.Place}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Link.PathsSpec

open Globals

open Aeneas.Std.ControlFlow

variable {C : Caps} {ctx : context.Ctx} {S : Start} {P fee g : Nat} {rt : Rate}

variable {setSize edgeSize : Usize}

open Lemma.Link.Lists TableSpec

open RoomUnit Meas QueryHnf Hnf QueryWorld


open QueryContract QueryGraph

def WideningStorage (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (c : Ctx) (S : Start) (word entry place flag record slot part : Usize) (bound : Nat) :=
  let w := c.widening c.ann
  RoundStorage host m live (wide c) c S word entry place flag record slot part
    (w.places c.ann S) (w.runs c.ann S) (w.width c.ann S) (w.listLen c.ann S) bound

set_option maxHeartbeats 1500000 in
/-- Derive the checked query from the represented request and memo. The caller
    supplies layouts and machine room, including the tables used by global visits. -/
theorem ClosureHost.public_query {header edge Ustride integer pivot : Usize} {abi : InferenceLayout}
    {part link keySize dense runStride : Usize}
    (closure : ClosureHost host m live word entry place flag record slot runStride bound)
    (out : OutputStorage host m live bound)
    (slots : SlotsAt eval.query.ways.Way host m live way)
    (wayBytes : way.val < 2 ^ (m.bits - 1)) (entries : FreshHost outcome.Entry host m live dense)
    (keys : SlotsAt query.machine.KeySet host m live keySize)
    (bytes : bound * keySize.val < 2 ^ (m.bits - 1))
    (fresh : FreshHost eval.outcome.Place host m live place)
    {es : List Entry} {memo : outcome.Memo}
    (hin : QueryInputs ctx heap c memo es pi π) (memoSize : es.length ≤ bound)
    (buffers : WideningStorage host m live c π.frame.start word entry place flag record slot part bound)
    (links : SlotsAt (Option eval.query.ways.Link) host m live link)
    (linkBytes : bound * link.val < 2 ^ (m.bits - 1))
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

    (rows : defRowsFrom ctx.program.definitions.val 0 ≤ bound)
    (capacity : let C := capsOf c (c.widening c.ann) π.frame.start
                C.walk + walkAdds C (c.prog.unitWork c.ann) ≤ bound)
    (allEdges : let C := capsOf c (c.widening c.ann) π.frame.start
                C.walk * walkAdds C (c.prog.unitWork c.ann) ≤ bound)
    (parts : 2 + 2 * c.prog.mostParts ≤ bound)
    (room : 64 * (heap.cells.val.length + queryCost c π) < 2 ^ Usize.numBits)
    (space : 18 * (heap.cells.val.length + queryCost c π + queryReserve c π + 1) + 1 ≤ bound)
    (active : live state prior) (paid : Passed m prior) :
    eval.query.try_query host ctx heap memo pi state ⦃ r =>
      WorldEnded m live prior id (eval.query ctx heap memo pi) r ⦄ := by
  obtain ⟨_,_,_,_,_,_,V,hU,_,_,_⟩ := query_start hin room
  have work : c.prog.unitWork c.ann ≤ stepRoom := by
    have limit := usize_max_lt room
    unfold Full queryCost traversalCost at limit
    dsimp only at limit
    omega
  have visit : VisitCalls host m live (capsOf c (c.widening c.ann) π.frame.start) ctx
      ctx.program.exprs.nodes.val c π.frame.start ((c.widening c.ann).places c.ann π.frame.start)
      (queryRate c π.frame.start) bound := wide_visits (ctx := ctx) (nodes := ctx.program.exprs.nodes.val)
    hin.setup hin.representable hin.precision (seen_wide wide_table)
    (bounds (countable_wide hin.setup π.frame)) capsOf_caps (junctions_within _ _)
    (fun k rv h => Ctx.le_values hin.setup.intake.finite ReqVal.cost h) rfl buffers links linkBytes
  have globals : ClosureGlobals host m live (capsOf c (c.widening c.ann) π.frame.start) ctx
      ctx.program.exprs.nodes.val c π.frame.start ((c.widening c.ann).places c.ann π.frame.start)
      (queryRate c π.frame.start) 1 (c.prog.unitWork c.ann) bound := b.closure_globals layout sets edges setBytes edgeBytes sites candidates physical
    native terms axes headers coeff size limbs pivots pivotSize V visit hU rows work capacity allEdges
  have env := vEnv_of_rep hin.rep hin.wf hin.representable hin.setup.planned.hshaped
  have units : UnitDiscovery host m live ctx c.prog := candidates.unit_discovery sites physical native terms axes headers coeff size limbs
    pivots pivotSize env hin.representable.2.1 hin.setup.planned.hshaped rows work
  exact closure.query_entry out slots wayBytes entries keys bytes fresh hin memoSize units visit globals
    parts room space active paid

theorem WorldEnded.query_answer {c : Ctx} {es : List Entry} {π : Place}
    (hin : QueryInputs ctx heap c memo es pi π)
    (room : 64 * (heap.cells.val.length + queryCost c π) < 2 ^ Usize.numBits)
    {r : core.result.Result (query.graph.KeyGraph × query.graph.KeyGraph) storage.Stop × eval.heap.Heap × M}
    (done : WorldEnded m live prior id (eval.query ctx heap memo pi) r) :
    ∃ writes, Addressable m.bits writes ∧
      ((live r.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        ∃ keys, r.1 = .Ok keys ∧ QueryGood c π keys) ∨
       (r.1 = .Err .Refused ∧ GrowthStop m (prior ++ writes) .Refused ∧
        ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
          m.grants (prior ++ before) bytes = false)) := by
  obtain ⟨writes,fits,out⟩ := done
  refine ⟨writes,fits,?_⟩
  rcases out with ⟨here,pass,direct⟩ | ⟨reason,err,stop,rfl,denied⟩
  · obtain ⟨keys,same⟩ := queryWork_holds _ _ _ _ _ _ _ hin room _ _ direct
    obtain ⟨result,h,call,good⟩ := queryCorrect_holds _ _ _ _ _ _ _ hin
    rw [direct,same] at call
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .inl ⟨here,pass,keys,same,good⟩
  · exact .inr ⟨err,stop,denied⟩

end Lemma.Ir.Execution
