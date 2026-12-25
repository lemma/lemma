module
public import Proofs.Machine.TotalResponse
public import Proofs.Query.PublicQueryHost
public import Proofs.Query.AcceptingEntry
public import Proofs.Query.InspectionChecked
public import Proofs.Query.WorldStart

@[expose] public section

open Aeneas Aeneas.Std Lemma.Link Lemma.Proofs

namespace Lemma.Ir.Execution

open QueryContract Lemma.Size RoomUnit Lemma.Link.HeapSpec

variable {c : Ctx} {π : Place} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {es : List Entry} {pi : eval.outcome.Place} {bound : Nat}

/-- The memo has a single entry per place. Its order can differ from the
total chosen to price the request, without affecting the mark count. -/
theorem total_marks (total : TotalLaw c es) : es.length ≤ totalWork c := by
  have existsTotal : ∃ E, TotalLaw c E := ⟨es,total⟩
  rw [totalWork, dite_eq_left existsTotal]
  have chosen := existsTotal.choose_spec
  have perm : es.Perm existsTotal.choose := (List.perm_ext_iff_of_nodup
    (List.Nodup.of_map _ total.1.1) (List.Nodup.of_map _ chosen.1.1)).mpr
      (TotalLaw.unique total chosen)
  rw [perm.length_eq]
  unfold Lemma.Machine.answerWork
  omega

/-- Slot counts for a query immediately following total evaluation.
The two adjacency directions are built separately and reuse the bound. -/
noncomputable def querySlots (c : Ctx) (π : Place) (retained : Nat := 0) : Nat :=
  let C := capsOf c (c.widening c.ann) π.frame.start
  let walk := walkAdds C (c.prog.unitWork c.ann)
  max (max c.prog.rowCount (2 + 2 * c.prog.mostParts))
    (max (max (C.walk + walk) (C.walk * walk))
      (18 * (totalWork c + retained + queryCost c π + queryReserve c π + 1) + 1))

noncomputable def requiredSlots (c : Ctx) (π : Place) (retained : Nat := 0) : Nat :=
  18 * (totalWork c + retained + requiredCost c π + 1) + 1

variable {retained : Nat}

theorem querySlots_sufficient (hin : QueryInputs ctx heap c memo es pi π)
    (cells : heap.cells.val.length ≤ totalWork c + retained) (budget : querySlots c π retained ≤ bound) :
    let C := capsOf c (c.widening c.ann) π.frame.start
    defRowsFrom ctx.program.definitions.val 0 ≤ bound ∧
    C.walk + walkAdds C (c.prog.unitWork c.ann) ≤ bound ∧
    C.walk * walkAdds C (c.prog.unitWork c.ann) ≤ bound ∧
    2 + 2 * c.prog.mostParts ≤ bound ∧
    18 * (heap.cells.val.length + queryCost c π + queryReserve c π + 1) + 1 ≤ bound := by
  have rows : defRowsFrom ctx.program.definitions.val 0 = c.prog.rowCount := by
    unfold defRowsFrom
    rw [List.drop_zero]
    exact (Encode.defsPairs_length _).symm.trans (Encode.defsPairs_count hin.rep.1)
  simp only [querySlots,max_le_iff] at budget
  rw [rows]
  exact ⟨budget.1.1,budget.2.1.1,budget.2.1.2,budget.1.2,by omega⟩

theorem requiredSlots_sufficient (hin : QueryInputs ctx heap c memo es pi π)
    (cells : heap.cells.val.length ≤ totalWork c + retained) (budget : requiredSlots c π retained ≤ bound) :
    es.length ≤ bound ∧ 18 * (heap.cells.val.length + requiredCost c π + 1) + 1 ≤ bound := by
  have := total_marks hin.total
  unfold requiredSlots at budget
  omega

open Aeneas.Std.WP PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldStorage
open Lemma.Link.Lists TableSpec Meas QueryHnf Hnf QueryWorld QueryGraph

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record slot stride pair way : Usize}
    {setSize edgeSize row dense : Usize}

/-- Starting from an evaluated response charges only the cells already
retained in excess of the initial request allowance. The continuation
is the actual host returned by the traversal that produced this memo. -/
theorem checked_dependencies {start : eval.heap.Heap}
    (result : Lemma.Machine.TotalResult ctx heap c memo start)
    (continuation : Lemma.Machine.TotalContinuation host m live state prior ctx start memo heap) :
    ∃ next history, eval.total_with_host host ctx start state = .ok (.Ok (memo,next),heap) ∧
      prior <+: history ∧ live next history ∧ Passed m history ∧
      heap.cells.val.length ≤ totalWork c +
        (start.cells.val.length - (c.requestCost + c.requestPaths)) ∧
      ∃ entries, TotalLaw c entries ∧ ∀ place target,
        PlaceRep ctx.program.exprs.nodes.val heap place target → HasEntry entries target →
          QueryInputs ctx heap c memo entries place target := by
  obtain ⟨next,history,call,pre,active,paid⟩ := continuation
  obtain ⟨entries,env,law⟩ := result.result
  refine ⟨next,history,call,pre,active,paid,?_,entries,law,?_⟩
  · have existsTotal : ∃ E, TotalLaw c E := ⟨entries,law⟩
    rw [totalWork,dite_eq_left existsTotal]
    exact result.cells _ existsTotal.choose_spec
  · obtain ⟨rep,wf,fits,precision,setup,table,_,small,_⟩ := env
    exact fun _ _ loc entry => ⟨rep,wf,small,fits,precision,setup,table,law,loc,entry⟩


open QueryDepthW QueryDepthW.Rank QueryDepthW.Family WorldEnsure RequiredLoop

noncomputable def wideningStorageOfBytes {part : Usize}
    (hin : QueryInputs ctx heap c memo es pi π)
    (buf : RoundBuffers host m live (wide c) c word entry place flag record slot part
      ((c.widening c.ann).places c.ann π.frame.start)
      ((c.widening c.ann).width c.ann π.frame.start) bound)
    (room : buf.Fits π.frame.start ((c.widening c.ann).runs c.ann π.frame.start)
      ((c.widening c.ann).listLen c.ann π.frame.start)) :
    WideningStorage host m live c π.frame.start word entry place flag record slot part bound :=
  buf.withSpace (seen_wide wide_table) (bounds (countable_wide hin.setup π.frame)) room

noncomputable def acceptingStorageOfBytes {part : Usize}
    (hin : QueryInputs ctx heap c memo es pi π)
    (buf : ∀ a, Stage (bare c) a → Seen a (c.possible c.ann) c.ann π.frame.start →
      RoundBuffers host m live a (bare c) word entry place flag record slot part
        ((c.possible c.ann).places c.ann π.frame.start)
        ((c.possible c.ann).width c.ann π.frame.start) bound)
    (room : ∀ a stage seen, (buf a stage seen).Fits π.frame.start
      ((c.possible c.ann).runs c.ann π.frame.start)
      ((c.possible c.ann).listLen c.ann π.frame.start)) :
    AcceptingStorage host m live c π.frame.start word entry place flag record slot part bound := by
  intro a stage seen
  refine (buf a stage seen).withSpace seen (bounds (countable_possible hin.setup (Φ₀ := π.frame) ?_)) (room a stage seen)
  obtain ⟨e,mem,pos⟩ := hin.entry
  rw [← pos]
  exact Works.entries_hold hin.setup hin.total e mem

set_option maxHeartbeats 1500000 in
/-- The checked call after total evaluation spells the two specified
graphs or identifies the request denied by the host. -/
theorem ClosureHost.query_after_total {header edge Ustride integer pivot : Usize} {abi : InferenceLayout}
    {part link keySize dense runStride : Usize}
    (closure : ClosureHost host m live word entry place flag record slot runStride bound)
    (out : OutputStorage host m live bound)
    (slots : SlotsAt eval.query.ways.Way host m live way)
    (wayBytes : way.val < 2 ^ (m.bits - 1)) (entries : FreshHost outcome.Entry host m live dense)
    (keys : SlotsAt query.machine.KeySet host m live keySize)
    (bytes : bound * keySize.val < 2 ^ (m.bits - 1))
    (fresh : FreshHost eval.outcome.Place host m live place)
    {es : List Entry} {memo : outcome.Memo}
    (hin : QueryInputs ctx heap c memo es pi π)
    (buffers : WideningStorage host m live c π.frame.start word entry place flag record slot part bound)
    (links : SlotsAt (Option eval.query.ways.Link) host m live link)
    (linkBytes : bound * link.val < 2 ^ (m.bits - 1))
    (b : WalkHost host m live word entry place flag record slot stride pair way)
    (layout : WalkLayout m place flag record slot stride pair way bound)
    (sets : SlotsAt IdSet host m live setSize) (edges : SlotsAt Globals.StepE host m live edgeSize)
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

    (cells : heap.cells.val.length ≤ totalWork c + retained)
    (room : 64 * (totalWork c + retained + queryCost c π) < 2 ^ Usize.numBits)
    (budget : querySlots c π retained ≤ bound)
    (active : live state prior) (paid : Passed m prior) :
    eval.query.try_query host ctx heap memo pi state ⦃ r =>
      ∃ writes, Addressable m.bits writes ∧
        ((live r.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        ∃ keys, r.1 = .Ok keys ∧ QueryGood c π keys) ∨
       (r.1 = .Err .Refused ∧ GrowthStop m (prior ++ writes) .Refused ∧
        ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
          m.grants (prior ++ before) bytes = false)) ⦄ := by
  have fit : 64 * (heap.cells.val.length + queryCost c π) < 2 ^ Usize.numBits := by omega
  obtain ⟨rows,capacity,edgesFit,parts,space⟩ := querySlots_sufficient hin cells budget
  have memoSize : es.length ≤ bound := by
    have := total_marks hin.total
    simp only [querySlots,max_le_iff] at budget
    omega
  refine spec_mono (closure.public_query out slots wayBytes entries keys bytes fresh hin memoSize buffers
    links linkBytes b layout sets edges setBytes edgeBytes sites candidates physical native terms
    axes headers coeff size limbs pivots pivotSize rows capacity edgesFit parts fit space active paid) ?_
  exact fun _ done => WorldEnded.query_answer hin fit done

end Lemma.Ir.Execution
