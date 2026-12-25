module
public import Proofs.Query.RequiredEntryHost
public import Proofs.Query.DependencySpace

@[expose] public section

open Aeneas Aeneas.Std Lemma.Link Lemma.Proofs

namespace Lemma.Ir.Execution

open QueryContract Lemma.Size RoomUnit Lemma.Link.HeapSpec

variable {c : Ctx} {π : Place} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {es : List Entry} {pi : eval.outcome.Place} {bound : Nat}

open Aeneas.Std.WP PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldStorage
open Lemma.Link.Lists TableSpec Meas QueryHnf Hnf QueryWorld QueryGraph

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record slot stride pair way : Usize}
    {setSize edgeSize row dense : Usize}

variable {retained : Nat}
open QueryDepthW QueryDepthW.Rank QueryDepthW.Family WorldEnsure RequiredLoop

set_option maxHeartbeats 1500000 in
/-- The same alternative for mandatory keys, including direct inspection. -/
theorem RequiredHost.required_after_total (b : RequiredHost host m live word entry place flag record row stride bound)
    (runtime : StrictHost host m live) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (fresh : FreshHost eval.outcome.Place host m live place)
    {way : Usize} (slots : SlotsAt query.ways.Way host m live way)
    (wayBytes : way.val < 2 ^ (m.bits - 1))
    (entries : FreshHost outcome.Entry host m live dense)
    {c : Ctx} {es : List Entry} {π : Place} (hin : QueryInputs ctx heap c memo es pi π)
    {slot part link : Usize}
    (buffers : AcceptingStorage host m live c π.frame.start word entry place flag record slot part bound)
    (links : SlotsAt (Option eval.query.ways.Link) host m live link)
    (bytes : bound * link.val < 2 ^ (m.bits - 1))
    (marks : FreshHost Bool host m live flag)
    (headers : FreshHost (alloc.vec.Vec Usize) host m live runtime.header)
    (cells : heap.cells.val.length ≤ totalWork c + retained)
    (room : 64 * (totalWork c + retained + requiredCost c π) < 2 ^ Usize.numBits)
    (budget : requiredSlots c π retained ≤ bound)
    (active : live state prior) (paid : Passed m prior) :
    eval.query.try_required host ctx heap memo pi state ⦃ r =>
      ∃ writes, Addressable m.bits writes ∧
        ((live r.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        ∃ keys, r.1 = .Ok keys ∧ RequiredGood c π r.2.1 keys) ∨
       (r.1 = .Err .Refused ∧ GrowthStop m (prior ++ writes) .Refused ∧
        ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
          m.grants (prior ++ before) bytes = false)) ⦄ := by
  have fit : 64 * (heap.cells.val.length + requiredCost c π) < 2 ^ Usize.numBits := by omega
  obtain ⟨length,space⟩ := requiredSlots_sufficient hin cells budget
  have layout := Conditions.GuardLayout.of_header b runtime headers marks length
  refine spec_mono (b.public_required runtime items fresh slots wayBytes entries hin buffers links bytes
    layout space active paid) ?_
  exact fun _ done => WorldEnded.required_answer hin fit done

end Lemma.Ir.Execution
