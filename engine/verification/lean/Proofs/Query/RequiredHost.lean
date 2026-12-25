module
public import Proofs.Query.RequiredOutcome

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table QueryTable RequiredLoop
open query.machine plan.occurrences.Direct.Insts WorldStorage
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.RequiredRule Lemma.Ir.Possible

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row stride : Usize}
    {bound : Nat} {ms : Requireds} {Z : Option Sizes} {nodes : List ir.program.Node}
    {c : Ctx} {dp : Option Nat} {S : Place → Set Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

/-- The `required` table adds one vector of key sets to the existing world
    layout. Its rows share the index, place and flag allocation history. -/
structure RequiredHost (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (word entry place flag record row stride : Usize) (bound : Nat) where
  records : RecordHost host m live word entry place flag record row
  layout : RecordLayout m place flag record row bound
  keys : SlotsAt KeySet host m live stride
  bytes : bound * stride.val < 2 ^ (m.bits - 1)

/-- On success the direct read and the checked read produce the same state
    and answer. A dependency request is an ordinary answer, even when it
    follows an allocation. A refusal has its own evidence. -/
theorem RequiredHost.read_key (b : RequiredHost host m live word entry place flag record row stride bound)
    (T : St Z nodes c dp S ms W heap ps)
    {p : eval.outcome.Place} {ρ : Place} (hp : PlaceRep nodes heap p ρ)
    (hw : Wait ms ps ρ → AtRow ρ) (places : ps.length ≤ bound)
    (cells : 2 * heap.cells.val.length ≤ bound) (active : live state prior) (pass : Passed m prior) :
    ∃ writes, Addressable m.bits writes ∧ ∃ t next,
      (∃ result, ms.try_get (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
          (plan.typing.Slot.Blanket _ host) W p state = ok (result,t,next) ∧
        ms.try_get QueryTable.directIds (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) W p () =
          ok (result,t,()) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        St Z nodes c dp S t W heap ps ∧ Stp nodes ms W heap ps t W heap ps ∧ match result with
          | .Ok ks => Tracks ms.collect_keys heap ks (S ρ) ∧ Avail t ps ρ
          | .Err (.Need q) => q = p ∧ RequiredLoop.Fresh ms ps ρ
          | .Err (.Stop s) => s = .Index) ∨
      ∃ reason, ms.try_get (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
          (plan.typing.Slot.Blanket _ host) W p state = ok (.Err (.Stop reason),t,next) ∧
        GrowthStop m (prior ++ writes) reason := by
  have room := b.layout.room
  exact WorldEnded.outcome
    (b.records.required_get b.layout b.keys b.bytes T hp hw places (by omega) active pass)
    (try_get_spec T (by omega) hp hw)

end Lemma.Ir.Execution
