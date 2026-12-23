module

public import Proofs.Query.SearchGatherWrites
public import Proofs.Query.ViolationWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {h : heap.Heap} {a : ARep} {rs πs : List Place}
    {any : Bool} {v : Slice outcome.Place} {g : Gathered}

/-- A completed read of every body place has the same deduplicated order as the direct
    call. A refusal keeps the writes of the prefix, including any index growth. -/
theorem MergeHost.read_bodies (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hw : WfHeap nodes h)
    (hp : List.Forall₂ (PlaceRep nodes h) v.val πs)
    (hg : GatheredRep nodes h g a rs any)
    (few : rs.length + πs.length ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1)) :
    GatherResult m live prior (lists.try_read_places (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Place host) g v state) (Lemma.Link.QueryLists.directReadPlaces g v) := by
  obtain ⟨xs,ax,t,result⟩ := b.gather_loop (rs := rs) (a := a) (any := any) slots
    width here paid hn hw hp g 0#usize (by simpa [readsAdd] using hg) few room cells start bytes
  refine ⟨xs,ax,t,?_⟩
  rcases result with ⟨dst,call,active,grants,direct⟩ | stop
  · refine .inl ⟨dst,call,active,grants,?_⟩
    simp only [Lemma.Link.QueryLists.directReadPlaces,lists.try_read_places,direct,uncurry,bind_ok,plan.types.copied]
  · exact .inr stop

end Lemma.Ir.Execution
