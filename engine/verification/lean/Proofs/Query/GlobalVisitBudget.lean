module
public import Proofs.Query.GlobalRetryChecked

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

open Lemma.Machine Lists QueryLists RecordJoin

/-- Widening uses a single pass in the same world, including inside the
    global walk. Its outstanding charge therefore suffices for every retry. -/
theorem wide_visits {I N width L K e t : Nat} {link : Usize}
    (hS : Setup c c.ann) (hrep : c.Fits) (hδ : c.δ = δRust)
    (hs : Seen (wide c) (c.widening c.ann) c.ann S)
    (B : Bounds (c.widening c.ann) c.ann S P I N width L K)
    (hC : CapsOf C P I ((c.widening c.ann).forms c.ann S) L ((c.widening c.ann).elems c.ann S))
    (he : NodesWithin nodes c.prog junctionLen e)
    (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t)
    (keys : c.prog.maxKey = C.keys)
    (buffers : RoundStorage host m live (wide c) c S word entry place flag record slot stride P N width L bound)
    (links : SlotsAt (Option eval.query.ways.Link) host m live link)
    (bytes : bound * link.val < 2 ^ (m.bits - 1)) :
    VisitCalls host m live C ctx nodes c S P
      ⟨stepAdds C e c.requestPaths t P N width K,metLen width K,C, e, N⟩ bound := by
  intro W h ps pi π state prior R hp hm space here paid
  refine ensure_with_budget_priced (word := word) (entry := entry) (place := place) (flag := flag)
    (record := record) (slot := slot) (stride := stride) (n := 0) hrep hδ B hC he ht (fun w' _ _ hN _ _ => ?_)
    keys (fun w' _ hN _ => ?_) .perPlace links bytes (stage_wide hS) R wide_calm hp hm ?_ here paid
  · obtain rfl := hN.1 _root_.id
    exact hs
  · obtain rfl := hN.1 _root_.id
    exact buffers
  · have cut : ¬ (wide c).cut := fun h => h.elim
    rw [visitChargePriced,ite_eq_right cut]
    exact space

end Lemma.Ir.Execution
