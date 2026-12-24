module
public import Proofs.Query.ClosureDirect
public import Proofs.Query.SuppliesChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval WorldEnsure PathsSpec

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {bound : Nat} {nodes : List ir.program.Node}
    {c : Ctx} {W W' : eval.query.world.World} {h g h' : heap.Heap} {l path key : Usize} {answer : Bool}

/-- The supply check sees the host state after interning the member path,
    even if the request lookup itself needs no new storage. -/
theorem StrictHost.closure_supply (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (few : h.cells.val.length ≤ bound) (nextFew : g.cells.val.length ≤ bound)
    (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1)) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (env : PathsSpec.PEnv nodes W.ctx g c) {pps : List Usize} (inv : PathsInv W.ctx g c W.paths pps)
    {frame : Usize} {Φ : Frame} (rep : FrameRep nodes g frame.val Φ)
    (push : eval.cells.path_push h path (.Label l) = ok (key,g))
    (ordinary : W.supplies g frame l = ok (answer,W',h')) :
    ∃ writes, Addressable m.bits writes ∧ ∃ mid,
      (steps.ApplicationBuffer.Blanket.extend host state h path (.Label l) = ok (.Ok key,mid,g) ∧
        live mid (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        W.try_supplies (paths.PathBuffer.Blanket host) (steps.ApplicationBuffer.Blanket host)
          g frame l mid ⦃ r => WorldEnded m live (prior ++ writes) id (ok (.Ok answer,W',h'))
            (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄) ∨
      ∃ reason dst, steps.ApplicationBuffer.Blanket.extend host state h path (.Label l) =
        ok (.Err reason,mid,dst) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨xs,bill,t,run⟩ := b.collect.single (length := 0)
    (d := .PathPush path (.Label l)) width here paid trivial (by omega) few push
  refine ⟨xs,bill.layout (by omega) items,t,?_⟩
  rcases run with ⟨write,active,pass⟩ | ⟨reason,write,stop⟩
  · refine .inl ⟨?_,active,pass,b.supplies width active pass nextFew room cells items env inv rep
      (WorldStorage.supply_return ordinary)⟩
    simp only [steps.ApplicationBuffer.Blanket.extend,heap.Heap.try_path_push,write,bind_ok,uncurry]
  · refine .inr ⟨reason,h,?_,stop⟩
    simp only [steps.ApplicationBuffer.Blanket.extend,heap.Heap.try_path_push,write,bind_ok,uncurry]

end Lemma.Ir.Execution
