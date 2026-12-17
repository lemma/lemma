module
public import Proofs.ExecutionSupply
public import Proofs.Machine.Roots

/-! The runtime reserves the root instance and one frame per member before it
starts the machine. The storage contract concerns the heap cell vector only. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Machine

namespace Lemma.Ir.Execution
open Lemma.eval Lemma.eval.storage

theorem reserve_roots_spec {M : Type} (host : Storage M) (state : M)
    {ctx : context.Ctx} {heap : heap.Heap} {c : Ctx}
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap) (small : CellsSmall heap)
    (root : c.prog.root < c.prog.definitions.length)
    (room : ∀ D, c.prog.definitions[c.prog.root]? = some D →
      heap.cells.val.length + D.members.length + 2 < Usize.max)
    {rd : ir.program.Definition} (found : ctx.program.definitions.val[ctx.program.root.val]? = some rd)
    (buffer : Buffer) {m : Machine} {prior : List Event}
    (passed : Passed m prior) (width : m.bits = Usize.numBits) :
    ∃ index, (alloc.vec.Vec.len heap.cells).checked_add (alloc.vec.Vec.len rd.members) = some index ∧
      index.val = heap.cells.val.length + rd.members.val.length ∧
      (buffer.At host state heap.cells index m (prior ++ [.index index.val]) →
        let history := (prior ++ [.index index.val]) ++ buffer.events index
        reserve_index host state heap.cells index ⦃ r =>
          r.2.2 = heap.cells ∧ match r.1 with
          | .Err reason => ∀ rest, ResourceFailureAt m (history ++ rest)
              (stopAt (index.val+1) buffer.stride reason)
          | .Ok _ => Passed m history ∧ Backed host state r.2.1 heap.cells (index.val+1) buffer.capacity ∧
              ctx.root_places heap ⦃ out => out.2.cells.val.length ≤ index.val + 1 ∧
                out.1.val.length = rd.members.val.length ∧
                ∃ ps, List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val out.2) out.1.val ps ∧
                  ∀ π, c.RootPlace π ↔ π ∈ ps ⦄ ⦄) := by
  have hd := List.getElem?_eq_getElem root
  obtain ⟨rd',hrd,decl⟩ := forall₂_get? rep.1.1 c.prog.root _ hd
  rw [rep.1.2.2.1.1,hrd] at found
  cases found
  have len := decl.1.length_eq
  have size := room _ hd
  have check := passed.checked_add width (alloc.vec.Vec.len heap.cells) (alloc.vec.Vec.len rd.members)
  cases eq : (alloc.vec.Vec.len heap.cells).checked_add (alloc.vec.Vec.len rd.members) with
  | none =>
    have overflow := Usize.checked_add_bv_spec (alloc.vec.Vec.len heap.cells) (alloc.vec.Vec.len rd.members)
    rw [eq] at overflow
    change Usize.max < heap.cells.val.length + rd.members.val.length at overflow
    omega
  | some index =>
    rw [eq] at check
    obtain ⟨hi,pass⟩ := check
    change index.val = heap.cells.val.length + rd.members.val.length at hi
    change Passed m (prior ++ [.index (heap.cells.val.length + rd.members.val.length)]) at pass
    rw [← hi] at pass
    refine ⟨index,rfl,hi,?_⟩
    intro atRoot
    refine spec_mono (reserve_index_spec host state heap.cells index buffer.capacity buffer.stride
      pass width atRoot.layout atRoot.grant) ?_
    rintro ⟨out,next,cells⟩ ⟨same,result⟩
    refine ⟨same,?_⟩
    cases out with
    | Err => exact result
    | Ok =>
      refine ⟨result.2.1,result.2.2,?_⟩
      refine spec_mono (root_places_spec rep wf small root room) ?_
      rintro ⟨places,h⟩ ⟨_,_,_,⟨D,hD,limit,count⟩,roots⟩
      rw [hd] at hD
      cases hD
      exact ⟨by omega,count.trans len.symm,roots⟩

end Lemma.Ir.Execution
