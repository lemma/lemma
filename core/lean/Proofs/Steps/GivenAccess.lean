module
public import Proofs.Steps.GivenOps
public import Proofs.Steps.GivenWalk
public import Proofs.Heap.Mono

/-! Package S2: the accessors of the cells of the heap against the representations. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem gv_frame_instance {nodes : List ir.program.Node} {heap : eval.heap.Heap} {f : Usize}
    {Φ : Frame} (h : FrameRep nodes heap.cells.val f.val Φ) :
    eval.cells.frame_instance heap f ⦃ i => InstanceRep nodes heap.cells.val i.val Φ.instance ⦄ := by
  cases h with
  | mk hc hj hb ho =>
    rw [given_frame_instance heap f _ _ _ hc]
    simpa [spec_ok, Frame.instance] using hj

theorem gv_instance_definition {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Usize}
    {I : Instance} (h : InstanceRep nodes heap.cells.val i.val I) :
    eval.cells.instance_definition heap i ⦃ d => NatRep d I.definition ⦄ := by
  cases h with
  | mk hc hd hp ha =>
    rw [given_instance_definition heap i _ _ _ hc]
    simpa [spec_ok, Instance.definition] using hd

theorem gv_instance_path {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Usize}
    {I : Instance} (h : InstanceRep nodes heap.cells.val i.val I) :
    eval.cells.instance_path heap i ⦃ p => PathRep heap.cells.val p.val I.path ⦄ := by
  cases h with
  | mk hc hd hp ha =>
    rw [given_instance_path heap i _ _ _ hc]
    simpa [spec_ok, Instance.path] using hp

theorem gv_instance_of_value {nodes : List ir.program.Node} {heap : eval.heap.Heap} {v : Usize}
    {I : Instance} (h : ValueRep nodes heap.cells.val v.val (.inst I)) :
    eval.cells.instance_of_value heap v ⦃ r => ∃ j, r = some j ∧ InstanceRep nodes heap.cells.val j.val I ⦄ := by
  cases h with
  | inst hc hj =>
    rw [given_instance_of_value heap v _ hc]
    simp only [spec_ok]
    exact ⟨_, rfl, hj⟩

theorem gv_memoRep_ext {nodes : List ir.program.Node} {cells cells' : List eval.heap.Cell}
    {memo : eval.outcome.Memo} {es : List Entry} (hext : cells <+: cells')
    (h : MemoRep nodes cells memo es) : MemoRep nodes cells' memo es :=
  HeapSpec.memoRep_mono (HeapSpec.NodesMono.of_prefix (List.prefix_refl _))
    (HeapSpec.CellsMono.of_prefix hext) h

theorem gv_valueRep_ext {nodes : List ir.program.Node} {cells cells' : List eval.heap.Cell}
    {i : Nat} {v : Value} (hext : cells <+: cells') (h : ValueRep nodes cells i v) :
    ValueRep nodes cells' i v := Lists.repMono hext h

theorem gv_instanceRep_ext {nodes : List ir.program.Node} {cells cells' : List eval.heap.Cell}
    {i : Nat} {v : Instance} (hext : cells <+: cells') (h : InstanceRep nodes cells i v) :
    InstanceRep nodes cells' i v := Lists.instanceMono hext h

theorem gv_pathRep_ext {cells cells' : List eval.heap.Cell} {i : Nat} {k : Key}
    (hext : cells <+: cells') (h : PathRep cells i k) : PathRep cells' i k := Lists.pathMono hext h

theorem gv_placesRep_ext {nodes : List ir.program.Node} {cells cells' : List eval.heap.Cell}
    {a : List eval.outcome.Place} {b : List Place} (hext : cells <+: cells')
    (h : List.Forall₂ (PlaceRep nodes cells) a b) : List.Forall₂ (PlaceRep nodes cells') a b :=
  h.imp fun _ _ h => HeapSpec.placeRep_mono (HeapSpec.NodesMono.of_prefix (List.prefix_refl _))
    (HeapSpec.CellsMono.of_prefix hext) h

theorem gv_placeRep_ext {nodes : List ir.program.Node} {cells cells' : List eval.heap.Cell}
    {a : eval.outcome.Place} {b : Place} (hext : cells <+: cells')
    (h : PlaceRep nodes cells a b) : PlaceRep nodes cells' a b :=
  HeapSpec.placeRep_mono (HeapSpec.NodesMono.of_prefix (List.prefix_refl _))
    (HeapSpec.CellsMono.of_prefix hext) h

theorem gv_outcomeRep_ext {nodes : List ir.program.Node} {cells cells' : List eval.heap.Cell}
    {o : eval.outcome.Outcome} {p : Outcome} (hext : cells <+: cells')
    (h : OutcomeRep nodes cells o p) : OutcomeRep nodes cells' o p :=
  HeapSpec.outcomeRep_mono (HeapSpec.NodesMono.of_prefix (List.prefix_refl _))
    (HeapSpec.CellsMono.of_prefix hext) h

end Lemma.Link
