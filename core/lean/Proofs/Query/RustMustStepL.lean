module
public import Proofs.Query.RustMustChooseL
public import Proofs.Query.RustMustStep
public import Proofs.Query.RustCloseBaseL

/-! The member frame used by `member_place` is held at the finished canonical place.
Hash-consing that frame preserves the heap length and the world ledger. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Link.RoomLedger

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {A : Annotations} {G : List Key → Prop}

/-- **`member_place`** of an instance in the world of the run, in the ledger: a step of the world
which preserves the heap length and returns the place of the member. -/
theorem member_place_mstepL (hwe : WfExprs nodes) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} {wid : Bool}
    (hM : MWorldL nodes Λ ctx w wid G W heap ps T) {u lu ex : Usize} {I : Instance} {l : Nat}
    {e : Expr} (hI : InstanceRep nodes heap u.val I) (hl : NatRep lu l)
    (he : ExprRep nodes ex.val e) (hheld : ∃ i, FrameRep nodes heap i (I.frame l)) :
    eval.cells.member_place heap u lu ex ⦃ r =>
      MustStepL nodes Λ ctx w wid G W heap ps T W r.2 ps T ∧
      PlaceRep nodes r.2 r.1 ⟨I.frame l, e⟩ ∧
      Machine.GlobalBytes.MemberPlaceWrite heap u lu ex r.1 r.2 ⦄ := by
  have hroom := hM.small_le
  obtain ⟨fid, heap1, emk, hst, hfr, hnew⟩ := make_frame_new hwe hM.wf (by omega)
    hI (o := some lu) (ol := some l) hl
  have hlen := QueryClose.newObjs_held_len hnew (fun o ho => ho ▸ hheld)
  have hstep := QueryClose.mstepL_noCells hM hst.1 hst.2.1
    (make_frame_small hwe hM.wf (by omega) hI (o := some lu) (ol := some l) hl emk hM.small) hlen
  unfold eval.cells.member_place
  rw [emk, bind_ok]
  show (ok ({ frame := fid, expr := ex }, heap1) :
    Result (eval.outcome.Place × eval.heap.Heap)) ⦃ _ ⦄
  rw [spec_ok]
  refine ⟨⟨hstep, (PrivateKeep.refl W heap).extend hstep.ext⟩, ⟨hfr, he⟩,rfl,?_⟩
  unfold eval.cells.make_frame at emk
  have shape := Replay.intern_ok_shape emk
  refine ⟨emk,shape,emk,.inl ?_⟩
  rcases shape with hit | ⟨-,len,-⟩
  · exact hit
  omega

end Lemma.Link.QueryMust
