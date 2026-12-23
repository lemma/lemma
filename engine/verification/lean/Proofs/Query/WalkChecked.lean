module
public import Proofs.Query.WalkAscend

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


open Lemma.Link.Lists Lemma.Ir.QuerySimGiven

set_option maxHeartbeats 2400000 in
theorem WalkHost.checked_walk (b : WalkHost host m live word entry place flag record slot stride pair way)
    (layout : WalkLayout m place flag record slot stride pair way bound)
    {width : Usize} (slots : SlotsAt eval.query.world.Walk host m live width)
    (size : width.val ≤ 96) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    {C : Caps} {ctx : eval.context.Ctx}
    (hS : Setup c c.ann) (hrep : c.Fits)
    (hnl : ¬ LeafW (c.widening c.ann) π) {K : Key} (hT : ∀ n, RowsTyped c (K.take n))
    (A : WorldEnsure.At nodes c (wide c) R E id.val π pi W heap ps)
    (hw : Held C ctx W heap)
    (space : held W heap + K.length * (rowChildren C + 10) + 1 < bound)
    (budget : ReadBudget W ps R bound) (here : live state prior) (paid : Passed m prior)
    {path : Usize} (hpath : PathRep heap path.val K) :
      eval.query.world.try_walk
      (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
      (eval.steps.ApplicationBuffer.Blanket host)
      (eval.cells.FrameBuffer.Blanket host)
      (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
      (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host) (paths.PathBuffer.Blanket host)
      W heap path state ⦃ z => ReadEnded m live prior
        (eval.query.world.try_walk
      Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer
      Lemma_irEvalStepsApplicationBuffer
      Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) Lemma_irEvalPathsPathBuffer
      W heap path ()) z ⦄ := by
  have argBytes : 65536 * 16 < 2 ^ (m.bits - 1) := by
    rw [b.records.width]
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits,h]
  have hca := (A.env (stage_wide hS)).agree
  obtain ⟨wps,HW⟩ := A.walks
  obtain ⟨r,check,extent⟩ := spec_imp_exists (world_room_spec (W := W) A.known.core)
  unfold ReadEnded try_walk
  simp only [check,bind_ok]
  cases r
  case Err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have hfit : WorldEnsure.Fit heap 0 := extent.1
  obtain ⟨o,get,ho⟩ := spec_imp_exists (ix_get HW.1 0#usize)
  simp only [core.result.Result.Insts.CoreOpsTry.branch,get,bind_ok]
  cases o with
  | some i =>
    obtain ⟨xs,a,u,⟨k,steps,ascend,direct,checked⟩ | ⟨reason,ascend,stop⟩⟩ :=
      b.ascend layout slots size cells hS hrep hnl hT A (hfit.mono (by omega)) hw
        (by omega) budget here paid hpath (List.mem_of_getElem? ho) HW
    · simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,↓reduceIte,
        ascend,direct,uncurry,bind_ok,query.astep.lists.allocated]
      refine WorldEnded.after_writes a paid ?_
      exact checked
    · simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,↓reduceIte,
        ascend,uncurry,bind_ok,query.astep.lists.allocated,from_halt,spec_ok]
      exact WorldEnded.stopped paid a stop rfl
  | none =>
  simp only [core.option.Option.is_none,Option.isNone_none,↓reduceIte]
  have room := layout.arrays.room
  have small := space
  unfold held at small
  have h0 : PathRep heap (0#usize).val [] := .nil A.known.wf.1
  obtain ⟨root,heap1,hmk,hext,hlen,hwf,hroot,hsm⟩ := Lemma.Machine.make_instance_small
    (Lemma.Machine.gvInternAt_of A.exprs) A.known.wf (by omega)
    A.known.core.small hca.prog.2.2.1 h0
  have hg : Lists.Grew nodes heap heap1 1 := ⟨hext,hwf,hlen,fun _ => hsm⟩
  have HW1 := WorldMono.walksRep_mono hext HW
  have hwl := walks_length HW
  have hl := HW.2.1
  have made := hmk
  unfold eval.cells.make_instance at made
  obtain ⟨xs,bill,u,result⟩ := b.runtime.arguments.complete (bound := bound) (length := 0)
    b.records.width here paid (by omega) (by omega) A.known.wf.inv.few.2.2.2.2.1
    (by simp [deref_val]) (instance_payload _ 0#usize (alloc.vec.Vec.new eval.heap.Arg).deref) made
  have a := bill.layout layout.arrays.cells (by simpa using argBytes)
  rcases result with ⟨call,active,pass⟩ | ⟨reason,call,stop⟩
  case inr =>
    simp only [eval.steps.ApplicationBuffer.Blanket.instance,eval.heap.Heap.try_instance,
      call,uncurry,bind_ok,query.astep.lists.allocated,from_halt,spec_ok]
    exact WorldEnded.stopped paid a stop rfl
  simp only [eval.steps.ApplicationBuffer.Blanket.instance,eval.heap.Heap.try_instance,
    Lemma_irEvalStepsApplicationBuffer.instance,hmk,call,uncurry,bind_ok,query.astep.lists.allocated]
  refine WorldEnded.after_writes a paid ?_
  let first : eval.query.world.Walk := ⟨some (root,0#usize),0#usize⟩
  obtain ⟨⟨added,ix⟩,ins,eq,hix⟩ := spec_imp_exists
    (ix_insert HW.1 0#usize W.walks.len ho (by omega) (by simpa using hl))
  dsimp only at eq hix
  subst added
  obtain ⟨v,push,hv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec W.walks first (by omega))
  obtain ⟨ys,cy,t,⟨reg,z,save,ready,through⟩ | ⟨reason,stop,failure⟩⟩ :=
    b.runtime.register_walk slots size active pass HW.1 hl (by omega) room cells first ins push
  case inr =>
    rcases failure with ⟨other,reg⟩ | ⟨reg,z,other,save⟩
    · simp only [reg,bind_ok,uncurry,from_halt,spec_ok]
      exact WorldEnded.stopped pass cy stop rfl
    · unfold first at save
      simp only [reg,save,bind_ok,uncurry,from_halt,spec_ok]
      exact WorldEnded.stopped pass cy stop rfl
  unfold first at save push
  simp only [reg,save,Lemma_irEvalPathsPathBuffer.register,ins,Lemma_irPlanTypingSlot.store,push,
    bind_ok,uncurry]
  refine WorldEnded.after_writes cy pass ?_
  have extended : WalksRep nodes heap1 ps W.ways (c.widening c.ann) ix v.val
      (wps ++ [0#usize]) := by
    rw [hv]
    have hz := A.known.core.wayZero
    refine walks_push HW1 hix (Lemma.Link.HeapSpec.pathRep_mono hext h0)
      ⟨Or.inr ⟨_, _, [], rfl, .root, hroot, hz.congr (by simp)⟩,
        hz.congr fun σ => ⟨False.elim, Walk.listsOnWay_nil⟩⟩ fun o s hc => ?_
    have h00 : heap1.cells.val[(0#usize).val]? = some .PathEnd := hext.cell A.known.wf.1
    rw [h00] at hc
    cases hc
  obtain ⟨M1,A1⟩ := A.grew hg
  obtain ⟨M2,A2⟩ := A1.with_walks extended
  obtain ⟨zs,cz,u2,⟨k,steps,ascend,direct,checked⟩ | ⟨reason,ascend,stop⟩⟩ :=
    b.ascend layout slots size cells hS hrep hnl hT A2 ((hfit.grew hg).mono (by omega))
      (hw.carry rfl rfl rfl rfl hext.cells) (by simp only [held]; omega)
      (budget.move A.known.core (M1.trans M2)) ready through
      (Lemma.Link.HeapSpec.pathRep_mono hext hpath) (by simp) extended
  · simp only [ascend,direct,uncurry,bind_ok]
    refine WorldEnded.after_writes cz through ?_
    exact checked
  · simp only [ascend,uncurry,bind_ok,from_halt,spec_ok]
    exact WorldEnded.stopped through cz stop rfl

end Lemma.Ir.Execution
