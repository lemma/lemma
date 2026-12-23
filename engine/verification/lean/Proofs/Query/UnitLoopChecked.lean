module
public import Proofs.Query.UnitChecked
public import Proofs.Query.WorkCaps
public import Proofs.Query.UnitSizeChecked
public import Proofs.Query.SizeWalk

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
theorem WalkHost.checked_units_loop (b : WalkHost host m live word entry place flag record slot stride pair way)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {state : M} {prior : List Event}
    (layout : WalkLayout m place flag record slot stride pair way bound)
    {width : Usize} (slots : SlotsAt eval.query.world.Walk host m live width)
    (size : width.val ≤ 96) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    {C : Caps} {ctx : eval.context.Ctx}
    (hS : Setup c c.ann) (hrep : c.Fits)
    {fs : Slice (Usize × Usize × Usize)} {us : List (Key × Nat × Nat × Int)}
    (hnl : ∀ f ∈ us, ¬ LeafW (c.widening c.ann) π)
    (hok : ∀ f ∈ us, UnitOk nodes c f) (depth : ∀ f ∈ us, f.1.length ≤ C.path)
    (len : us.length ≤ bound) (hfs : List.Forall₂ (NamedRep heap) fs.val us)
    (A : WorldEnsure.At nodes c (wide c) R E id.val π pi W heap ps)
    (hw : Held C ctx W heap) {k : Usize}
    {dst : IdSet} {xs : List Nat} (rep : IdSetRep dst xs) (few : xs.length ≤ k.val)
    (space : held W heap + (us.length - k.val) * (walkSteps C + 4) ≤ bound)
    (budget : ReadBudget W ps R bound) (here : live state prior) (paid : Passed m prior) :
      eval.query.world.World.try_unit_ways_loop
      (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
      (eval.steps.ApplicationBuffer.Blanket host)
      (eval.cells.FrameBuffer.Blanket host)
      (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
      (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host) (paths.PathBuffer.Blanket host)
      W heap fs state dst k ⦃ z => ReadEnded m live prior
        (eval.query.world.World.try_unit_ways_loop
      Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer
      Lemma_irEvalStepsApplicationBuffer
      Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) Lemma_irEvalPathsPathBuffer
      W heap fs () dst k) z ⦄ := by
  unfold ReadEnded eval.query.world.World.try_unit_ways_loop
  conv in (loop _ (W,heap,(),dst,k)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  conv in (eval.query.world.World.try_unit_ways_loop.body _ _ _ _ _ _ _ _ _ fs W heap () dst k) =>
    unfold eval.query.world.World.try_unit_ways_loop.body
  conv in (eval.query.world.World.try_unit_ways_loop.body _ _ _ _ _ _ _ _ _ fs W heap state dst k) =>
    unfold eval.query.world.World.try_unit_ways_loop.body
  have length := hfs.length_eq
  by_cases stop : k ≥ Slice.len fs
  · simp only [stop,↓reduceIte,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have lt : k.val < fs.val.length := by simpa using lt_of_not_ge stop
  have rest : us.length - k.val = us.length - (k.val + 1) + 1 := by omega
  rw [rest,Nat.succ_mul] at space
  obtain ⟨r,room,-⟩ := spec_imp_exists (world_room_spec A.known.core)
  simp only [stop,↓reduceIte,room,bind_ok]
  cases r
  case Err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,from_halt,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  obtain ⟨⟨p,m0,u⟩,get⟩ : ∃ t, fs.val[k.val]? = some t :=
    ⟨_,List.getElem?_eq_getElem lt⟩
  obtain ⟨f,hf,repunit⟩ := Lemma.Ir.forall₂_getElem? hfs get
  have mem := List.mem_of_getElem? hf
  have dep := depth f mem
  have path : PathIn heap.cells.val C.path p.val := path_in repunit.1 dep
  simp only [core.result.Result.Insts.CoreOpsTry.branch,slice_index_ok get,bind_ok,uncurry]
  simp only [Std.bind_assoc]
  refine spec_bind (b.checked_unit layout slots size cells hS hrep (hnl f mem) (hok f mem)
    A hw (by omega) budget here paid repunit path dep) ?_
  rintro ⟨res,t,g,mid⟩ ⟨as',a,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,halt,-⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact WorldEnded.stopped paid a halt rfl
  change directUnit W heap p m0 u = ok (res,t,g) at same
  have post := unit_reads_of_spec hS hrep A (hnl f mem) (hok f mem) repunit
  rw [same,spec_ok] at post
  have cost := post_iff.mp (Link_WorldStorage_directUnit hw p m0 u path) _ same
  simp only [try_unit_eq,same,uncurry,bind_ok]
  cases res with
  | Err err =>
    simp only [from_halt,uncurry,bind_ok,spec_ok]
    exact .granted a active pass rfl
  | Ok wayId =>
  obtain ⟨qs,n,M1,K1,_⟩ := post
  dsimp only at M1 K1
  refine WorldEnded.after_writes a paid ?_
  have room := layout.arrays.room
  obtain ⟨vs,bill,next,⟨added,more,ins,ready,through,ord⟩ | ⟨reason,more,ins,halt⟩⟩ :=
    b.records.merge.decision_insert b.records.width active pass rep (bound := bound)
      (by omega) (by omega) wayId
  all_goals have paidInsert := bill.layout layout.arrays.cells layout.arrays.start
  case inr =>
    simp only [ins,uncurry,query.astep.lists.allocated,bind_ok,from_halt,spec_ok]
    exact WorldEnded.stopped pass paidInsert halt rfl
  have seen := idSet_insert_spec rep wayId (by omega)
  rw [ord,spec_ok] at seen
  have sized : held t g ≤ held W heap + (walkSteps C + 4) := cost.2.size
  obtain ⟨k1,add,hk1⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; omega)
  have succ : k1.val = k.val + 1 := by simpa using hk1
  simp only [ins,direct_insert_id,ord,uncurry,query.astep.lists.allocated,add,bind_ok]
  refine WorldEnded.after_writes paidInsert pass ?_
  exact b.checked_units_loop layout slots size cells hS hrep hnl hok depth len
    (hfs.imp fun _ _ h => ⟨Lemma.Link.HeapSpec.pathRep_mono M1.step.heap h.1, h.2⟩)
    (A.next M1 K1) cost.2.caps (k := k1) seen.2
    (by split
        · exact by omega
        · simp only [List.length_append,List.length_cons,List.length_nil]; omega)
    (by rw [succ]; omega) (budget.move A.known.core M1) ready through
termination_by us.length - k.val
decreasing_by omega

set_option maxHeartbeats 2400000 in
theorem WalkHost.checked_unit_ways (b : WalkHost host m live word entry place flag record slot stride pair way)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {state : M} {prior : List Event}
    (layout : WalkLayout m place flag record slot stride pair way bound)
    {width : Usize} (slots : SlotsAt eval.query.world.Walk host m live width)
    (size : width.val ≤ 96) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    {C : Caps} {ctx : eval.context.Ctx}
    (hS : Setup c c.ann) (hrep : c.Fits)
    {fs : Slice (Usize × Usize × Usize)} {us : List (Key × Nat × Nat × Int)}
    (hnl : ∀ f ∈ us, ¬ LeafW (c.widening c.ann) π)
    (hok : ∀ f ∈ us, UnitOk nodes c f) (depth : ∀ f ∈ us, f.1.length ≤ C.path)
    (len : us.length ≤ bound) (hfs : List.Forall₂ (NamedRep heap) fs.val us)
    (A : WorldEnsure.At nodes c (wide c) R E id.val π pi W heap ps)
    (hw : Held C ctx W heap)
    (space : held W heap + us.length * (walkSteps C + 4) ≤ bound)
    (budget : ReadBudget W ps R bound) (here : live state prior) (paid : Passed m prior) :
      eval.query.world.World.try_unit_ways
      (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
      (eval.steps.ApplicationBuffer.Blanket host)
      (eval.cells.FrameBuffer.Blanket host)
      (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
      (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host) (paths.PathBuffer.Blanket host)
      W heap fs state ⦃ z => ReadEnded m live prior
        (eval.query.world.World.try_unit_ways
      Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer
      Lemma_irEvalStepsApplicationBuffer
      Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) Lemma_irEvalPathsPathBuffer
      W heap fs ()) z ⦄ := by
  unfold ReadEnded eval.query.world.World.try_unit_ways
  have init := (MergeWrites.start (bound := bound) b.records.merge.wordSize).layout
    layout.arrays.cells layout.arrays.start
  obtain ⟨s,⟨dst,new,ready,pass,direct⟩ | ⟨reason,new,stop⟩⟩ :=
    b.records.merge.empty_decision b.records.width here paid
  case inr =>
    simp only [new,uncurry,query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact WorldEnded.stopped paid init stop rfl
  refine WorldEnded.after_writes init paid ?_
  have empty := idSet_new_spec
  rw [direct,spec_ok] at empty
  simp only [new,direct_new_ids,direct,uncurry,query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  exact b.checked_units_loop layout slots size cells hS hrep hnl hok depth len hfs A hw
    (k := 0#usize) empty (by simp) (by simpa using space) budget ready pass

end Lemma.Ir.Execution
