module
public import Proofs.Query.WalkStep
public import Proofs.Query.WalkReadWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry stride : Usize} {bound : Nat}
    {W : eval.query.world.World}

/-- Index exhaustion is checked before reserving a new route. A denial of
    the route itself leaves the previous vector intact. -/
theorem SlotsAt.walk_way (slots : SlotsAt query.ways.Way host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (own before : IdSet) (small : W.ways.ways.val.length < bound)
    (room : bound + 2 ≤ Usize.max) (bytes : bound * stride.val < 2 ^ (m.bits - 1)) :
    W.add_way (plan.typing.Slot.Blanket _ host) own before state ⦃ r =>
      WorldEnded m live prior Halt.Stop (do
        let (decision,t,_) ← W.add_way (Lemma_irPlanTypingSlot _) own before ()
        ok (decision,t)) r ⦄ := by
  obtain ⟨res,check,-⟩ := spec_imp_exists (table_room_spec W.ways.ways.len)
  unfold eval.query.world.World.add_way
  simp only [query.ways.Ways.count,check,bind_ok]
  cases res
  case Err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  obtain ⟨xs,a,next,result⟩ := slots.write_bounded width here paid ⟨own,before⟩ small room bytes
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,query.ways.Ways.try_add]
  rcases result with ⟨v,write,push,active,pass⟩ | ⟨reason,write,stop⟩
  · obtain ⟨v',eq,len⟩ := gv_push_ok W.ways.ways ⟨own,before⟩ (by omega)
    rw [push,ok.injEq] at eq
    cases eq
    obtain ⟨k,sub,-⟩ := usize_sub_ok (x := v.len) (y := 1#usize) (by simp [len])
    simp only [Lemma_irPlanTypingSlot.store,write,push,uncurry,bind_ok,
      sub,query.astep.lists.allocated,spec_ok]
    exact .granted a active pass rfl
  · simp [write,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,query.astep.lists.allocated]
    exact WorldEnded.stopped paid a stop rfl

theorem MergeHost.walk_state (b : MergeHost host m live word entry)
    (slots : SlotsAt query.ways.Way host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (way : Usize) (step : Slice eval.query.world.Reached)
    (seen : ∀ y ∈ step.val, y.reads.items.val.length ≤ bound)
    (small : W.ways.ways.val.length < bound) (room : bound + 2 ≤ Usize.max)
    (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1)) :
    W.state_of (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
      way step state ⦃ r => WorldEnded m live prior Halt.Stop (do
        let (decision,t,_) ← W.state_of directIds (Lemma_irPlanTypingSlot _) way step ()
        ok (decision,t)) r ⦄ := by
  unfold eval.query.world.World.state_of
  rcases h : step.val with _ | ⟨x,rest⟩
  · have empty : core.slice.Slice.is_empty step = ok true := by simp [core.slice.Slice.is_empty,h]
    simp only [empty,bind_ok,↓reduceIte,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have full : core.slice.Slice.is_empty step = ok false := by simp [core.slice.Slice.is_empty,h]
  have first : Slice.index_usize step 0#usize = ok x := by simp [Slice.index_usize,h]
  have len := seen x (by rw [h]; exact List.mem_cons_self)
  simp only [full,Bool.false_eq_true,↓reduceIte,bind_ok]
  have a := (MergeWrites.start (bound := bound) b.wordSize).layout cells start
  obtain ⟨u,⟨empty,new,active,pass,direct⟩ | ⟨reason,new,stop⟩⟩ := b.empty_decision width here paid
  case inr =>
    simp only [new,uncurry,query.astep.lists.allocated,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok]
    exact WorldEnded.stopped paid a stop rfl
  have init := idSet_new_spec
  rw [direct,spec_ok] at init
  obtain ⟨ys,bill,v,⟨flag,dst,insert,active1,pass1,ordinary⟩ | ⟨reason,dst,insert,stop⟩⟩ :=
    b.decision_insert width active pass init (bound := bound) (by simp; omega) (by simp; omega) way
  all_goals have cy := bill.layout cells start
  case inr =>
    simp only [new,insert,uncurry,query.astep.lists.allocated,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok]
    exact WorldEnded.prepend (.stopped pass cy stop rfl) a paid
  obtain ⟨zs,charge,t,⟨own,copy,active2,pass2,dc⟩ | ⟨reason,copy,stop⟩⟩ :=
    b.decision_copy width active1 pass1 x.reads len room
  all_goals have cz := charge.layout cells start
  case inr =>
    simp only [new,insert,first,copy,uncurry,query.astep.lists.allocated,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok]
    exact WorldEnded.prepend (WorldEnded.prepend (.stopped pass1 cz stop rfl) cy pass) a paid
  simp only [new,insert,first,copy,direct_new_ids,direct,direct_insert_id,ordinary,dc,
    uncurry,query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine spec_bind (SlotsAt.walk_way slots width active2 pass2 own dst small room bytes) ?_
  rintro ⟨res,W1,last⟩ ⟨vs,cv,result⟩
  dsimp only at result ⊢
  rcases result with ⟨done,through,same⟩ | ⟨reason,rfl,stop,-⟩
  · obtain ⟨⟨r,w1,⟨⟩⟩,run,endEq⟩ := (bind_eq_ok ..).mp same
    cases ok_injective endEq
    cases res <;> simp only [run,uncurry,bind_ok,from_halt,spec_ok] <;>
      exact WorldEnded.prepend (WorldEnded.prepend (WorldEnded.prepend
        (.granted cv done through rfl) cz pass1) cy pass) a paid
  · simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact WorldEnded.prepend (WorldEnded.prepend (WorldEnded.prepend
      (.stopped pass2 cv stop rfl) cz pass1) cy pass) a paid

end Lemma.Ir.Execution
