module
public import Proofs.Query.WorldPayment
public import Proofs.Query.WorldId

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world WorldStorage

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {W : eval.query.world.World}
    {h : heap.Heap} {ps : List Place} {p : outcome.Place} {π : Place}

/-- Check the table before paying for the parallel vectors. A hit skips
    all four writes and the seven indexes of the previous-round record. -/
theorem RecordHost.checked_id (b : RecordHost host m live word entry place flag record row)
    (here : live state prior) (paid : Passed m prior)
    (inv : WorldCore nodes c w W h ps) (hp : PlaceRep nodes h p π)
    (few : ps.length < bound) (layout : RecordLayout m place flag record row bound) :
    eval.query.world.World.try_id (RecordBuffer.Blanket host) W p state ⦃ r =>
      WorldEnded m live prior id (W.id p) r ⦄ := by
  have hn : WfExprs nodes := by rw [← inv.nodesEq]; exact inv.wfCtx.1.1
  have hw : WfHeap nodes h := by rw [← inv.nodesEq]; exact inv.wfCtx.2.2.1
  obtain ⟨n,len,_⟩ := spec_imp_exists (QueryTable.placeTable_len_spec inv.table)
  obtain ⟨res,check,-⟩ := spec_imp_exists (Lemma.Machine.room_spec n)
  rw [WorldStorage.id_eq]
  unfold eval.query.world.World.try_id
  simp only [len,check,bind_ok]
  cases res
  case Err reason =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WorldId.from_err,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  obtain ⟨xs,space,next,⟨idx,t,add,active,pass,direct⟩ | ⟨reason,discard,add,stop⟩⟩ :=
    b.merge.place_add b.places b.records b.width here paid hn hw inv.table hp few
      layout.room layout.cells layout.start layout.places layout.records
  case inr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,RecordBuffer.Blanket.intern_place,
      add,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped paid space stop rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch,RecordBuffer.Blanket.intern_place,
    add,direct,uncurry,bind_ok,pad,PlaceTable.len]
  split
  case isFalse =>
    rw [spec_ok]
    exact .granted space active pass (by simp [uncurry])
  have small : W.finished.val.length < bound := inv.finishedLen.trans_lt few
  obtain ⟨xs1,fit1,s1,⟨f,c1,p1,a1,h1⟩ | ⟨reason,c1,stop⟩⟩ :=
    SlotsAt.write_bounded b.flags b.width active pass false small layout.room layout.flags
  case inr =>
    simp only [c1,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.prepend (.stopped pass fit1 stop rfl) space paid
  obtain ⟨xs2,fit2,s2,⟨wait,c2,p2,a2,h2⟩ | ⟨reason,c2,stop⟩⟩ :=
    SlotsAt.write_bounded b.flags b.width a1 h1 (v := W.waiting) false
      (inv.waitingLen.trans_lt few) layout.room layout.flags
  case inr =>
    simp only [c1,c2,uncurry,bind_ok,WorldId.from_err,spec_ok]
    refine WorldEnded.prepend ?_ space paid
    exact WorldEnded.prepend (.stopped h1 fit2 stop rfl) fit1 pass
  obtain ⟨xs3,cost,s3,⟨r,c3,a3,h3,ordinary⟩ | ⟨reason,c3,stop⟩⟩ :=
    b.merge.empty_record_run (bound := bound) b.width a2 h2
  case inr =>
    simp only [c1,c2,RecordBuffer.Blanket.blank,c3,uncurry,bind_ok,
      WorldId.from_err,spec_ok]
    refine WorldEnded.prepend ?_ space paid
    refine WorldEnded.prepend ?_ fit1 pass
    exact WorldEnded.prepend (.stopped h2 (cost.layout layout.cells layout.start) stop rfl) fit2 h1
  have fit3 := cost.layout layout.cells layout.start
  have dr : Record.empty = ok r := by
    simp only [Record.empty,ordinary,uncurry,bind_ok,plan.types.copied]
  simp only [c1,c2,RecordBuffer.Blanket.blank,c3,p1,p2,dr,uncurry,bind_ok]
  obtain ⟨xs4,fit4,s4,⟨prev,c4,p4,a4,h4⟩ | ⟨reason,c4,stop⟩⟩ :=
    SlotsAt.write_bounded b.records b.width a3 h3 (v := W.prev) r
      (inv.prevLen.trans_lt few) layout.room layout.records
  case inr =>
    simp only [c4,uncurry,bind_ok,WorldId.from_err,spec_ok]
    refine WorldEnded.prepend ?_ space paid
    refine WorldEnded.prepend ?_ fit1 pass
    refine WorldEnded.prepend ?_ fit2 h1
    exact WorldEnded.prepend (.stopped h3 fit4 stop rfl) fit3 h2
  obtain ⟨xs5,fit5,s5,last⟩ :=
    SlotsAt.write_bounded b.asked b.width a4 h4 (v := W.asked) (alloc.vec.Vec.new outcome.Place)
      (inv.askedLen.trans_lt few) layout.room layout.asked
  rcases last with ⟨asked,c5,p5,a5,h5⟩ | ⟨reason,c5,stop⟩
  · simp only [c4,c5,p4,p5,uncurry,bind_ok,spec_ok]
    refine WorldEnded.prepend ?_ space paid
    refine WorldEnded.prepend ?_ fit1 pass
    refine WorldEnded.prepend ?_ fit2 h1
    refine WorldEnded.prepend ?_ fit3 h2
    exact WorldEnded.prepend (.granted fit5 a5 h5 rfl) fit4 h3
  · simp only [c4,c5,uncurry,bind_ok,WorldId.from_err,spec_ok]
    refine WorldEnded.prepend ?_ space paid
    refine WorldEnded.prepend ?_ fit1 pass
    refine WorldEnded.prepend ?_ fit2 h1
    refine WorldEnded.prepend ?_ fit3 h2
    exact WorldEnded.prepend (.stopped h4 fit5 stop rfl) fit4 h3

theorem RecordHost.checked_rule_id (b : RecordHost host m live word entry place flag record row)
    (here : live state prior) (paid : Passed m prior)
    (inv : WorldCore nodes c w W h ps) (hp : PlaceRep nodes h p π)
    (few : ps.length < bound) (layout : RecordLayout m place flag record row bound) :
    eval.query.world.World.try_rule_id (RecordBuffer.Blanket host) W p state ⦃ r =>
      WorldEnded m live prior Halt.Stop (W.rule_id p) r ⦄ := by
  unfold eval.query.world.World.try_rule_id
  refine spec_bind (b.checked_id here paid inv hp few layout) ?_
  rintro ⟨result,out,next⟩ ⟨xs,space,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,_⟩
  · rw [rule_eq,same,bind_ok]
    cases result <;> simp only [query.astep.lists.allocated,bind_ok,uncurry,spec_ok] <;>
      exact .granted space active pass rfl
  · simp only [query.astep.lists.allocated,bind_ok,uncurry,spec_ok]
    exact .stopped paid space stop rfl

end Lemma.Ir.Execution
