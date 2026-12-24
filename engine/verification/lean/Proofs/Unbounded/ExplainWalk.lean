module
public import Proofs.Machine.ExplainWalk
public import Proofs.Unbounded.ExplainWalkLoop

/-! The walk of `explain_place` (`Lemma.Machine.trace_spec`), with the stop for the indices said of
what the call holds (`ExplainHeld`) and not of the work of the answer. The work `W` of `WalkFix`
is no premise on the machine: it is a number that holds the cells of the heap and of the entries,
which `Lemma.Unbounded.explainFix` gives for every memo of an answer. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Unbounded

open Lemma.Link Lemma.Link.Lists Lemma.Link.HeapSpec Lemma.Ir Lemma.Machine Lemma.Machine.OrderKeys

variable {S : Type} {ops : eval.stacks.WorkStack S}
    {ix : plan.typing.Slot S Usize}

/-- `explain_place` on the memo of an answer and a place with an entry, on any work stack: it
gives the entries reached from the place, or it stops. A stop is for the indices at a check of
room, and `ExplainHeld` says what the memo and the returned heap hold at that check; or it is a
stop of the work stack (`blocked`), which the stack, the memo of the places seen, a rule and the
two kept vectors report through `start`, `failure`, `position` and `operands`. -/
theorem trace_held (named : NamedModel) {ctx : eval.context.Ctx} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {h0 : eval.heap.Heap} {π : Place} {W : Nat}
    (F : WalkFix named ctx c memo es h0 W) (work : WorkModel ops)
    (blocked : eval.storage.Stop → Prop)
    (start : ∀ {reason}, work.startup es.length reason → blocked reason)
    (failure : ∀ {reason}, work.failed es W reason → blocked reason)
    (position : Keeps work ix es.length blocked)
    (operands : Keeps work ops.plantypingSlotSelfVecPlaceInst es.length blocked)
    (stack : S) (active : work.live stack)
    (empty : eval.stacks.PlaceStack.new = ok (work.view stack)) (root : eval.outcome.Place)
    (hroot : PlaceRep ctx.program.exprs.nodes.val h0 root π) (hπ : HasEntry es π) :
    eval.machine.explain_place ops ix ctx h0 memo root stack
      ⦃ r => HeldOut ctx c es h0 π work blocked r ⦄ := by
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hn : WfExprs ctx.program.exprs.nodes.val := F.env.2.1.1.1
  have hw0 : WfHeap ctx.program.exprs.nodes.val h0 := F.env.2.1.2.2.1
  have hm0 : MemoRep c ctx.program.exprs.nodes.val h0 memo es := F.env.2.2.2.2.2.1
  have hA : IsAnswer c es := F.env.2.2.2.2.2.2.1
  have hvl : memo.entries.val.length = es.length := List.Forall₂.length_eq hm0.1
  have hsmall : 2 * es.length ≤ Usize.max := by
    have h1 : 2 * memo.entries.val.length ≤ memo.slots.val.length := F.env.doubled.1
    have h2 := memo.slots.property
    rw [hvl] at h1
    scalar_tac
  unfold eval.machine.explain_place
  rw [run_room_ok F.env.1 F.env.2.2.1]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with trail_new_spec named F.env.1 (Memo.ofEntries es) true as
    ⟨trail, hkeep, hreads, hkey, hninv, hsz⟩
  have fresh := stack_new
  rw [empty,spec_ok] at fresh
  obtain ⟨hst0,htop0,hitems0⟩ := fresh
  obtain ⟨seen0,create,hs0,hs0x,hs0s⟩ := spec_imp_exists Lemma.Bytes.memo_new_slots_spec
  refine spec_bind (work.beginMemo stack 0#usize es.length seen0 active (by simp) create) ?_
  rintro ⟨opened,st0⟩ ready
  cases opened
  case Err reason =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨HeapSpec.heapExtends_refl _,hw0,Or.inr (start ready)⟩
  dsimp only at ready ⊢
  rename_i opened
  obtain ⟨same,live,aligned⟩ := ready
  subst opened
  simp only [uncurry, bind_ok]
  step with MemoSpec.index_of_spec memo root hm0.2.2 as ⟨o, ho⟩
  cases o with
  | none =>
    exfalso
    obtain ⟨e, he, hep⟩ := hπ
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
    obtain ⟨x, hx, hxe⟩ := Lemma.Link.forall₂_getElem?' hm0.1 hi
    have hpx : PlaceRep ctx.program.exprs.nodes.val h0 x.place π := hep ▸ hxe.1
    exact ho i x hx ((placeRep_eq_iff hw0 hn hpx hroot).mpr rfl)
  | some i0 =>
    dsimp only
    obtain ⟨x, hx, hxr⟩ := ho
    have hat : RustAt memo.entries.val root i0.val := ⟨x, hx, hxr⟩
    obtain ⟨e0, he0, hpe0, -⟩ := walk_entry F (HeapSpec.heapExtends_refl _) hat
    have he0π : e0.place = π := placeFun hpe0 hroot
    have hi0 : i0.val < es.length := by rw [← hvl]; exact (List.getElem?_eq_some_iff.mp hx).1
    rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hx, bind_ok]
    refine spec_bind (publish_held work failure st0 live seen0 x hs0x (fun i y hy => by simp [hs0] at hy)
      (by rw [hs0]; simp; omega) (by rw [hs0]; simp; omega)) ?_
    rintro ⟨saved,recorded,seen1⟩ post
    cases saved
    case Err reason =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨HeapSpec.heapExtends_refl _,hw0,Or.inr post⟩
    dsimp only at post ⊢
    obtain ⟨available,same,hs1,hs1x,hs1s⟩ := post
    simp only [uncurry,bind_ok]
    have hdb0 : Lemma.Bytes.MemoDoubled seen0 := by
      unfold Lemma.Bytes.MemoDoubled
      rw [hs0, hs0s]
      exact Lemma.Bytes.doubled_new
    have hdb1 : Lemma.Bytes.MemoDoubled seen1 :=
      hdb0.push hs0x hs1 hs1s (by rw [hs0]; simp; omega)
    rw [← aligned, ← same] at hst0 htop0 hitems0
    have hok0 : StackOk (work.view recorded) es.length :=
      ⟨by simp [htop0], by simp [hitems0]⟩
    refine spec_bind (work.schedule recorded es.length { place := root, cursor := 0#usize }
      available hok0 (by omega)) ?_
    rintro ⟨queued,st1⟩ post
    cases queued
    case Err reason =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨HeapSpec.heapExtends_refl _,hw0,Or.inr (failure (work.failed_of_stop post))⟩
    dsimp only at post ⊢
    obtain ⟨live1,hok1,htop1,hstk1⟩ := post
    simp only [uncurry,bind_ok]
    refine walk_held F work failure position operands h0 st1 trail seen1
      (alloc.vec.Vec.new Usize) (alloc.vec.Vec.new (alloc.vec.Vec eval.outcome.Place)) live1 ?_
    refine ⟨[], [i0.val], ⟨⟨hs1x, [i0.val], ?_, List.nodup_singleton _, fun j => Iff.rfl⟩, hok1,
      ?_, List.nodup_singleton _, ?_, hdb1⟩, HeapSpec.heapExtends_refl _, hw0,
      F.env.2.2.2.2.2.2.2.1,
      by simp, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new], by simp, ?_, ?_, hkey, hninv⟩
    · rw [hs1, hs0]
      exact List.Forall₂.cons hx List.Forall₂.nil
    · rw [hstk1, hst0]
      exact List.Forall₂.cons hat List.Forall₂.nil
    · intro j hj
      simp only [List.nil_append, List.mem_singleton] at hj
      subst hj
      exact hi0
    · intro k hk e he
      simp only [List.nil_append, List.mem_singleton] at hk
      subst hk
      rw [he0] at he
      cases he
      rw [he0π]
      exact Reached.here
    · exact ⟨i0.val, by simp, e0, he0, he0π⟩

end Lemma.Unbounded
