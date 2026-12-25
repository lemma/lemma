module
public import Proofs.Query.RequiredRulesChecked
public import Proofs.Query.WorldSlots

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table QueryTable RequiredLoop
open query.machine plan.occurrences.Direct.Insts WorldStorage
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.RequiredRule Lemma.Ir.Possible

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row stride : Usize}
    {bound : Nat} {ms : Requireds} {Z : Option Sizes} {nodes : List ir.program.Node}
    {c : Ctx} {dp : Option Nat} {S : Place → Set Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

open Lemma.Ir.QueryDepthW.Family Lemma.Link.Lists WorldEnsure


variable {q : eval.outcome.Place} {more : Slice eval.outcome.Place} {σ : Place} {σs : List Place}
    {stack : alloc.vec.Vec Usize} {w : Late.World}

set_option maxHeartbeats 1500000 in
theorem RecordHost.required_push_loop (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (hq : PlaceRep nodes heap q σ) (hm : List.Forall₂ (PlaceRep nodes heap) more.val σs)
    {state : M} {prior : List Event} {W : eval.query.world.World} {ps : List Place}
    {stack : alloc.vec.Vec Usize}
    (hW : WorldCore nodes c w W heap ps) (k : Usize) (hk : k.val ≤ σs.length)
    (places : ps.length + k.val < bound) (space : stack.val.length + k.val < bound)
    (active : live state prior) (pass : Passed m prior) :
    try_push_needs_loop (RequiredBuffer.Blanket host) W q more stack state k ⦃ r =>
      WorldEnded m live prior id
        (do let (a,t,v,_) ← try_push_needs_loop Lemma_irEvalQueryMachineRequiredBuffer W q more stack () k
            ok (a,t,v)) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  unfold try_push_needs_loop
  conv in (loop _ (W,stack,(),k)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  simp only [try_push_needs_loop.body]
  have bytes := Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_succ bound)
    (b.merge.wordSize.trans (by decide : 8 ≤ 96))) layout.cells
  by_cases positive : k > 0#usize
  · have hk0 : 0 < k.val := by scalar_tac
    obtain ⟨k1,hk1,hk1v⟩ := spec_imp_exists (Usize.sub_spec (x := k) (y := 1#usize) (by scalar_tac))
    have less : k1.val + 1 = k.val := by
      have : k1.val = k.val - 1 := by simpa using hk1v.1
      omega
    have hj : k1.val < σs.length := by omega
    obtain ⟨p,hp,hpr⟩ := Lemma.Link.forall₂_getElem?' hm (List.getElem?_eq_getElem hj)
    simp only [positive,↓reduceIte,hk1,slice_index_ok hp,bind_ok,Std.bind_assoc]
    refine spec_bind (b.checked_id active pass hW hpr (by omega) layout) ?_
    rintro ⟨r,t,s⟩ ⟨xs,ax,ans⟩
    dsimp only at ans ⊢
    rcases ans with ⟨here,paid,same⟩ | ⟨reason,rfl,stop,-⟩
    case inr =>
      simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
      exact .stopped pass ax stop rfl
    simp only [try_id_eq,same,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    refine WorldEnded.after_writes ax pass ?_
    cases r
    case Err h =>
      simp only [WorldId.from_err,bind_ok,spec_ok]
      exact .granted (writes := []) (by simp [Addressable]) (by simpa using here) (by simpa using paid) rfl
    case Ok i =>
    obtain ⟨ps1,n,⟨le,-⟩,-,size,rep,-⟩ := (post_spec (WorldId.world_id_growth hW hpr)).out same
    obtain ⟨ys,ay,next,ans1⟩ := SlotsAt.write_bounded b.merge.ids b.width here paid
      (v := stack) i (by omega) layout.room bytes
    rcases ans1 with ⟨dst,write,push,here1,paid1⟩ | ⟨reason,write,stop⟩
    · simp only [write,Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok]
      refine WorldEnded.after_writes ay paid ?_
      have eq := (Lemma.Size.Aeneas_Std_alloc_vec_Vec_push stack _).out push
      exact b.required_push_loop layout hq hm rep k1 hj.le (by omega) (by simp [eq]; omega) here1 paid1
    · simp only [write,uncurry,bind_ok,WorldId.from_err,spec_ok]
      exact .stopped paid ay stop rfl
  · simp only [positive,↓reduceIte,Std.bind_assoc]
    refine spec_bind (b.checked_id active pass hW hq (by omega) layout) ?_
    rintro ⟨r,t,s⟩ ⟨xs,ax,ans⟩
    dsimp only at ans ⊢
    rcases ans with ⟨here,paid,same⟩ | ⟨reason,rfl,stop,-⟩
    case inr =>
      simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
      exact .stopped pass ax stop rfl
    simp only [try_id_eq,same,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    refine WorldEnded.after_writes ax pass ?_
    cases r
    case Err h =>
      simp only [WorldId.from_err,bind_ok,spec_ok]
      exact .granted (writes := []) (by simp [Addressable]) (by simpa using here) (by simpa using paid) rfl
    case Ok i =>
    obtain ⟨ys,ay,next,ans1⟩ := SlotsAt.write_bounded b.merge.ids b.width here paid
      (v := stack) i (by omega) layout.room bytes
    rcases ans1 with ⟨dst,write,push,here1,paid1⟩ | ⟨reason,write,stop⟩
    · simp only [write,Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok,spec_ok]
      exact .granted ay here1 paid1 rfl
    · simp only [write,uncurry,bind_ok,WorldId.from_err,spec_ok]
      exact .stopped paid ay stop rfl
termination_by k.val

theorem RecordHost.push_needs (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (hq : PlaceRep nodes heap q σ) (hm : List.Forall₂ (PlaceRep nodes heap) more.val σs)
    (hW : WorldCore nodes c w W heap ps)
    (places : ps.length + more.val.length < bound) (space : stack.val.length + more.val.length < bound)
    (active : live state prior) (pass : Passed m prior) :
    try_push_needs (RequiredBuffer.Blanket host) W q more stack state ⦃ r =>
      WorldEnded m live prior id
        (do let (a,t,v,_) ← try_push_needs Lemma_irEvalQueryMachineRequiredBuffer W q more stack ()
            ok (a,t,v)) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ :=
  b.required_push_loop layout hq hm hW (Slice.len more) (by simpa using hm.length_eq.le) places space active pass

end Lemma.Ir.Execution
