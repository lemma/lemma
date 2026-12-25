module
public import Proofs.Query.RequiredState
public import Proofs.Query.RequiredKeyWrites
public import Proofs.Query.WalkRowStep

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table QueryTable RequiredLoop
open query.machine plan.occurrences.Direct.Insts WorldStorage

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row stride : Usize}
    {bound : Nat} {ms : Requireds} {i : Usize}

def directHold (ms : Requireds) (i : Usize) :
    Result (core.result.Result Unit storage.Stop × Requireds) := do
  let (r,t,_) ← ms.try_hold (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) i ()
  ok (r,t)

set_option maxHeartbeats 2400000 in
/-- Padding a `required` table performs five reservations per row. A refusal retains
    the grants for each earlier column and each completed row. -/
theorem RecordHost.required_hold (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (keys : SlotsAt KeySet host m live stride) (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    {state : M} {prior : List Event} {ms : Requireds}
    (finished : ms.finished.val.length = ms.sets.val.length)
    (waiting : ms.waiting.val.length = ms.sets.val.length)
    (possible : ms.possible.val.length = ms.sets.val.length)
    (relied : ms.relied.val.length = ms.sets.val.length)
    (small : i.val < bound) (active : live state prior) (pass : Passed m prior) :
    ms.try_hold (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host) i state ⦃ r =>
      WorldEnded m live prior id (directHold ms i) (r.1,r.2.1,r.2.2) ⦄ := by
  unfold directHold Requireds.try_hold Requireds.try_hold_loop
  conv in (loop _ (ms,())) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  simp only [Requireds.try_hold_loop.body.eq_def _ _ i ms _]
  by_cases grow : alloc.vec.Vec.len ms.sets ≤ i
  case neg =>
    simp only [grow,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using active) (by simpa using pass) rfl
  have few : ms.sets.val.length < bound := Nat.lt_of_le_of_lt grow small
  simp only [grow,↓reduceIte]
  obtain ⟨xs1,ax1,s1,⟨v1,w1,p1,a1,h1⟩ | ⟨reason,w1,stop⟩⟩ :=
    keys.write_bounded b.width active pass (v := ms.sets) KeySet.All few layout.room bytes
  case inr =>
    simp only [w1,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact .stopped pass ax1 stop rfl
  simp only [w1,Lemma_irPlanTypingSlot.store,p1,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  have len1 := (Lemma.Size.Aeneas_Std_alloc_vec_Vec_push ms.sets KeySet.All).out p1
  refine WorldEnded.after_writes ax1 pass ?_
  obtain ⟨xs2,ax2,s2,⟨v2,w2,p2,a2,h2⟩ | ⟨reason,w2,stop⟩⟩ :=
    SlotsAt.write_bounded b.flags b.width a1 h1 (v := ms.finished) false (finished.trans_lt few) layout.room layout.flags
  case inr =>
    simp only [w2,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped h1 ax2 stop rfl
  simp only [w2,p2,uncurry,bind_ok]
  have len2 := (Lemma.Size.Aeneas_Std_alloc_vec_Vec_push ms.finished false).out p2
  refine WorldEnded.after_writes ax2 h1 ?_
  obtain ⟨xs3,ax3,s3,⟨v3,w3,p3,a3,h3⟩ | ⟨reason,w3,stop⟩⟩ :=
    SlotsAt.write_bounded b.flags b.width a2 h2 (v := ms.waiting) false (waiting.trans_lt few) layout.room layout.flags
  case inr =>
    simp only [w3,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped h2 ax3 stop rfl
  simp only [w3,p3,uncurry,bind_ok]
  have len3 := (Lemma.Size.Aeneas_Std_alloc_vec_Vec_push ms.waiting false).out p3
  refine WorldEnded.after_writes ax3 h2 ?_
  obtain ⟨xs4,ax4,s4,⟨v4,w4,p4,a4,h4⟩ | ⟨reason,w4,stop⟩⟩ :=
    SlotsAt.write_bounded b.flags b.width a3 h3 (v := ms.possible) false (possible.trans_lt few) layout.room layout.flags
  case inr =>
    simp only [w4,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped h3 ax4 stop rfl
  simp only [w4,p4,uncurry,bind_ok]
  have len4 := (Lemma.Size.Aeneas_Std_alloc_vec_Vec_push ms.possible false).out p4
  refine WorldEnded.after_writes ax4 h3 ?_
  obtain ⟨xs5,ax5,s5,⟨v5,w5,p5,a5,h5⟩ | ⟨reason,w5,stop⟩⟩ :=
    SlotsAt.write_bounded b.flags b.width a4 h4 (v := ms.relied) false (relied.trans_lt few) layout.room layout.flags
  case inr =>
    simp only [w5,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped h4 ax5 stop rfl
  simp only [w5,p5,uncurry,bind_ok]
  have len5 := (Lemma.Size.Aeneas_Std_alloc_vec_Vec_push ms.relied false).out p5
  refine WorldEnded.after_writes ax5 h4 ?_
  refine b.required_hold layout keys bytes
    (ms := {ms with sets := v1, finished := v2, waiting := v3, possible := v4, relied := v5})
    ?_ ?_ ?_ ?_ small a5 h5
  · simp [len1,len2,finished]
  · simp [len1,len3,waiting]
  · simp [len1,len4,possible]
  · simp [len1,len5,relied]
termination_by i.val + 1 - ms.sets.val.length
decreasing_by
  have : ms.sets.val.length ≤ i.val := grow
  simp [len1]
  omega

end Lemma.Ir.Execution
