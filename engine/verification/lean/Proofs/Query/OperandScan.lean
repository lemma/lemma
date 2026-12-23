module
public import Proofs.Query.OperandWrites
public import Proofs.Query.WorldAStep

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world WorldStorage QueryTable WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {W : eval.query.world.World}
    {h : heap.Heap} {ps : List Place} {p pi : outcome.Place} {π ρ : Place}
    {R E : Place → ARec} {index : Nat}

open QuerySearch eval.query.astep plan.occurrences.Direct.Insts

/-- Only records already finished at the start of the scan are copied.
    A slot inserted by the scan is unfinished until control returns to ensure. -/
def ReadBudget (W : eval.query.world.World) (ps : List Place) (R : Place → ARec)
    (bound : Nat) : Prop :=
  ∀ (i : Nat) (π : Place), ps[i]? = some π → W.finished.val[i]? = some true →
    ∀ src, W.table.records.val[i]? = some src → recSize src (R π) ≤ bound

theorem ReadBudget.move {W' : eval.query.world.World} {ps' : List Place} {id n : Nat} {h' : heap.Heap}
    (budget : ReadBudget W ps R bound) (A : WorldCore nodes c w W h ps)
    (G : Move nodes c w id W h ps W' h' ps' n) : ReadBudget W' ps' R bound := by
  intro i π pos done src saved
  rw [G.finished] at done
  obtain ⟨old,yes⟩ := WorldId.getElem?_rep_false done
  rw [A.finishedLen] at old
  rw [G.records i yes] at saved
  exact budget i π (QueryWays.pre_get_lt G.step.places old pos) yes src saved

/-- Each prefix has paid for exactly the stores and copies it has executed.
    The rest of the operands are distinct from the representatives already given. -/
theorem RecordHost.checked_give_loop {state : M} {prior : List Event} {W : eval.query.world.World} {ps : List Place}
    (b : RecordHost host m live word entry place flag record row)
    {stride : Usize} (slots : SlotsAt Rep host m live stride)
    (here : live state prior) (paid : Passed m prior)
    (A : WorldEnsure.Open nodes c w R E W h ps)
    (layout : RecordLayout m place flag record row bound)
    (budget : ReadBudget W ps R bound)
    {rr : ReadReps} {gs : List Place} (seen : ReadRepsRep nodes h rr gs R)
    {places : Slice outcome.Place} {miss : alloc.vec.Vec outcome.Place}
    {i : Usize} {rest : List Place}
    (hp : List.Forall₂ (PlaceRep nodes h) (places.val.drop i.val) rest)
    (distinct : (gs ++ rest).Nodup)
    (few : ps.length + rest.length ≤ bound) (len : gs.length + rest.length ≤ bound)
    (small : miss.val.length + rest.length ≤ bound)
    (bytes : bound * stride.val < 2 ^ (m.bits - 1)) :
    try_give_reps_loop (ReadBuffer.Blanket host) W places rr state miss i ⦃ r =>
      ReadEnded m live prior
        (try_give_reps_loop Lemma_irEvalQueryWorldReadBuffer W places rr () miss i) r ⦄ := by
  unfold try_give_reps_loop
  conv in (loop _ (W, rr, (), miss, i)) => rw [loop.eq_1]
  rw [loop.eq_1]
  simp only [try_give_reps_loop.body]
  by_cases lt : i < Slice.len places
  case neg =>
    simp only [lt,↓reduceIte,bind_ok,spec_ok]
    unfold ReadEnded
    refine .granted (writes := []) (by simp [Addressable]) (by simpa using here) (by simpa using paid) ?_
    simp only [bind_ok,uncurry]
  have hi : i.val < places.val.length := by simpa using lt
  have idx : Slice.index_usize places i = ok places.val[i.val] := by
    unfold Slice.index_usize
    have get : places[i]? = some places.val[i.val] := by simp [hi]
    simp [get]
  rw [List.drop_eq_getElem_cons hi] at hp
  cases hp with
  | cons hp tail =>
  rename_i ρ rest
  have fresh : ρ ∉ gs := by
    intro mem
    exact (List.nodup_append.mp distinct).2.2 _ mem _ List.mem_cons_self rfl
  simp only [List.length_cons] at few len small
  simp only [lt,↓reduceIte,idx,bind_ok,Std.bind_assoc]
  refine spec_bind (b.checked_give slots here paid A hp (by omega) layout
    (fun j => budget j ρ) seen fresh (by omega) bytes) ?_
  rintro ⟨result,out,reps,next⟩ ⟨xs,space,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,_⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact WorldEnded.stopped paid space stop rfl
  obtain ⟨⟨answer,t,rs,⟨⟩⟩,call,ps1,n,⟨one,-⟩,G,O,hr⟩ := spec_imp_exists
    (give_rep_spec A 0 hp seen fresh (by have := layout.room; omega))
  simp only [call,bind_ok,uncurry,ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl,rfl⟩ := same
  dsimp only at hr
  simp only [call,bind_ok,uncurry]
  have bound' : ps1.length + rest.length ≤ bound := by rw [G.1.step.len]; omega
  have keep := budget.move A.core G.1
  obtain ⟨j,inc,step⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize)
    (by have := places.property; simp; omega))
  have step : j.val = i.val + 1 := by simpa using step
  rw [← step] at tail
  cases answer with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact WorldEnded.granted space active pass (by simp only [bind_ok,uncurry])
  | Ok present =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    cases present with
    | true =>
      simp only [↓reduceIte,inc,bind_ok]
      have nd : (gs ++ [ρ] ++ rest).Nodup := by simpa using distinct
      exact spec_mono (b.checked_give_loop slots active pass O layout keep hr.1 tail nd
        bound' (by simp; omega) (by omega) bytes) fun r later =>
          WorldEnded.prepend later space paid
    | false =>
      obtain ⟨eq,-⟩ := hr
      subst rs
      obtain ⟨ys,room,last,res⟩ := SlotsAt.write_bounded b.places b.width active pass
        (v := miss) places.val[i.val] (by omega) layout.room layout.places
      simp only [Bool.false_eq_true,↓reduceIte,ReadBuffer.Blanket,Lemma_irEvalQueryWorldReadBuffer,
        Lemma_irPlanTypingSlot,Lemma_irPlanTypingSlot.store,plan.typing.Slot.Blanket]
      rcases res with ⟨dst,write,push,done,through⟩ | ⟨reason,write,stop⟩
      · simp only [write,push,bind_ok,uncurry,lists.allocated,
          inc]
        have nd : (gs ++ rest).Nodup := distinct.sublist
          ((List.sublist_cons_self ρ rest).append_left gs)
        obtain ⟨dst',push',values⟩ := Lemma.Link.gv_push_ok miss places.val[i.val]
          (by have := layout.room; omega)
        rw [push,ok.injEq] at push'
        cases push'
        exact spec_mono (b.checked_give_loop slots done through O layout keep seen tail nd
          bound' (by omega) (miss := dst) (by rw [values]; simp; omega) bytes) fun r later =>
            WorldEnded.prepend (WorldEnded.prepend later room pass) space paid
      · simp only [write,bind_ok,uncurry,lists.allocated,
          from_halt,spec_ok]
        exact WorldEnded.prepend (WorldEnded.stopped pass room stop rfl) space paid
termination_by places.val.length - i.val
decreasing_by all_goals omega

end Lemma.Ir.Execution
