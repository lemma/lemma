module
public import Proofs.Query.RequiredFoldCalls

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

def lackingLoop (buf : RequiredBuffer M) (ms : Requireds) (W : eval.query.world.World)
    (qs : Slice eval.outcome.Place) (s : M) (out : alloc.vec.Vec eval.outcome.Place) (j : Usize) :=
  Requireds.try_lacking_loop buf ms
    W.ctx.program W.ctx.annotations W.ctx.tables W.ctx.request W.kind W.table W.finished W.waiting
    W.prev W.changed W.later W.made W.asked W.wanted W.runs W.gives W.stack W.paths W.named
    W.met W.ways W.walk_index W.walks W.globals W.global_sets qs s out j

set_option maxHeartbeats 1400000 in
/-- Each missing dependency adds one place to the result. The lookup's
    earlier reservations precede this write, including a refused write. -/
theorem RequiredHost.lacking_loop (b : RequiredHost host m live word entry place flag record row stride bound)
    {qs : Slice eval.outcome.Place} {σs : List Place}
    (hq : List.Forall₂ (PlaceRep nodes heap) qs.val σs)
    (places : ps.length ≤ bound) (cells : 2 * heap.cells.val.length ≤ bound)
    (few : qs.val.length ≤ bound)
    {ms : Requireds} {state : M} {prior : List Event} {out : alloc.vec.Vec eval.outcome.Place}
    (T : St Z nodes c dp S ms W heap ps) (hw : ∀ σ ∈ σs, Wait ms ps σ → AtRow σ)
    (active : live state prior) (pass : Passed m prior) (j : Usize) (size : out.val.length ≤ j.val) :
    lackingLoop (RequiredBuffer.Blanket host) ms W qs state out j ⦃ r =>
      WorldEnded m live prior Halt.Stop (do
        let (res,t,_) ← lackingLoop Lemma_irEvalQueryMachineRequiredBuffer ms W qs () out j
        ok (res,t)) (r.1,r.2.1,r.2.2) ⦄ := by
  unfold lackingLoop Requireds.try_lacking_loop
  conv in (loop _ (ms,(),out,j)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  simp only [Requireds.try_lacking_loop.body.eq_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ qs ms _ out j]
  by_cases lt : j < Slice.len qs
  case neg =>
    simp only [lt,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using active) (by simpa using pass) rfl
  have inside : j.val < qs.val.length := lt
  have hj : j.val < σs.length := by rwa [← hq.length_eq]
  obtain ⟨p,hp,rep⟩ := Lemma.Link.forall₂_getElem?' hq (List.getElem?_eq_getElem hj)
  obtain ⟨k,inc,kv⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
  have succ : k.val = j.val + 1 := by simpa using kv
  obtain ⟨xs,ax,t,next,ans⟩ := b.read_key T rep (hw _ (List.getElem_mem hj)) places cells active pass
  simp only [lt,↓reduceIte,slice_index_ok hp,bind_ok]
  rcases ans with ⟨result,call,direct,here,paid,T1,step,answer⟩ | ⟨reason,call,stop⟩
  case inr =>
    erw [call,bind_ok]
    simp only [uncurry,bind_ok,spec_ok]
    exact .stopped pass ax stop rfl
  erw [call,bind_ok,direct,bind_ok]
  refine WorldEnded.after_writes ax pass ?_
  have hw1 := fun σ mem h => hw σ mem ((step.wait T _).mp h)
  cases result with
  | Ok ks =>
    simp only [uncurry,inc,bind_ok]
    exact b.lacking_loop hq places cells few T1 hw1 here paid k (by omega)
  | Err err =>
    cases err with
    | Stop reason =>
      simp only [uncurry,bind_ok,spec_ok]
      exact .granted (writes := []) (by simp [Addressable]) (by simpa using here) (by simpa using paid) rfl
    | Need q =>
      obtain ⟨ys,ay,last,action⟩ := SlotsAt.write_bounded b.records.places b.records.width here paid
        (v := out) q (by omega) b.layout.room b.layout.places
      simp only [uncurry]
      rcases action with ⟨dst,write,push,lastLive,lastPaid⟩ | ⟨reason,write,stop⟩
      · have len := (Lemma.Size.Aeneas_Std_alloc_vec_Vec_push out q).out push
        have store : Lemma_irPlanTypingSlot.store () out q = ok (.Ok (),(),dst) := by
          simp only [Lemma_irPlanTypingSlot.store,push,bind_ok]
        erw [write,bind_ok,store,bind_ok]
        simp only [uncurry,query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,inc]
        refine WorldEnded.after_writes ay paid ?_
        exact b.lacking_loop hq places cells few T1 hw1 lastLive lastPaid k (by simp [len]; omega)
      · erw [write,bind_ok]
        simp only [uncurry,query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
          WorldEnsure.from_halt,spec_ok]
        exact .stopped paid ay stop rfl
termination_by qs.val.length - j.val
decreasing_by all_goals omega

theorem RequiredHost.lacking (b : RequiredHost host m live word entry place flag record row stride bound)
    {qs : Slice eval.outcome.Place} {σs : List Place}
    (T : St Z nodes c dp S ms W heap ps) (hq : List.Forall₂ (PlaceRep nodes heap) qs.val σs)
    (hw : ∀ σ ∈ σs, Wait ms ps σ → AtRow σ) (places : ps.length ≤ bound)
    (cells : 2 * heap.cells.val.length ≤ bound) (few : qs.val.length ≤ bound)
    (active : live state prior) (pass : Passed m prior) :
    ms.try_lacking (RequiredBuffer.Blanket host) W qs state ⦃ r =>
      WorldEnded m live prior Halt.Stop (directRead (ms.try_lacking Lemma_irEvalQueryMachineRequiredBuffer W qs ()))
        (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ :=
  WorldEnded.return_world
    (b.lacking_loop hq places cells few (out := alloc.vec.Vec.new _) T hw active pass 0#usize (by simp)) W

end Lemma.Ir.Execution
