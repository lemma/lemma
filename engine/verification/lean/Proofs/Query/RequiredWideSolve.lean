module
public import Proofs.Query.PendingResult
public import Proofs.Query.RequiredWideRound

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


variable {wanted : alloc.vec.Vec eval.outcome.Place}


open Classical
variable {z : Sizes}

variable {origin : SolveStart} {collect : Bool} {S0 : Place → Set Key}


variable {π₀ : Place} {stack : alloc.vec.Vec Usize}

open Lemma.Size

variable {P fee k : Nat} {rt : Rate}
set_option maxHeartbeats 2300000 in
theorem RequiredHost.wide_solve (b : RequiredHost host m live word entry place flag record row stride bound)
    (runtime : StrictHost host m live) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (fresh : FreshHost eval.outcome.Place host m live place)
    (V : WideEnv z.C z.ctx nodes c z.S P rt fee) (world : z.w₀ = c.widening c.ann)
    (E : CutEnv nodes c none z P k)
    (visit : VisitCalls host m live z.C z.ctx nodes c z.S P rt bound)
    (parts : NodesWithin nodes c.prog needLen bound)
    (made : ∀ σ, z.G σ → Late.MadeP (wide c) c.ann z.S σ) (hm : z.G π₀) :
    PendingSolver host m live z.C z.ctx nodes c z.S P rt fee bound π₀ := by
  intro state prior W heap ps p R _ _ hp room active pass
  have one : 1 ≤ P := V.places (gs := [π₀]) (by simp) (by simpa using made _ hm)
  have few : ps.length < bound := by
    have := held_le_owed (c := c) (S := z.S) (P := P) (rt := rt) (b := fee) W heap ps
    unfold held at this
    have length := R.rep.table.1.length_eq
    omega
  unfold SolverRun try_solve
  simp only [Bool.false_eq_true,↓reduceIte,bind_ok]
  refine spec_bind (b.records.checked_id active pass R.rep.toWorldCore hp few b.layout) ?_
  rintro ⟨r,W1,state1⟩ ⟨xs1,ax1,a1⟩
  dsimp only at a1 ⊢
  rcases a1 with ⟨here1,paid1,call1⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact .stopped pass ax1 stop rfl
  simp only [try_id_eq,call1,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases r
  case Err err =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact .granted ax1 here1 paid1 rfl
  case Ok id =>
  refine WorldEnded.after_writes ax1 pass ?_
  obtain ⟨ps1,g,hr⟩ := ((id_goes (gl := 0) (P := P) (rt := rt) (b := fee) R hp).out call1).2 id rfl
  dsimp only at g
  have hZ : SzEnv (some z) nodes c none := fun _ h => by cases h; exact ⟨P,k,E⟩
  have hInG : InG (some z) π₀ := fun _ h => by cases h; exact hm
  have hg := (made _ hm).1
  have hs := CleanEntry.sortedP _root_.id (Late.goodP_whole.mp hg)
  have hW1 : WState (some z) nodes c none W1 heap ps1 := by
    refine ⟨⟨wide c,stage_wide V.setup,⟨fun h => h.elim,fun h => by cases h⟩,
      g.rest.rep,wide_calm,?_⟩,g.rest.wf⟩
    intro z' eq
    cases eq
    rw [world]
    exact ⟨g.rest,made⟩
  simp only [bind_ok, eval.query.machine.Requireds.new]
  have noFlags : ∀ v : alloc.vec.Vec Bool, v.val = [] → ∀ σ, ¬ Flag v ps1 σ := fun v hv σ ⟨i, _, h⟩ => by
    simp [hv] at h
  have I : Rnd ⟨W,heap,ps⟩ false (some z) nodes c none (fun _ => Set.univ) (fun _ => Set.univ)
      { collect_keys := false, sets := alloc.vec.Vec.new eval.query.machine.KeySet, finished := alloc.vec.Vec.new Bool
        waiting := alloc.vec.Vec.new Bool, possible := alloc.vec.Vec.new Bool
        relied := alloc.vec.Vec.new Bool, changed := false, made := alloc.vec.Vec.new Usize }
      W1 heap ps1 := by
    refine ⟨⟨hW1, ⟨rfl, rfl, rfl, rfl, by simp, fun i σ ks _ h => by simp at h, fun _ _ _ _ => rfl,
      fun _ _ => rfl, fun i σ _ h => by simp at h,fun i σ _ h => by simp at h⟩⟩, ?_, ⟨rfl, fun i h => by simp at h,
      fun x h => by simp at h⟩, fun _ h => h, (fun h => by cases h), rfl, g.step⟩
    exact (Round.start c (Rc c none) _ _ _ _).mono (fun σ => iff_of_false (noFlags _ rfl σ) fun h => h)
      (fun _ h => h) fun _ h => h
  have cost := g.size
  simp only [owes,Nat.mul_zero,Nat.add_zero] at cost
  refine spec_bind (b.wide_round runtime items fresh V world E visit parts g.rest I (noFlags _ rfl)
    (noFlags _ rfl) hr hg hs hm (fun _ h => absurd rfl h) one
    (by unfold viabilityAllowance at room; omega) here1 paid1) ?_
  rintro ⟨r2,ms2,W2,heap2,state2⟩ ⟨xs2,ax2,a2⟩
  dsimp only at a2 ⊢
  rcases a2 with ⟨here2,paid2,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped paid1 ax2 stop rfl
  obtain ⟨⟨r',t',w',g',⟨⟩⟩,direct,endCall⟩ := (HeapSpec.bind_eq_ok ..).mp same
  simp only [uncurry,Result.ok.injEq,Prod.mk.injEq] at endCall
  obtain ⟨er,et,ew,eg⟩ := endCall
  subst r' t' w' g'
  simp only [direct,uncurry,bind_ok]
  cases r2
  case Err err =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact .granted ax2 here2 paid2 rfl
  case Ok u =>
  obtain ⟨N,S,ps2,I2,_⟩ := (post_spec (required_round_spec V.rep V.step hZ I
    (noFlags _ rfl) (noFlags _ rfl) hr hg hs hInG (fun _ h => absurd rfl h))).out direct
  have unchanged := widening_unchanged (z := z.add N) I2
  dsimp only at unchanged
  unfold try_solve_loop
  rw [loop.eq_1,loop.eq_1]
  simp only [try_solve_loop.body,unchanged,Bool.false_eq_true,↓reduceIte,bind_ok,spec_ok]
  exact .granted ax2 here2 paid2 rfl

end Lemma.Ir.Execution
