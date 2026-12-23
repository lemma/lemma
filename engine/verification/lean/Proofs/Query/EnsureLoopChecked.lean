module
public import Proofs.Query.EnsureRoundChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world eval.query.ways
open WorldStorage WorldId WorldEnsure NeedStackSpec plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry place flag record row stride rep : Usize} {bound n : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {C : Place → Prop}
    {W : eval.query.world.World} {h : heap.Heap}

/-- Only a changed accepting pass can request another iteration. -/
inductive EnsurePrefix (W : eval.query.world.World) (h : heap.Heap) :
    eval.query.world.World → heap.Heap → Prop where
  | start : EnsurePrefix W h W h
  | again {t g u k} : EnsurePrefix W h t g →
      t.ensure_round Lemma_irEvalQueryWorldRoundBuffer g () = ok (.Ok true,u,k,()) →
      EnsurePrefix W h u k

def EnsureWork (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (bound : Nat) (W : eval.query.world.World) (h : heap.Heap) : Prop :=
  ∀ t g, EnsurePrefix W h t g → PassWork host m live bound t g

private theorem ensure_exit (ops : RoundBuffer M) (t : eval.query.world.World) (g : heap.Heap)
    (state : M) (i : Usize) :
    t.try_ensure_loop ops g state i false = ok (.Ok i,t,g,state) := by
  unfold eval.query.world.World.try_ensure_loop
  rw [loop.eq_1]
  simp only [eval.query.world.World.try_ensure_loop.body,Bool.false_eq_true,↓reduceIte,bind_ok]

theorem ensure_loop_checked (b : Lemma.Size.RetryHost host m live word entry place flag record row rep)
    (links : SlotsAt (Option Link) host m live stride)
    (layout : RecordLayout m place flag record row bound)
    (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (fits : c.Fits) (precision : c.δ = δRust)
    (work : EnsureWork host m live bound W h)
    {w : Late.World} {t : eval.query.world.World} {g : heap.Heap} {ps : List Place}
    (seen : EnsurePrefix W h t g) (stage : Stage c w)
    (inv : WorldRep nodes c w t g ps) (calm : Calm c n w C)
    (flags : ∀ (i : Nat) π, ps[i]? = some π → (t.finished.val[i]? = some true ↔ C π))
    (kept : ∀ π, C π → π ∈ ps) (wf : WfHeap nodes g)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior)
    (i : Usize) :
    t.try_ensure_loop (RoundBuffer.Blanket host) g state i true ⦃ r =>
      RoundEnded m live prior (t.try_ensure_loop Lemma_irEvalQueryWorldRoundBuffer g () i true) r ⦄ := by
  unfold RoundEnded eval.query.world.World.try_ensure_loop
  conv in (loop _ (t,g,(),true)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  unfold eval.query.world.World.try_ensure_loop.body
  simp only [↓reduceIte,Std.bind_assoc]
  refine spec_bind (ensure_round_checked b links layout bytes stage fits precision inv calm flags
    kept wf (work _ _ seen) here paid) ?_
  rintro ⟨r,u,k,s⟩ ⟨xs,ax,ans⟩
  dsimp only [uncurry] at ans ⊢
  rcases ans with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,from_err,bind_ok,spec_ok,id]
    exact .stopped paid ax stop rfl
  have run := restore_three (t.ensure_round Lemma_irEvalQueryWorldRoundBuffer g ())
  rw [same,bind_ok] at run
  change t.ensure_round Lemma_irEvalQueryWorldRoundBuffer g () = ok (r,u,k,()) at run
  have spec := ensure_round_spec stage fits precision inv calm flags kept wf
  rw [run,spec_ok] at spec
  simp only [run,bind_ok]
  cases r with
  | Err reason =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,from_err,bind_ok,uncurry,spec_ok]
    exact .granted ax active pass rfl
  | Ok more =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    cases more with
    | false =>
      change u.try_ensure_loop (RoundBuffer.Blanket host) k s i false ⦃ r =>
        RoundEnded m live prior (u.try_ensure_loop Lemma_irEvalQueryWorldRoundBuffer k () i false) r ⦄
      simp only [ensure_exit,spec_ok,RoundEnded,bind_ok,uncurry]
      exact .granted ax active pass rfl
    | true =>
      obtain ⟨w',qs,stage',next,inv',move,-,-,again⟩ := spec
      dsimp only at inv' move again
      obtain ⟨cut,calm',kept',flags',growth,-⟩ := again rfl
      have gt := growth _ _ (prev_late inv.toWorldCore cut)
      have cap := (total_le (prev_late inv'.toWorldCore (next.2.1 cut))).trans
        (Nat.mul_le_mul_right _ inv'.placesRoom)
      refine WorldEnded.after_writes ax paid ?_
      exact ensure_loop_checked b links layout bytes fits precision work (.again seen run)
        stage' inv' calm' flags' kept' move.wf active pass i
termination_by (heapRoom + 1) * (4 * Usize.max + 5 + Usize.max) - total Usize.max w ps
decreasing_by omega

end Lemma.Ir.Execution
