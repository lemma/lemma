module
public import Proofs.Query.RoundLoopChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world eval.query.ways
open WorldStorage WorldId WorldEnsure NeedStackSpec plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry place flag record row stride rep : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {C : Place → Prop}
    {W : eval.query.world.World} {h : heap.Heap} {ps : List Place} {i : Usize}
    {τ : Place} {state : M} {prior : List Event}

/-- Space and host correspondence required only at computations reached
    after pushing the initial place of a round. -/
def RoundWork (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (bound : Nat) (W : eval.query.world.World) (h : heap.Heap) (i : Usize) : Prop :=
  ∀ ns, W.stack.try_push (Lemma_irPlanTypingSlot _) i () = ok (.Ok (),ns,()) →
    ∀ t g, RoundPrefix { W with stack := ns } h t g →
    ∀ top, NeedStack.impl.top t.stack = ok (some top) →
      let u := { t with waiting := t.waiting.set top true }
      (∀ q y k, u.advance Lemma_irEvalQueryWorldRoundBuffer g top () = ok (.Err (.Need q),y,k,()) →
        y.table.places.val.length + y.wanted.val.length + 1 ≤ bound) ∧
      (∀ r y k, directCompute u g top = ok (.Ok r,y,k) → 2 * Lemma.Size.held y k + 1 ≤ bound) ∧
      ∀ s xs, live s xs → Passed m xs →
        computeCall (RoundBuffer.Blanket host) u g top s ⦃ r =>
          WorldEnded m live xs Halt.Stop (directCompute u g top) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄

theorem round_checked (b : Lemma.Size.RetryHost host m live word entry place flag record row rep)
    (links : SlotsAt (Option Link) host m live stride)
    (layout : RecordLayout m place flag record row bound)
    (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (stage : Stage c w) (fits : c.Fits) (precision : c.δ = δRust) (again : Again w)
    (R : RoundRep nodes c w C W h ps []) (asked : Asked nodes W h ps [] [])
    (wf : WfHeap nodes h) (atKey : ps[i.val]? = some τ) (good : Late.GoodP w c.ann τ)
    (unfinished : W.finished.val[i.val]? = some false) (small : i.val < bound)
    (work : RoundWork host m live bound W h i) (here : live state prior) (paid : Passed m prior) :
    W.round (RoundBuffer.Blanket host) h i state ⦃ r =>
      RoundEnded m live prior (W.round Lemma_irEvalQueryWorldRoundBuffer h i ()) r ⦄ := by
  have room := layout.room
  obtain ⟨⟨res,ns,⟨⟩⟩,push,okPush,stack⟩ := spec_imp_exists (push_spec R.stack i (by omega))
  dsimp only at okPush stack
  subst res
  obtain ⟨initial,empty⟩ := round_seed R asked atKey good unfinished (ns := ns) (by simpa using stack)
  unfold RoundEnded eval.query.world.World.round
  refine spec_bind (links.stack_push b.records.width here paid small room bytes push) ?_
  rintro ⟨r,t,s⟩ ⟨xs,ax,ans⟩
  dsimp only [uncurry] at ans ⊢
  rcases ans with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,from_err,bind_ok,spec_ok,id]
    exact .stopped paid ax stop rfl
  cases ok_injective same
  simp only [push,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.after_writes ax paid ?_
  refine round_loop_checked stage fits precision again ?_ .start initial wf empty active pass
  intro t g qs top rest s' ys history inv valid pending alive through
  obtain ⟨π,key,-⟩ := inv.todo _ List.mem_cons_self
  obtain ⟨head,get,matchTop⟩ := spec_imp_exists (top_spec inv.stack)
  have first : head = some top := by
    cases head with
    | none => simp at matchTop
    | some j => simp at matchTop; exact congrArg some (by scalar_tac)
  subst head
  obtain ⟨need,publish,run⟩ := work ns push t g history top get
  exact round_step_checked b links layout bytes stage fits precision again inv valid key pending
    through need publish (run _ _ alive through)

end Lemma.Ir.Execution
