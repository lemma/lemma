module
public import Proofs.Query.SiteNode
public import Proofs.Query.GraphWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval QueryTable QueryGraph HeapSpec TableSpec eval.query.graph
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry pat edge pair : Usize} {bound : Nat} {state : M} {prior : List Event}

structure SiteStack (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (pair : Usize) (bound : Nat) : Prop where
  slots : SlotsAt (Usize × Usize) host m live pair
  bytes : bound * pair.val < 2 ^ (m.bits - 1)

/-- The walk and the builder share one allocation history. Neither intermediate
state escapes when the host refuses storage. -/
def siteResult {α β : Type} (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (direct : Result (core.result.Result α storage.Stop × β × GraphBuilder × Unit))
    (out : core.result.Result α storage.Stop × β × GraphBuilder × M) : Prop :=
  WorldEnded m live prior id
    (do let (r,w,b,_) ← direct
        ok (r,w,b)) (out.1,(out.2.1,out.2.2.1),out.2.2.2)

/-- The table is updated before the work stack grows. If that second
allocation fails the earlier grants still belong to the caller. -/
theorem GraphHost.site_node (b : GraphHost host m live word entry pat edge bound)
    (stack : SiteStack host m live pair bound)
    (here : live state prior) (paid : Passed m prior)
    {w : SiteWalk} {g : GraphBuilder} (wf : WfKeyTable w.at)
    (few : w.at.entries.val.length < bound) (space : w.stack.val.length < bound)
    (room : g.nodes.val < bound) (f : Usize) :
    w.try_node_of (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
        g f state ⦃ r => siteResult m live prior
          (w.try_node_of Lemma_irEvalTableIndexBuffer (Lemma_irPlanTypingSlot _) g f ()) r ⦄ := by
  have max := b.room
  unfold SiteWalk.try_node_of siteResult
  obtain ⟨o,fetch,-⟩ := spec_imp_exists (get_spec w.at (f,0#usize,0#usize) wf)
  rw [fetch,bind_ok]
  cases o with
  | some y =>
    simp only [spec_ok,uncurry,bind_ok]
    exact WorldEnded.granted (writes := []) (by simp [Addressable])
      (by simpa using here) (by simpa using paid) rfl
  | none =>
    obtain ⟨⟨y,dst⟩,fresh,-⟩ := spec_imp_exists (fresh_spec g (by omega))
    obtain ⟨⟨added,kt⟩,ins,-⟩ := spec_imp_exists (insert_spec w.at (f,0#usize,0#usize) y
      wf (fun _ => by omega))
    obtain ⟨xs,a,t,⟨mark,h1,p1⟩ | ⟨reason,mark,stop⟩⟩ :=
      b.merge.mark b.width here paid few ins
    case inr =>
      simp only [fresh,table.IndexBuffer.Blanket.remember,mark,uncurry,bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
      exact WorldEnded.stopped paid (a.layout b.cells b.start) stop rfl
    simp only [fresh,table.IndexBuffer.Blanket.remember,mark,Lemma_irEvalTableIndexBuffer.remember,
      ins,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    refine WorldEnded.after_writes (a.layout b.cells b.start) paid ?_
    obtain ⟨ys,fit,u,⟨out,store,push,h2,p2⟩ | ⟨reason,store,stop⟩⟩ :=
      SlotsAt.write_bounded stack.slots b.width h1 p1 (f,y) space b.room stack.bytes
    · simp only [store,Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok,
        spec_ok]
      exact WorldEnded.granted fit h2 p2 rfl
    · simp only [store,uncurry,bind_ok,
        WorldId.from_err,spec_ok]
      exact WorldEnded.stopped p1 fit stop rfl

theorem GraphHost.site_label (b : GraphHost host m live word entry pat edge bound)
    (here : live state prior) (paid : Passed m prior)
    {kt0 : table.KeyTable} {g : GraphBuilder} (wf : WfKeyTable kt0)
    (few : kt0.entries.val.length < bound)
    (room : g.nodes.val < bound) (x l : Usize) :
    SiteWalk.try_after_label (table.IndexBuffer.Blanket host) kt0
        g x l state ⦃ r => siteResult m live prior
          (SiteWalk.try_after_label Lemma_irEvalTableIndexBuffer kt0 g x l ()) r ⦄ := by
  have max := b.room
  unfold SiteWalk.try_after_label siteResult
  obtain ⟨o,fetch,-⟩ := spec_imp_exists (get_spec kt0 (x,l,0#usize) wf)
  rw [fetch,bind_ok]
  cases o with
  | some y =>
    simp only [spec_ok,uncurry,bind_ok]
    exact WorldEnded.granted (writes := []) (by simp [Addressable])
      (by simpa using here) (by simpa using paid) rfl
  | none =>
    obtain ⟨⟨y,dst⟩,fresh,-⟩ := spec_imp_exists (fresh_spec g (by omega))
    obtain ⟨⟨added,kt⟩,ins,-⟩ := spec_imp_exists (insert_spec kt0 (x,l,0#usize) y
      wf (fun _ => by omega))
    obtain ⟨xs,a,t,⟨mark,h1,p1⟩ | ⟨reason,mark,stop⟩⟩ :=
      b.merge.mark b.width here paid few ins
    case inr =>
      simp only [fresh,table.IndexBuffer.Blanket.remember,mark,uncurry,bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
      exact WorldEnded.stopped paid (a.layout b.cells b.start) stop rfl
    simp only [fresh,table.IndexBuffer.Blanket.remember,mark,Lemma_irEvalTableIndexBuffer.remember,
      ins,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
    exact WorldEnded.granted (a.layout b.cells b.start) h1 p1 rfl

end Lemma.Ir.Execution
