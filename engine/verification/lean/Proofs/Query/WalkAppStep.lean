module
public import Proofs.Query.DirectChildren
public import Proofs.Query.WalkFunding

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure WorldStorage
open plan.occurrences.Direct.Insts QuerySearch Lemma.Size

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record slot stride pair way : Usize}
    {bound : Nat} {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec}
    {id : Usize} {π : Place} {pi : eval.outcome.Place}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Link.PathsSpec

set_option maxHeartbeats 1600000 in
theorem WalkHost.app_step (b : WalkHost host m live word entry place flag record slot stride pair way)
    (layout : WalkLayout m place flag record slot stride pair way bound)
    (here : live state prior) (paid : Passed m prior)
    {C : Caps} {ctx : eval.context.Ctx} (hw : Held C ctx W heap)
    (space : held W heap + 5 ≤ bound) (budget : ReadBudget W ps R bound)
    (hS : Setup c c.ann) (hrep : c.Fits)
    (A : WorldEnsure.At nodes c (wide c) R E id.val π pi W heap ps) (hfit : WorldEnsure.Fit heap 64)
    (hnl : ¬ LeafW (c.widening c.ann) π) {k n : Usize} {nl : Nat} (hn : NatRep n nl) {P : Key}
    {wk : eval.query.world.Walk} (hk : W.walks.val[k.val]? = some wk)
    (h : WalkRep nodes heap ps W.ways (c.widening c.ann) P wk) :
    eval.query.world.World.app_step (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
      (steps.ApplicationBuffer.Blanket host) (eval.cells.FrameBuffer.Blanket host)
      (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
      W heap k n state ⦃ r => ReadEnded m live prior
        (W.app_step Lemma_irEvalQueryWorldRecordBuffer directIds
          Lemma_irEvalStepsApplicationBuffer Lemma_irEvalCellsFrameBuffer
          (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) heap k n ()) r ⦄ := by
  unfold ReadEnded eval.query.world.World.app_step
  simp only [vec_index_ok hk,bind_ok]
  rcases h.1 with ⟨hst,hno⟩ | ⟨⟨i,parent⟩,I,rs,hst,hi,hI,hway⟩
  · simp only [hst,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  rw [hst]
  dsimp only at hI hway ⊢
  have a := (MergeWrites.start (bound := bound) b.records.merge.wordSize).layout
    layout.arrays.cells layout.arrays.start
  obtain ⟨u,⟨empty,new,active,pass,direct⟩ | ⟨reason,new,stop⟩⟩ :=
    b.records.merge.empty_decision b.records.width here paid
  case inr =>
    simp only [new,uncurry,query.astep.lists.allocated,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok]
    exact WorldEnded.stopped paid a stop rfl
  have init := idSet_new_spec
  rw [direct,spec_ok] at init
  simp only [new,direct_new_ids,direct,uncurry,query.astep.lists.allocated,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  have length := A.known.core.table.1.length_eq
  have small := space
  unfold held at small
  refine spec_bind (b.records.walk_app_children b.runtime b.reached active pass hS hrep A hfit
    hnl hi (s := ⟨i,empty⟩) hI (PlacesOf.empty init) hn (by omega) (by omega)
    layout.arrays budget layout.items layout.reached) ?_
  rintro ⟨res,W1,h1,u1⟩ ⟨ys,cy,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active1,pass1,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact WorldEnded.prepend (.stopped pass cy stop rfl) a paid
  obtain ⟨⟨r,w1,h0,⟨⟩⟩,run,last⟩ := (bind_eq_ok ..).mp same
  cases ok_injective last
  simp only [run,uncurry,bind_ok]
  cases res with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact WorldEnded.prepend (.granted cy active1 pass1 rfl) a paid
  | Ok out =>
  simp only [bind_ok]
  have app : Lemma.Link.WorldStorage.directApps W heap ⟨i,empty⟩ n = ok (.Ok out,W1,h1) := by
    simp only [Lemma.Link.WorldStorage.directApps,run,uncurry,bind_ok]
  have sem := app_children_spec hS hrep A hfit hnl hi (s := ⟨i,empty⟩) hI (PlacesOf.empty init) hn
  rw [app,spec_ok] at sem
  obtain ⟨ps1,n1,M1,K1,hg1,hsame1,hkids,-⟩ := sem
  have size := (post_iff.mp (Link_WorldStorage_directApps hw ⟨i,empty⟩ n) _ app).1.2.size
  dsimp only at size K1 hkids
  refine spec_bind (b.child_state layout active1 pass1 K1.core (by omega) hkids parent) ?_
  rintro ⟨decision,W2,u2⟩ ⟨zs,cz,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active2,pass2,same⟩ | ⟨reason,rfl,stop,-⟩
  · obtain ⟨⟨r,w2,⟨⟩⟩,run2,last⟩ := (bind_eq_ok ..).mp same
    cases ok_injective last
    cases decision <;> simp only [run2,uncurry,bind_ok,from_halt,spec_ok] <;>
      exact WorldEnded.prepend (WorldEnded.prepend (.granted cz active2 pass2 rfl) cy pass) a paid
  · simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact WorldEnded.prepend (WorldEnded.prepend (.stopped pass1 cz stop rfl) cy pass) a paid

end Lemma.Ir.Execution
