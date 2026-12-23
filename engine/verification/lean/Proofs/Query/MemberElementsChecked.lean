module
public import Proofs.Query.WalkInstanceWrites
public import Proofs.Query.MemberLoopChecked
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval WorldEnsure Lemma.Machine Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {bound : Nat} {nodes : List ir.program.Node}
    {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
    {pi : outcome.Place} {W : eval.query.world.World} {h : heap.Heap} {ps : List Place}
open QueryTable Lemma.Link.WorldStorage eval.query.world QueryDepthW QueryDepthW.Rank

variable {word entry place flag record row : Usize}

open Lemma.Size eval.query.table

set_option maxHeartbeats 2000000 in
theorem RecordHost.member_elements (b : RecordHost host m live word entry place flag record row)
    (strict : StrictHost host m live)
    (here : live state prior) (paid : Passed m prior)
    (hS : Stage c w) (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (budget : ReadBudget W ps R bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {reads : IdSet} {rd : List Place} (hr : PlacesOf ps reads (· ∈ rd))
    (below : ∀ ρ ∈ rd, Late.MayRead' w π ρ)
    {el : Elems} {T : Thunk → Prop} {F : Place → Prop} (hel : ElemsOf nodes h ps el T F)
    (space : 2 * (held W h + 1 + 2 * h.cells.val.length) ≤ bound) :
    W.member_elements (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        (cells.FrameBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
        h pi reads el state ⦃ r => WorldEnded m live prior Halt.Stop
        (do let (out,t,g,d,_) ← W.member_elements Lemma_irEvalQueryWorldRecordBuffer directIds
              Lemma_irEvalCellsFrameBuffer (Lemma_irPlanTypingSlot _) h pi reads el ()
            ok (out,t,g,d))
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  obtain ⟨Φ,x⟩ := π
  have hN := A.known.core.nodesEq
  unfold eval.query.world.World.member_elements
  rcases project_node A.rep.2 with ⟨e,l,a,t,E0,ln,ds,ty,node,rfl,he,hl⟩ | ⟨n,hn,other,-⟩
  swap
  · simp only [s1_node_index W.ctx pi n (hN ▸ hn),bind_ok]
    have done : WorldEnded m live prior Halt.Stop
        (ok (core.result.Result.Ok (),W,h,el)) (.Ok (), (W,h,el), state) :=
      .granted (writes := []) (by simp [Addressable]) (by simpa using here)
        (by simpa using paid) rfl
    cases n <;> first | (simp only [bind_ok,uncurry,spec_ok]; exact done) | exact absurd rfl (other _ _ _ _)
  simp only [s1_node_index W.ctx pi _ (hN ▸ node),bind_ok,eval.query.world.World.rep,
    Std.bind_assoc,uncurry]
  have hp : PlaceRep nodes h { pi with expr := e } ⟨Φ,E0⟩ := ⟨A.rep.1,he⟩
  have few : ps.length < bound := by
    have := A.known.core.table.1.length_eq
    unfold held at space
    omega
  refine spec_bind (b.checked_recall here paid A.known.toOpen hp few layout
    (fun i => budget i _)) ?_
  rintro ⟨result,t1,s1⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  simp only [try_recall_eq,same,uncurry,bind_ok]
  cases result with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,from_halt,bind_ok,uncurry,spec_ok]
    exact .granted ax active pass rfl
  | Ok src =>
  have P := recall_spec A hp (below_project hS.fam.ranked A.good)
  rw [same,spec_ok] at P
  obtain ⟨ps1,n,move,known,rep,-⟩ := P
  dsimp only at move known rep
  have cap := (Lemma.Size.Link_WorldStorage_directRecall caps _).out same
  have cost := cap.2.2.size
  dsimp only at cost
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,uncurry]
  refine WorldEnded.after_writes ax paid ?_
  refine spec_bind (b.merge.walk_instances b.width active pass A.known.wf rep.1
    (by omega) layout.cells) ?_
  rintro ⟨res,s2⟩ (⟨js,rfl,⟨ys,ay,live2,pass2⟩,call,-,-⟩ | ⟨reason,rfl,ys,ay,stop⟩)
  case inr =>
    simp only [uncurry,eval.query.astep.lists.allocated,from_halt,bind_ok,spec_ok]
    exact .stopped pass ay stop rfl
  have checked := insts_checked (Lemma_irPlanTypingSlot _) rep.1 _ _ () trivial
    (QueryLists.direct_store _)
  rw [call,spec_ok] at checked
  rcases checked with ⟨js',eq,-,hjs,len⟩ | ⟨reason,-,bad⟩
  case inr => contradiction
  cases eq
  simp only [call,uncurry,eval.query.astep.lists.allocated,bind_ok]
  refine WorldEnded.after_writes ay pass ?_
  exact b.member_loop strict live2 pass2 hS (A.next move known) layout items
    (budget.move A.known.core move) cap.2.2.caps (hr.mono move.step.places) below hjs hl
    (hel.mono (heapExtends_refl _) move.step.places) (k := 0#usize) (by simp; omega)

end Lemma.Ir.Execution
