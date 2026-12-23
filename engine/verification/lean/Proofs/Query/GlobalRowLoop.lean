module
public import Proofs.Query.GlobalMemberChecked
public import Proofs.Query.GlobalAppendChecked
public import Proofs.Query.GlobalChildren
public import Proofs.Query.SizeGlobal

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

open Globals

/-- Each declaration contributes at most one row traversal. Only a granted
    traversal can be followed by the copy and then by the next declaration. -/
theorem WalkHost.member_rows {state : M} {prior : List Event}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (b : WalkHost host m live word entry place flag record slot stride pair way)
    (here : live state prior) (paid : Passed m prior)
    (hS : Setup c c.ann) (hrep : c.Fits)
    (A : WorldEnsure.At nodes c (wide c) R E id.val π pi W heap ps)
    (hnl : ¬ LeafW (c.widening c.ann) π) {P : Key} {I : Instance}
    {rs : List Place} (hi : AInstanceAt (c.widening c.ann) P I rs)
    {i : Usize} (hI : InstanceRep nodes heap i.val I)
    {D : Definition} (hD : c.prog.definitions[I.definition]? = some D)
    {d l : Nat} {leads : Slice Bool} (hL : LeadsOk c d l leads.val)
    {mine : IdSet} {T : Place → Prop} (hm : PlacesOf ps mine T)
    {C : Caps} {ctx : context.Ctx} (hw : Held C ctx W heap)
    (budget : ReadBudget W ps R bound) (layout : WalkLayout m place flag record slot stride pair way bound)
    {count : Usize} (hc : count.val = D.members.length) (j : Usize)
    (out : alloc.vec.Vec eval.query.world.Reached)
    (space : held W heap + (count.val - j.val) * (rowChildren C + 8) ≤ bound)
    (copies : out.val.length + (count.val - j.val) * (rowChildren C + 8) ≤ bound) :
    W.global_member_rows_loop (RoundBuffer.Blanket host) heap i leads mine state out count j ⦃ r =>
      VisitEnded m live prior (W.global_member_rows_loop Lemma_irEvalQueryWorldRoundBuffer
        heap i leads mine () out count j) r ⦄ := by
  unfold VisitEnded eval.query.world.World.global_member_rows_loop
  rw [loop.eq_1]
  conv in (loop _ (W,heap,mine,(),out,j)) => rw [loop.eq_1]
  simp only [eval.query.world.World.global_member_rows_loop.body]
  by_cases lt : j < count
  case neg =>
    simp only [lt,ite_false,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have hj : j.val < count.val := by simpa using lt
  have max : count.val ≤ Usize.max := by scalar_tac
  obtain ⟨k,inc,step⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; omega)
  have hk : k.val = j.val + 1 := by simpa using step
  rw [show count.val - j.val = (count.val - k.val) + 1 by omega,Nat.succ_mul] at space copies
  obtain ⟨r0,room,h0⟩ := spec_imp_exists (world_room_spec A.known.core)
  simp only [lt,ite_true,room,bind_ok]
  cases r0 with
  | Err reason =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  | Ok _ =>
  obtain ⟨r1,room1,h1⟩ := spec_imp_exists (table_room_spec (alloc.vec.Vec.len out))
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,room1]
  cases r1 with
  | Err reason =>
    simp only [bind_ok,from_halt,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  | Ok _ =>
  have outCap : out.val.length ≤ heapRoom := by simpa using h1
  simp only [bind_ok,Std.bind_assoc,uncurry]
  refine spec_bind (b.global_rows here paid hS hrep A h0.1 hnl hi hI hD (mi := j)
    (by omega) leads hm hw (by omega) budget layout) ?_
  rintro ⟨decision,t,h,s,u⟩ ⟨xs,cx,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [bind_ok,from_halt,spec_ok]
    exact WorldEnded.stopped paid cx stop rfl
  obtain ⟨⟨r,w2,h2,s2,⟨⟩⟩,run,last⟩ := (bind_eq_ok ..).mp same
  cases ok_injective last
  simp only [run,bind_ok]
  cases decision with
  | Err reason =>
    simp only [from_halt,bind_ok,spec_ok]
    exact WorldEnded.granted cx active pass rfl
  | Ok children =>
  refine WorldEnded.after_writes cx paid ?_
  have sem := global_rows_spec hS hrep A h0.1 hnl hi hI hD (mi := j) (by omega) hL hm
  rw [run,spec_ok] at sem
  obtain ⟨ps2,n,move,known,kept,kids,cap⟩ := sem
  dsimp only at move known kept kids cap
  have costs := post_iff.mp (eval_query_world_World_global_rows hw i j leads mine) _ run
  have len := known.core.table.1.length_eq
  have growth : held t h ≤ held W heap + (rowChildren C + 8) := costs.1.2.size
  have few : ps2.length ≤ bound := by unfold held at growth space; omega
  have short : children.val.length ≤ rowChildren C := costs.2.1
  have big := usize_big
  simp only [bind_ok,Std.bind_assoc]
  refine spec_bind (b.append_children layout active pass out kids few known.core.placesRoom
    (by omega) (by omega)) ?_
  rintro ⟨res,dst,lastHost⟩ ⟨⟨ys,cy,finish⟩,ordered⟩
  dsimp only at finish ordered ⊢
  rcases finish with ⟨active2,pass2,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [_root_.id,uncurry,query.astep.lists.allocated,bind_ok,from_halt,spec_ok]
    exact WorldEnded.stopped pass cy stop rfl
  obtain ⟨v,push,eq⟩ := (bind_eq_ok ..).mp same
  cases ok_injective eq
  obtain ⟨added,combine,rel⟩ := ordered rfl
  have size := rel.length_eq
  have enough : dst.val.length + (count.val - k.val) * (rowChildren C + 8) ≤ bound := by
    rw [combine,List.length_append]
    omega
  simp only [Lemma.Size.direct_push_reached,push,query.astep.lists.allocated,bind_ok,uncurry,inc]
  refine spec_mono (b.member_rows active2 pass2 hS hrep (A.next move known) hnl hi
    (heapExtends_instance move.step.heap hI) hD hL kept costs.1.2.caps
    (budget.move A.known.core move) layout hc k dst (by omega) enough) ?_
  exact fun _ h => WorldEnded.prepend h cy pass
termination_by count.val - j.val
decreasing_by omega

end Lemma.Ir.Execution
