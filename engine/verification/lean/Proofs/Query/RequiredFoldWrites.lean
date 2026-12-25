module
public import Proofs.Query.RequiredFoldStep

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

theorem RequiredHost.combine_keys (b : RequiredHost host m live word entry place flag record row stride bound)
    (inter : Bool) (wf : WfHeap nodes heap) {collect : Bool} {a d : KeySet} {X Y : Set Key}
    (left : Tracks collect heap a X) (right : Tracks collect heap d Y)
    (cells : 2 * heap.cells.val.length ≤ bound) (active : live state prior) (pass : Passed m prior) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (∃ dst, keyMerge inter (table.IndexBuffer.Blanket host) a d state = ok (.Ok dst,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        keyMerge inter QueryTable.directIds a d () = ok (.Ok dst,()) ∧
        Tracks collect heap dst (if inter then X ∩ Y else X ∪ Y)) ∨
      ∃ reason, keyMerge inter (table.IndexBuffer.Blanket host) a d state = ok (.Err reason,next) ∧
        GrowthStop m (prior ++ writes) reason := by
  have room := b.layout.room
  have run : MergeRun m live bound (keyMerge inter (table.IndexBuffer.Blanket host) a d)
      (keyMerge inter QueryTable.directIds a d) := by
    cases inter
    · exact b.records.merge.required_union b.records.width left right cells room
    · exact b.records.merge.required_inter b.records.width left right (by omega) room
  obtain ⟨xs,bill,s,out⟩ := run active pass
  refine ⟨_,bill.layout b.layout.cells b.layout.start,s,?_⟩
  rcases out with ⟨dst,write,here,paid,direct⟩ | stop
  · refine .inl ⟨dst,write,here,paid,direct,?_⟩
    have post : keyMerge inter QueryTable.directIds a d () ⦃ r =>
        ∃ v, r.1 = .Ok v ∧ Tracks collect heap v (if inter then X ∩ Y else X ∪ Y) ⦄ := by
      cases inter
      · exact try_union_spec left right (by omega)
      · exact try_inter_spec wf left right (by omega)
    rw [direct,spec_ok] at post
    obtain ⟨v,hv,track⟩ := post
    cases hv
    exact track
  · exact .inr stop

set_option maxHeartbeats 1300000 in
/-- Each iteration charges the dependency lookup first. A dependency
    request returns immediately. A key merge only follows a value. -/
theorem RequiredHost.fold_keys (b : RequiredHost host m live word entry place flag record row stride bound)
    (inter : Bool) {qs : Slice eval.outcome.Place} {σs : List Place}
    (hq : List.Forall₂ (PlaceRep nodes heap) qs.val σs)
    (places : ps.length ≤ bound) (cells : 2 * heap.cells.val.length ≤ bound)
    {ms : Requireds} {state : M} {prior : List Event} {acc : KeySet} {X : Set Key}
    (T : St Z nodes c dp S ms W heap ps) (hw : ∀ σ ∈ σs, Wait ms ps σ → AtRow σ)
    (tracked : Tracks ms.collect_keys heap acc X)
    (active : live state prior) (pass : Passed m prior) (j : Usize) :
    keyFold inter (RequiredBuffer.Blanket host) ms W qs state acc none j ⦃ r =>
      WorldEnded m live prior Halt.Stop (do
        let (res,t,_) ← keyFold inter Lemma_irEvalQueryMachineRequiredBuffer ms W qs () acc none j
        ok (res,t)) (r.1,r.2.1,r.2.2) ⦄ := by
  by_cases lt : j < Slice.len qs
  case neg =>
    simp only [keyFold_end lt,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using active) (by simpa using pass) rfl
  have hj : j.val < σs.length := by rw [← hq.length_eq]; exact lt
  obtain ⟨p,hp,rep⟩ := Lemma.Link.forall₂_getElem?' hq (List.getElem?_eq_getElem hj)
  obtain ⟨k,inc,kv⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
  have succ : k.val = j.val + 1 := by simpa using kv
  obtain ⟨xs,ax,t,next,out⟩ := b.read_key T rep (hw _ (List.getElem_mem hj)) places cells active pass
  rw [keyFold_step lt hp inc,keyFold_step lt hp inc]
  rcases out with ⟨result,call,direct,here,paid,T1,step,answer⟩ | ⟨reason,call,stop⟩
  case inr =>
    erw [call,bind_ok]
    exact (spec_ok _).mpr (.stopped pass ax stop rfl)
  erw [call,bind_ok,direct,bind_ok]
  refine WorldEnded.after_writes ax pass ?_
  cases result with
  | Err x =>
    simp only [uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here) (by simpa using paid) rfl
  | Ok ks =>
    obtain ⟨ys,ay,last,resp⟩ := b.combine_keys inter T.world.wf tracked answer.1 cells here paid
    simp only [uncurry]
    rcases resp with ⟨dst,write,live',pass',same,track⟩ | ⟨reason,write,stop⟩
    · erw [write,bind_ok,same,bind_ok]
      refine WorldEnded.after_writes ay paid ?_
      rw [← step.requireds.mode] at track
      exact b.fold_keys inter hq places cells T1 (fun σ mem h => hw σ mem ((step.wait T _).mp h))
        track live' pass' k
    · erw [write,bind_ok]
      exact (spec_ok _).mpr (.stopped paid ay stop rfl)
termination_by qs.val.length - j.val
decreasing_by
  have inside : j.val < qs.val.length := lt
  omega

end Lemma.Ir.Execution
