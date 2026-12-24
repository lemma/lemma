module
public import Proofs.Query.RowItemsHost

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval PathsSpec QueryGraph HeapSpec QueryTable
open query.table plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry pat edge : Usize} {bound : Nat}

/-- Descend from the already indexed prefix. Registration precedes the optional
row write, so refusal of that write includes the cost of the new index entry. -/
theorem GraphHost.row_descend (b : GraphHost host m live word entry pat edge bound)
    (cache : StrictHost host m live) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    (steps : PathSteps) {heap : heap.Heap} {κ : Key} (way : WayRep heap κ steps.val) :
    ∀ n : Nat, ∀ (ix : paths.PathIndex) (keys : List (Usize × Usize))
      (v : alloc.vec.Vec Usize) (i : Usize), i.val = n → n ≤ steps.val.length →
      IxMap ix keys → keys.length + n ≤ bound → v.val.length + n ≤ bound →
      ∀ {state : M} {prior : List Event}, live state prior → Passed m prior →
      query.graph.try_push_row_keys_loop (paths.PathBuffer.Blanket host)
        (plan.typing.Slot.Blanket _ host) heap ix v state steps i ⦃ r =>
        WorldEnded m live prior id
          (do let (a,t,w,_) ← query.graph.try_push_row_keys_loop Lemma_irEvalPathsPathBuffer
                (Lemma_irPlanTypingSlot _) heap ix v () steps i
              ok (a,t,w)) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro ix keys v i hi len index count size state prior here paid
    unfold query.graph.try_push_row_keys_loop
    conv in (loop _ (ix,v,(),i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    have stop : ¬ i > 0#usize := by scalar_tac
    simp only [uncurry,query.graph.try_push_row_keys_loop.body,stop,↓reduceIte,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  | succ n ih =>
    intro ix keys v i hi len index count size state prior here paid
    unfold query.graph.try_push_row_keys_loop
    conv in (loop _ (ix,v,(),i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    have pos : i > 0#usize := by scalar_tac
    obtain ⟨j,sub,js⟩ := usize_sub_ok (x := i) (y := 1#usize) (by scalar_tac)
    have jn : j.val = n := by rw [js,hi]; simp
    obtain ⟨⟨p,q,s⟩,atStep⟩ : ∃ st, steps.val[j.val]? = some st :=
      ⟨_,List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨_,before,_,_,_,_⟩ := way.2 j.val _ atStep
    dsimp only at before
    obtain ⟨cb,hcb⟩ : ∃ c, heap.cells.val[q.val]? = some c :=
      ⟨_,List.getElem?_eq_getElem before.lt⟩
    have room := b.room
    simp only [uncurry,query.graph.try_push_row_keys_loop.body,pos,↓reduceIte,sub,bind_ok,
      vec_index_ok atStep]
    obtain ⟨new,pi,more,ins,index2,ml⟩ := graph_position index p 0#usize (by omega)
    obtain ⟨ys,space,u,⟨write,h2,p2⟩ | ⟨reason,other,write,stop⟩⟩ :=
      cache.graph_register cells here paid index (by omega) ins
    case inr =>
      simp only [write,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
      exact WorldEnded.stopped paid space stop rfl
    simp only [write,Lemma_irEvalPathsPathBuffer.register,ins,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch]
    refine WorldEnded.after_writes space paid ?_
    have skip := ih pi more v j jn (by omega) index2 (by omega) (by omega) h2 p2
    cases s with
    | Label | Application => simp only [bind_ok,Bool.false_eq_true,↓reduceIte]; exact skip
    | Position =>
      simp only [bind_ok,↓reduceIte,vec_index_ok hcb]
      cases cb
      case PathPush base seg =>
        cases seg
        case Label =>
          simp only [bind_ok,↓reduceIte]
          obtain ⟨zs,fit,z,⟨saved,store,push,h3,p3⟩ | ⟨reason,store,stop⟩⟩ :=
            SlotsAt.write_bounded b.merge.ids b.width h2 p2 (v := v) q (by omega) room b.word_bytes
          case inr =>
            simp only [store,uncurry,bind_ok,WorldId.from_err,spec_ok]
            exact WorldEnded.stopped p2 fit stop rfl
          simp only [store,Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok]
          refine WorldEnded.after_writes fit p2 ?_
          obtain ⟨w,save,wv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v q (by omega))
          rw [push,ok.injEq] at save
          subst w
          exact ih pi more saved j jn (by omega) index2 (by omega)
            (by rw [wv,List.length_append,List.length_singleton]; omega) h3 p3
        all_goals simp only [bind_ok,Bool.false_eq_true,↓reduceIte]; exact skip
      all_goals simp only [bind_ok,Bool.false_eq_true,↓reduceIte]; exact skip

/-- The visited prefixes and the prefixes still to descend are disjoint.
Together they occupy at most one entry per heap cell. -/
theorem GraphHost.row_path (b : GraphHost host m live word entry pat edge bound)
    (cache : StrictHost host m live) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    {nodes : List ir.program.Node} {heap : heap.Heap} (hw : WfHeap nodes heap)
    (hroom : heap.cells.val.length ≤ heapRoom) (space : heap.cells.val.length < bound)
    {ix : paths.PathIndex} {keys : List (Usize × Usize)} (index : IxMap ix keys)
    (held : ∀ q ∈ keys, ∃ k, PathRep heap q.1.val k)
    (v : alloc.vec.Vec Usize) (size : v.val.length ≤ keys.length)
    (path : Usize) {κ : Key} (hp : PathRep heap path.val κ)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior) :
    query.graph.try_push_row_keys (paths.PathBuffer.Blanket host)
        (plan.typing.Slot.Blanket _ host) heap path ix v state ⦃ r =>
      WorldEnded m live prior id
        (do let (a,t,w,_) ← query.graph.try_push_row_keys Lemma_irEvalPathsPathBuffer
              (Lemma_irPlanTypingSlot _) heap path ix v ()
            ok (a,t,w)) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  unfold query.graph.try_push_row_keys
  obtain ⟨⟨added,pi⟩,ins,e,hs,he,h0⟩ := spec_imp_exists (insert_zero_spec index held hroom)
  have length := held_room index.nodup held
  obtain ⟨xs,fit,t,⟨write,h1,p1⟩ | ⟨reason,other,write,stop⟩⟩ :=
    cache.graph_register cells here paid index (by omega) ins
  case inr =>
    simp only [write,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid fit stop rfl
  simp only [write,Lemma_irEvalPathsPathBuffer.register,ins,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.after_writes fit paid ?_
  have held1 : ∀ q ∈ keys ++ e, ∃ k, PathRep heap q.1.val k := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact held q hq
    · rw [he q hq]; exact ⟨[], PathRep.nil hw.1⟩
  obtain ⟨⟨decision,u⟩,call,result⟩ := spec_imp_exists (ascend_spec
    (cachePaths cache (prior ++ xs) bound) (state := t)
    ⟨[],.empty,by simpa using h1,by simpa using p1⟩ hw
    (fun p => p ∈ (keys ++ e).map (·.1)) (fun p i => (p,i) ∈ keys ++ e)
    (ix_get_map hs) h0 path κ hp (by omega))
  cases decision with
  | Err reason =>
    obtain ⟨ys,bill,stop⟩ := result
    simp only [call,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped p1 (bill.layout le_rfl cells) stop rfl
  | Ok pair =>
    obtain ⟨x,steps⟩ := pair
    obtain ⟨⟨ys,bill,active,pass⟩,direct,way,unseen,_⟩ := result
    simp only [call,direct,uncurry,bind_ok]
    refine WorldEnded.after_writes (bill.layout le_rfl cells) p1 ?_
    obtain ⟨_,_,_,_,allKeys,_⟩ := spec_imp_exists
      (push_loop_spec steps way held1 unseen v.val (by simp; omega) hroom pi v steps.len
        ⟨by simp,by simpa using hs,[],by simp,by simp,by simp,
          fun qq l j rest _ h₁ h₂ => by simp at h₁; omega⟩)
    simp only [(show (0#usize).val = 0 by rfl),List.drop_zero] at allKeys
    have combined := held_room allKeys.nodup (heap := heap) (by
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact held1 q hq
      · obtain ⟨st,hst,rfl⟩ := List.mem_map.mp hq
        obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mp hst)
        exact ⟨_,(way.2 _ _ get).1⟩)
    simp only [List.length_append,List.length_map,List.length_reverse] at combined
    exact b.row_descend cache cells steps way steps.val.length pi (keys ++ e) v steps.len
      (by simp) le_rfl hs (by simp; omega) (by omega) active pass

end Lemma.Ir.Execution
