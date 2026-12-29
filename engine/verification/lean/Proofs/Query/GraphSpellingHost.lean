module
public import Proofs.Query.GraphSpelling
public import Proofs.Query.GraphFollowHost
public import Proofs.Query.GraphAfter
public import Proofs.Query.GraphIndexHost

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval PathsSpec QueryGraph HeapSpec QueryTable
open query.table plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry pat edge stride : Usize} {bound : Nat}

/-- Register the root, build the initial set and outgoing edge index,
then store the set. Every stage sees the grants of its predecessors. -/
theorem GraphHost.spell_start (b : GraphHost host m live word entry pat edge bound)
    (cache : StrictHost host m live) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    {header flag index out : Usize} (prune : PruneHost host m live header flag word index out bound)
    (sets : SlotsAt IdSet host m live stride) (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (kg : query.graph.KeyGraph) (wf : GraphWf kg) (few : kg.nodes.val < bound)
    (edges : kg.edges.val.length ≤ bound)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior) :
    query.graph.Spelling.try_new (table.IndexBuffer.Blanket host) (paths.PathBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket _ host) (plan.typing.Slot.Blanket _ host) kg state ⦃ r =>
      WorldEnded m live prior id
        (query.graph.Spelling.try_new QueryTable.directIds Lemma_irEvalPathsPathBuffer
          (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanTypingSlot _) kg ()) (r.1,(),r.2) ⦄ := by
  have room := b.room
  obtain ⟨ix,empty,hix⟩ := spec_imp_exists ix_new_map
  obtain ⟨⟨a,ix1⟩,put,-,hix1⟩ := spec_imp_exists
    (ix_insert_map hix 0#usize 0#usize (by simp) (by simp; scalar_tac))
  unfold query.graph.Spelling.try_new
  obtain ⟨xs,layout,t,⟨write,h1,p1⟩ | ⟨reason,other,write,stop⟩⟩ :=
    cache.graph_register cells here paid hix (by simp; omega) put
  case inr =>
    simp only [empty,write,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid layout stop rfl
  simp only [empty,write,Lemma_irEvalPathsPathBuffer.register,put,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.after_writes layout paid ?_
  obtain ⟨st,start,hst⟩ := spec_imp_exists (start_spec kg (by omega))
  obtain ⟨outs,rows,houts,short⟩ := spec_imp_exists (bounded_out_edges_spec kg wf)
  have stRun := direct_copy_result (call := query.graph.KeyGraph.try_start QueryTable.directIds kg ()) start
  have outRun := direct_copy_result (call := query.graph.KeyGraph.try_out_edges
    (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanTypingSlot _) kg ()) rows
  simp only [stRun,outRun,uncurry,bind_ok]
  refine WorldEnded.stage p1 (b.start_set kg few h1 p1) (by rw [start,bind_ok])
    (by intros; simp only [uncurry,bind_ok,WorldId.from_err]) ?_
  intro mid history active pass
  simp only [uncurry,bind_ok]
  refine WorldEnded.stage pass (prune.out_edges kg wf (by omega) edges active pass)
    (by rw [rows,bind_ok]) (by intros; simp only [uncurry,bind_ok,WorldId.from_err]) ?_
  intro mid history active pass
  simp only [uncurry,bind_ok]
  have valid : OutsRep kg outs.slice.val := by simpa [alloc.vec.Vec.val] using houts
  have limits : RowsBounded kg outs.slice.val := by simpa [alloc.vec.Vec.val] using short
  obtain ⟨_,ixRun,dense,ordered,rfl,good,marked⟩ := spec_imp_exists
    (index_positions_spec kg (by omega) outs.slice valid)
  simp only [alloc.vec.Vec.deref_mut,lift,ixRun,uncurry,bind_ok]
  obtain ⟨⟨r,newrows,t⟩,call,xs,a,⟨active,passed,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
    spec_imp_exists (b.index_positions prune kg few edges outs.slice valid limits active pass)
  case inr =>
    change r = .Err reason at eq
    subst r
    simp only [call,uncurry,bind_ok,
      WorldId.from_err,spec_ok]
    exact WorldEnded.stopped pass a stop rfl
  rw [ixRun] at same
  cases ok_injective same
  simp only [call,uncurry,bind_ok]
  refine WorldEnded.after_writes a pass ?_
  obtain ⟨ys,fit,final,⟨dst,save,push,h2,p2⟩ | ⟨reason,save,stop⟩⟩ :=
    sets.write_bounded b.width active passed (v := alloc.vec.Vec.new IdSet) st (by simp; omega) room bytes
  case inr =>
    simp only [save,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped passed fit stop rfl
  simp only [save,Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok,spec_ok]
  exact WorldEnded.granted fit h2 p2 rfl

/-- For each new prefix, first build the reached set, then register its
position and store the set. Refusing that last write preserves both earlier stages. -/
theorem GraphHost.spell_descend (b : GraphHost host m live word entry pat edge bound)
    (cache : StrictHost host m live) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    (sets : SlotsAt IdSet host m live stride) (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (kg : query.graph.KeyGraph) (wf : GraphWf kg) (few : kg.nodes.val < bound)
    (outs : alloc.vec.Vec (alloc.vec.Vec Usize)) (ho : OutsRep kg outs.val)
    (dense : IdSet) (indexed : RowIndex kg outs.val (some dense))
    (steps : PathSteps) {heap : heap.Heap} {κ : Key} (way : WayRep heap κ steps.val) :
    ∀ n : Nat, ∀ (ix : paths.PathIndex) (keys : List (Usize × Usize))
      (v : alloc.vec.Vec IdSet) (k i : Usize), i.val = n → n ≤ steps.val.length →
      IxMap ix keys → keys.length + n ≤ bound → v.val.length + n ≤ bound →
      ∀ (fr : IdSet) (P : Nat → Prop), v.val[k.val]? = some fr → NodeSet kg fr P →
      ∀ {state : M} {prior : List Event}, live state prior → Passed m prior →
      query.graph.Spelling.try_at_loop (table.IndexBuffer.Blanket host)
        (paths.PathBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
        kg outs dense ix v state k steps i ⦃ r => WorldEnded m live prior id
          (do let (a,t,w,_) ← query.graph.Spelling.try_at_loop QueryTable.directIds
                Lemma_irEvalPathsPathBuffer (Lemma_irPlanTypingSlot _) kg outs dense ix v () k steps i
              ok (a,t,w)) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro ix keys v k i hi len index count size fr P get nodes state prior here paid
    unfold query.graph.Spelling.try_at_loop
    conv in (loop _ (ix,v,(),k,i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    have stop : ¬ i > 0#usize := by scalar_tac
    simp only [uncurry,query.graph.Spelling.try_at_loop.body,stop,↓reduceIte,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  | succ n ih =>
    intro ix keys v k i hi len index count size fr P get nodes state prior here paid
    unfold query.graph.Spelling.try_at_loop
    conv in (loop _ (ix,v,(),k,i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    have pos : i > 0#usize := by scalar_tac
    obtain ⟨j,sub,js⟩ := usize_sub_ok (x := i) (y := 1#usize) (by scalar_tac)
    have jn : j.val = n := by rw [js,hi]; simp
    obtain ⟨⟨p,q,s⟩,atStep⟩ : ∃ st, steps.val[j.val]? = some st :=
      ⟨_,List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨_,_,_,⟨seg,_,hs⟩,_,_⟩ := way.2 j.val _ atStep
    dsimp only at hs
    have rows : OutsRep kg outs.deref.val := by simpa [deref_val]
    have room := b.room
    simp only [uncurry,query.graph.Spelling.try_at_loop.body,pos,↓reduceIte,sub,bind_ok,
      vec_index_ok atStep,vec_index_ok get]
    have mark : RowIndex kg outs.deref.val (some dense) := by simpa [deref_val]
    obtain ⟨dst,direct,reached⟩ := spec_imp_exists
      (indexedFollow_spec wf (by omega) hs _ rows mark fr nodes)
    have run := direct_copy_result (call := query.graph.KeyGraph.try_follow
      QueryTable.directIds kg outs.deref (some dense) fr s ()) direct
    simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    obtain ⟨⟨r,t⟩,advance,xs,a,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
      spec_imp_exists (b.follow kg wf few _ rows mark fr nodes hs here paid)
    case inr =>
      change r = .Err reason at eq
      subst r
      simp only [advance,uncurry,bind_ok,WorldId.from_err,spec_ok]
      exact WorldEnded.stopped paid a stop rfl
    simp only [direct,bind_ok,ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,_⟩ := same
    simp only [advance,uncurry,bind_ok]
    refine WorldEnded.after_writes a paid ?_
    obtain ⟨new,pi,more,ins,index2,ml⟩ := graph_position index p v.len (by omega)
    obtain ⟨ys,space,u,⟨write,h2,p2⟩ | ⟨reason,other,write,stop⟩⟩ :=
      cache.graph_register cells h1 p1 index (by omega) ins
    case inr =>
      simp only [write,uncurry,bind_ok,WorldId.from_err,spec_ok]
      exact WorldEnded.stopped p1 space stop rfl
    simp only [write,Lemma_irEvalPathsPathBuffer.register,ins,uncurry,bind_ok]
    refine WorldEnded.after_writes space p1 ?_
    obtain ⟨zs,fit,z,⟨saved,store,push,h3,p3⟩ | ⟨reason,store,stop⟩⟩ :=
      sets.write_bounded b.width h2 p2 (v := v) dst (by omega) room bytes
    case inr =>
      simp only [store,uncurry,bind_ok,WorldId.from_err,spec_ok]
      exact WorldEnded.stopped p2 fit stop rfl
    simp only [store,Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok]
    refine WorldEnded.after_writes fit p2 ?_
    obtain ⟨w,save,wv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v dst (by omega))
    rw [push,ok.injEq] at save
    subst w
    exact ih pi more saved v.len j jn (by omega) index2 (by omega)
      (by rw [wv,List.length_append,List.length_singleton]; omega)
      dst _ (by simp [wv]) reached h3 p3

/-- On a cache hit the descent has no steps. On a miss, preserve the
ascent history through the descent and the final membership decision. -/
theorem GraphHost.spell (b : GraphHost host m live word entry pat edge bound)
    (cache : StrictHost host m live) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    (sets : SlotsAt IdSet host m live stride) (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    {nodes : List ir.program.Node} {heap : heap.Heap} (hw : WfHeap nodes heap)
    (kg : query.graph.KeyGraph) (wf : GraphWf kg) (few : kg.nodes.val < bound)
    {sp : query.graph.Spelling} {keys : List (Usize × Usize)} (rep : SpellRep heap kg sp keys)
    (path : Usize) {κ : Key} (hp : PathRep heap path.val κ)
    (space : heap.cells.val.length + κ.length ≤ bound)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior) :
    query.graph.Spelling.try_spells (table.IndexBuffer.Blanket host)
        (paths.PathBuffer.Blanket host) (plan.typing.Slot.Blanket _ host) sp heap path state ⦃ r =>
      WorldEnded m live prior id
        (do let (a,t,_) ← query.graph.Spelling.try_spells QueryTable.directIds
              Lemma_irEvalPathsPathBuffer (Lemma_irPlanTypingSlot _) sp heap path ()
            ok (a,t)) r ⦄ := by
  have room := b.room
  have graph := rep.graph
  subst kg
  obtain ⟨_,ordinary,answer,dst,rfl,_⟩ :=
    spec_imp_exists (spelling_spells_spec hw wf ⟨by omega,by omega⟩ rep path hp)
  rw [ordinary]
  unfold query.graph.Spelling.try_spells query.graph.Spelling.try_at at ordinary ⊢
  obtain ⟨⟨decision,u⟩,call,result⟩ := spec_imp_exists (ascend_spec
    (cachePaths cache prior bound) (state := state)
    ⟨[],.empty,by simpa using here,by simpa using paid⟩ hw
    (fun p => p ∈ keys.map (·.1)) (fun p v => (p,v) ∈ keys)
    (ix_get_map rep.ix) (List.mem_map.mpr ⟨_,rep.root,rfl⟩) path κ hp (by omega))
  cases decision with
  | Err reason =>
    obtain ⟨ys,bill,stop⟩ := result
    simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid (bill.layout le_rfl cells) stop rfl
  | Ok pair =>
    obtain ⟨x,steps⟩ := pair
    obtain ⟨⟨ys,bill,active,pass⟩,direct,way,unseen,p0,found,pre,_⟩ := result
    simp only [call,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at ordinary ⊢
    refine WorldEnded.after_writes (bill.layout le_rfl cells) paid ?_
    have length := rep.length_le
    have short := way.1
    dsimp only at short
    have used := rep.len
    obtain ⟨key,fr,_,get,atSet⟩ := rep.held _ found
    obtain ⟨⟨r,pi,v,last⟩,run,xs,a,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
      spec_imp_exists (b.spell_descend cache cells sets bytes sp.graph wf few sp.outs rep.outs sp.dense rep.indexed
        steps way steps.val.length sp.index keys sp.sets x steps.len (by simp) le_rfl rep.ix
        (by omega) (by omega) fr _ get atSet active pass)
    case inr =>
      change r = .Err reason at eq
      subst r
      simp only [run,uncurry,bind_ok,WorldId.from_err,spec_ok]
      exact WorldEnded.stopped pass a stop rfl
    obtain ⟨_,loopRun,pos,ix,sets1,more,rfl,_⟩ :=
      spec_imp_exists (at_loop_spec wf ⟨by omega,by omega⟩ steps way rep unseen found pre)
    simp only [loopRun,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl,rfl⟩ := same
    simp only [loopRun,run,uncurry,bind_ok] at ordinary ⊢
    obtain ⟨st,slot,tail⟩ := (bind_eq_ok ..).mp ordinary
    obtain ⟨decision,ending,result⟩ := (bind_eq_ok ..).mp tail
    simp only [slot,ending,bind_ok,spec_ok]
    simp only [ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq,and_true] at result
    obtain ⟨rfl,rfl⟩ := result
    exact WorldEnded.granted a h1 p1 rfl

end Lemma.Ir.Execution
