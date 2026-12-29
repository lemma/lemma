module
public import Proofs.Query.GraphOutHost

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval QueryGraph HeapSpec QueryTable
open query.table

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry pat edge : Usize} {bound : Nat}

/-- A row of outgoing edges can visit the same target more than once.
The accumulated set stays bounded by the graph's nodes. -/
theorem GraphHost.follow_row (b : GraphHost host m live word entry pat edge bound)
    (g : query.graph.KeyGraph) (wf : GraphWf g) (few : g.nodes.val < bound)
    (es : alloc.vec.Vec Usize) (valid : ∀ e ∈ es.val, e.val < g.edges.val.length)
    {s : heap.Seg} {sx : Segment} (hs : SegRep s sx) :
    ∀ k : Nat, ∀ (next : IdSet) (P : Nat → Prop) (i : Usize),
      i.val + k = es.val.length → NodeSet g next P →
      ∀ {state : M} {prior : List Event}, live state prior → Passed m prior →
      query.graph.KeyGraph.try_follow_row_loop (table.IndexBuffer.Blanket host)
        g es.deref s next state i ⦃ r => WorldEnded m live prior id
          (do let (a,t,_) ← query.graph.KeyGraph.try_follow_row_loop QueryTable.directIds
                g es.deref s next () i
              ok (a,t)) r ⦄ := by
  intro k
  induction k with
  | zero =>
    intro next P i len rep state prior here paid
    have done : ¬ i < Slice.len es.deref := by simpa [deref_val] using Nat.not_lt_of_ge (le_of_eq len.symm)
    unfold query.graph.KeyGraph.try_follow_row_loop
    conv in (loop _ (next,(),i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    simp only [query.graph.KeyGraph.try_follow_row_loop.body,done,↓reduceIte,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  | succ k ih =>
    intro next P i len rep state prior here paid
    have lt : i.val < es.val.length := by omega
    have more : i < Slice.len es.deref := by simpa [deref_val] using lt
    obtain ⟨e,get⟩ : ∃ t, es.val[i.val]? = some t := ⟨_,List.getElem?_eq_getElem lt⟩
    have pos := valid e (List.mem_of_getElem? get)
    obtain ⟨⟨x,p,y⟩,atEdge⟩ : ∃ t, g.edges.val[e.val]? = some t := ⟨_,List.getElem?_eq_getElem pos⟩
    have hy : y.val < g.nodes.val := (wf.1 _ (List.mem_of_getElem? atEdge)).2
    obtain ⟨yes,test,_⟩ := spec_imp_exists (seg_spells_spec p hs)
    obtain ⟨j,inc,js⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have jv : j.val = i.val + 1 := by simpa using js
    unfold query.graph.KeyGraph.try_follow_row_loop
    conv in (loop _ (next,(),i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    simp only [query.graph.KeyGraph.try_follow_row_loop.body,more,↓reduceIte,
      slice_index_ok (show es.deref.val[i.val]? = some e by simpa [deref_val]),
      vec_index_ok atEdge,bind_ok,uncurry,test,inc]
    cases yes
    · simp only [Bool.false_eq_true,↓reduceIte,bind_ok]
      exact ih next P j (by omega) rep here paid
    · simp only [↓reduceIte]
      have room := b.room
      have ⟨xs,ids,bounded,_⟩ := rep
      have count := nodes_length_le ids.2.1 bounded
      obtain ⟨writes,fit,t,⟨added,dst,run,h1,p1,direct⟩ | ⟨reason,dst,run,stop⟩⟩ :=
        b.merge.decision_insert b.width here paid ids (bound := bound) (by omega) (by omega) y
      case inr =>
        simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
          WorldId.from_err,spec_ok]
        exact WorldEnded.stopped paid (fit.layout b.cells b.start) stop rfl
      obtain ⟨res,ins,validDst⟩ := spec_imp_exists (nodeSet_insert rep y hy (by omega))
      rw [direct,ok.injEq] at ins
      subst res
      simp only [run,direct_insert_id,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      refine WorldEnded.after_writes (fit.layout b.cells b.start) paid ?_
      exact ih dst _ j (by omega) validDst h1 p1

theorem GraphHost.follow_rows (b : GraphHost host m live word entry pat edge bound)
    (g : query.graph.KeyGraph) (wf : GraphWf g) (few : g.nodes.val < bound)
    (outs : Slice (alloc.vec.Vec Usize)) (ho : OutsRep g outs.val)
    {dense : Option IdSet} (indexed : RowIndex g outs.val dense)
    (fr : IdSet) {F : Nat → Prop} (fromSet : NodeSet g fr F)
    {s : heap.Seg} {sx : Segment} (hs : SegRep s sx) :
    ∀ k : Nat, ∀ (next : IdSet) (P : Nat → Prop) (i : Usize),
      i.val + k = fr.items.val.length → NodeSet g next P →
      ∀ {state : M} {prior : List Event}, live state prior → Passed m prior →
      query.graph.KeyGraph.try_follow_loop (table.IndexBuffer.Blanket host)
        g outs dense fr s state next i ⦃ r => WorldEnded m live prior id
          (query.graph.KeyGraph.try_follow_loop QueryTable.directIds g outs dense fr s () next i)
          (r.1,(),r.2) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro next P i len rep state prior here paid
    have done : ¬ i < alloc.vec.Vec.len fr.items := by simpa using Nat.not_lt_of_ge (le_of_eq len.symm)
    unfold query.graph.KeyGraph.try_follow_loop
    conv in (loop _ ((),next,i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    simp only [query.graph.KeyGraph.try_follow_loop.body,done,↓reduceIte,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  | succ k ih =>
    intro next P i len rep state prior here paid
    have lt : i.val < fr.items.val.length := by omega
    have more : i < alloc.vec.Vec.len fr.items := by simpa using lt
    obtain ⟨x,get⟩ : ∃ t, fr.items.val[i.val]? = some t := ⟨_,List.getElem?_eq_getElem lt⟩
    have hx : x.val < g.nodes.val := by
      obtain ⟨ys,ids,small,_⟩ := fromSet
      apply small
      rw [← ids.1]
      exact List.mem_map.mpr ⟨x,List.mem_of_getElem? get,rfl⟩
    obtain ⟨es,row⟩ : ∃ t, outs.val[x.val]? = some t :=
      ⟨_,List.getElem?_eq_getElem (by rw [ho.1]; exact hx)⟩
    have valid : ∀ e ∈ es.val, e.val < g.edges.val.length := by
      intro e he
      obtain ⟨_,atEdge,_⟩ := (ho.2 _ _ row e).mp he
      exact (List.getElem?_eq_some_iff.mp atEdge).1
    obtain ⟨selected,choose,candidates⟩ := candidates_spec indexed row hs
    have allowed := fun e (he : e ∈ selected.val) => valid e (candidates.subset he)
    obtain ⟨j,inc,js⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have jv : j.val = i.val + 1 := by simpa using js
    unfold query.graph.KeyGraph.try_follow_loop
    conv in (loop _ ((),next,i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    simp only [query.graph.KeyGraph.try_follow_loop.body,more,↓reduceIte,
      vec_index_ok get,slice_index_ok row,choose,bind_ok,inc,query.graph.KeyGraph.try_follow_row]
    obtain ⟨⟨r,dst,t⟩,run,xs,a,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
      spec_imp_exists (b.follow_row g wf few selected allowed hs selected.val.length next P 0#usize
        (by simp) rep here paid)
    case inr =>
      change r = .Err reason at eq
      subst r
      simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err,spec_ok]
      exact WorldEnded.stopped paid a stop rfl
    have room := b.room
    obtain ⟨_,direct,out,rfl,good⟩ :=
      spec_imp_exists (follow_inner_spec wf (by omega) hs selected allowed rep 0#usize (by simp))
    simp only [direct,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl⟩ := same
    simp only [run,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    refine WorldEnded.after_writes a paid ?_
    exact ih out _ j (by omega) good h1 p1

theorem GraphHost.follow (b : GraphHost host m live word entry pat edge bound)
    (g : query.graph.KeyGraph) (wf : GraphWf g) (few : g.nodes.val < bound)
    (outs : Slice (alloc.vec.Vec Usize)) (ho : OutsRep g outs.val)
    {dense : Option IdSet} (indexed : RowIndex g outs.val dense)
    (fr : IdSet) {F : Nat → Prop} (fromSet : NodeSet g fr F)
    {s : heap.Seg} {sx : Segment} (hs : SegRep s sx)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior) :
    query.graph.KeyGraph.try_follow (table.IndexBuffer.Blanket host) g outs dense fr s state ⦃ r =>
      WorldEnded m live prior id
        (do let ans ← indexedFollow g outs dense fr s; ok (.Ok ans,())) (r.1,(),r.2) ⦄ := by
  have room := b.room
  have fits := (MergeWrites.empty (bound := bound)).layout b.cells b.start
  obtain ⟨t,⟨next,run,active,pass,direct⟩ | ⟨reason,run,stop⟩⟩ :=
    b.merge.empty_decision b.width here paid
  case inr =>
    simp only [query.graph.KeyGraph.try_follow,run,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid fits stop rfl
  obtain ⟨init,empty,rep⟩ := spec_imp_exists idSet_new_spec
  rw [direct,ok.injEq] at empty
  subst init
  have vacant : NodeSet g next (fun _ => False) :=
    ⟨[],rep,by simp,by simp⟩
  obtain ⟨_,steps,dst,rfl,_⟩ :=
    spec_imp_exists (follow_outer_spec wf (by omega) hs outs ho indexed fr fromSet vacant 0#usize (by simp))
  unfold indexedFollow query.graph.KeyGraph.try_follow
  simp only [QueryTable.directIds] at steps
  simp only [run,direct_new_ids,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    steps,plan.types.copied]
  refine WorldEnded.after_writes fits paid ?_
  refine spec_mono (b.follow_rows g wf few outs ho indexed fr fromSet hs fr.items.val.length
    next _ 0#usize (by simp) vacant active pass) ?_
  intro r done
  simpa only [QueryTable.directIds,steps] using done

theorem GraphHost.start_set (b : GraphHost host m live word entry pat edge bound)
    (g : query.graph.KeyGraph) (few : g.nodes.val < bound)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior) :
    query.graph.KeyGraph.try_start (table.IndexBuffer.Blanket host) g state ⦃ r =>
      WorldEnded m live prior id
        (do let ans ← query.graph.KeyGraph.start g; ok (.Ok ans,())) (r.1,(),r.2) ⦄ := by
  have room := b.room
  have fits := (MergeWrites.empty (bound := bound)).layout b.cells b.start
  obtain ⟨t,⟨next,run,active,pass,direct⟩ | ⟨reason,run,stop⟩⟩ :=
    b.merge.empty_decision b.width here paid
  case inr =>
    simp only [query.graph.KeyGraph.try_start,run,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid fits stop rfl
  unfold query.graph.KeyGraph.start query.graph.KeyGraph.try_start
  simp only [run,direct_new_ids,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.after_writes fits paid ?_
  by_cases pos : g.nodes > 0#usize
  · obtain ⟨init,empty,rep⟩ := spec_imp_exists idSet_new_spec
    rw [direct,ok.injEq] at empty
    subst init
    obtain ⟨xs,a,u,⟨added,dst,insert,h1,p1,ordinary⟩ | ⟨reason,dst,insert,stop⟩⟩ :=
      b.merge.decision_insert b.width active pass rep (bound := bound) (by simp; omega)
        (by simp; omega) 0#usize
    · simp only [pos,↓reduceIte,insert,direct_insert_id,ordinary,uncurry,bind_ok,plan.types.copied,spec_ok]
      exact WorldEnded.granted (a.layout b.cells b.start) h1 p1 rfl
    · simp only [pos,↓reduceIte,insert,uncurry,bind_ok,WorldId.from_err,spec_ok]
      exact WorldEnded.stopped pass (a.layout b.cells b.start) stop rfl
  · simp only [pos,↓reduceIte,uncurry,bind_ok,plan.types.copied,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using active) (by simpa using pass) rfl

end Lemma.Ir.Execution
