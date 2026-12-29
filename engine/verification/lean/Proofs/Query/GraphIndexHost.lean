module
public import Proofs.Query.GraphPositionHost
public import Proofs.Query.GraphIndexBuild
public import Proofs.Query.GraphWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval QueryGraph HeapSpec QueryTable
open query.table
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry pat edge header flag index out : Usize} {bound : Nat}

theorem GraphHost.index_position (b : GraphHost host m live word entry pat edge bound)
    (prune : PruneHost host m live header flag word index out bound)
    (g : query.graph.KeyGraph) (few : g.nodes.val < bound) (edges : g.edges.val.length ≤ bound)
    (outs : Slice (alloc.vec.Vec Usize)) (i : Usize) (dense : IdSet) {ids : List Nat}
    (pre : RowsPrefix g outs.val ids i.val) (rep : IdSetRep dense ids)
    (short : RowsBounded g outs.val) (more : i.val < outs.val.length)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior) :
    query.graph.KeyGraph.index_position_row (table.IndexBuffer.Blanket host)
        g outs i dense state ⦃ r => WorldEnded m live prior id
          (query.graph.KeyGraph.index_position_row QueryTable.directIds g outs i dense ())
          (r.1,(r.2.1,r.2.2.1,()),r.2.2.2) ⦄ := by
  obtain ⟨row,get⟩ : ∃ t, outs.val[i.val]? = some t := ⟨_,List.getElem?_eq_getElem more⟩
  have valid : ∀ e ∈ row.deref.val, e.val < g.edges.val.length := by
    rw [deref_val]
    intro e mem
    obtain ⟨ed,atEdge,_⟩ := (pre.outs.2 _ _ get e).mp mem
    exact (List.getElem?_eq_some_iff.mp atEdge).1
  unfold query.graph.KeyGraph.index_position_row
  simp only [slice_index_ok get,bind_ok]
  by_cases many : alloc.vec.Vec.len row > 1#usize
  case neg =>
    simp only [many,↓reduceIte,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  have small : row.deref.val.length ≤ bound := by
    rw [deref_val]
    exact (short _ _ get).trans edges
  obtain ⟨⟨r,t⟩,call,xs,a,⟨active,pass,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
    spec_imp_exists (prune.position_slots g row.deref small valid row.deref.val.length
      (alloc.vec.Vec.new _) (by simp) rfl here paid)
  case inr =>
    change r = .Err reason at eq
    subst r
    simp only [many,↓reduceIte,query.graph.KeyGraph.position_row,
      call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid a stop rfl
  obtain ⟨_,direct,sorted,rfl,good⟩ := spec_imp_exists (position_row_spec valid)
  unfold query.graph.KeyGraph.position_row at direct
  rw [direct] at same
  cases ok_injective same
  simp only [many,↓reduceIte,query.graph.KeyGraph.position_row,
    call,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.after_writes a paid ?_
  by_cases empty : sorted.val = []
  · simp [alloc.vec.Vec.is_empty,empty]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  have room := b.room
  have len := pre.count rep.2.1
  have count := pre.outs.1
  have nonempty : alloc.vec.Vec.is_empty sorted = ok false := by simp [alloc.vec.Vec.is_empty,empty]
  obtain ⟨writes,fit,u,⟨added,marks,run,h1,p1,ins⟩ | ⟨reason,marks,run,stop⟩⟩ :=
    b.merge.decision_insert b.width active pass rep (bound := bound) (by omega) (by omega) i
  · simp only [nonempty,Bool.false_eq_true,↓reduceIte,row_mut get,row_put_back get,run,direct_insert_id,ins,uncurry,bind_ok,
      spec_ok]
    exact WorldEnded.granted (fit.layout b.cells b.start) h1 p1 rfl
  · simp only [nonempty,Bool.false_eq_true,↓reduceIte,row_mut get,row_put_back get,run,uncurry,bind_ok,
      WorldId.from_err,spec_ok]
    exact WorldEnded.stopped pass (fit.layout b.cells b.start) stop rfl

theorem GraphHost.index_rows (b : GraphHost host m live word entry pat edge bound)
    (prune : PruneHost host m live header flag word index out bound)
    (g : query.graph.KeyGraph) (few : g.nodes.val < bound) (edges : g.edges.val.length ≤ bound) :
    ∀ k : Nat, ∀ (outs : Slice (alloc.vec.Vec Usize)) (i : Usize) (dense : IdSet) {ids : List Nat},
    i.val + k = g.nodes.val → RowsPrefix g outs.val ids i.val → IdSetRep dense ids →
    RowsBounded g outs.val →
    ∀ {state : M} {prior : List Event}, live state prior → Passed m prior →
    query.graph.KeyGraph.index_positions_loop (table.IndexBuffer.Blanket host)
        g outs state dense i ⦃ r => WorldEnded m live prior id
          (query.graph.KeyGraph.index_positions_loop QueryTable.directIds g outs () dense i)
          (r.1,(r.2.1,()),r.2.2) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro rows i dense ids len pre rep short state prior here paid
    have size := pre.outs.1
    have done : ¬ i < Slice.len rows := by simpa using show ¬ i.val < rows.val.length by omega
    unfold query.graph.KeyGraph.index_positions_loop
    conv in (loop _ (rows,(),dense,i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    simp only [query.graph.KeyGraph.index_positions_loop.body,done,↓reduceIte,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  | succ k ih =>
    intro rows i dense ids len pre rep short state prior here paid
    have room := b.room
    have size := pre.outs.1
    have lt : i.val < rows.val.length := by omega
    have more : i < Slice.len rows := by simpa using lt
    unfold query.graph.KeyGraph.index_positions_loop
    conv in (loop _ (rows,(),dense,i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    simp only [query.graph.KeyGraph.index_positions_loop.body,more,↓reduceIte]
    obtain ⟨⟨r,o,s,t⟩,call,xs,a,⟨active,pass,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
      spec_imp_exists (b.index_position prune g few edges rows i dense pre rep short lt here paid)
    case inr =>
      change r = .Err reason at eq
      subst r
      simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err,spec_ok]
      exact WorldEnded.stopped paid a stop rfl
    obtain ⟨_,direct,dst,marks,js,rfl,wf,next,kept⟩ :=
      spec_imp_exists (index_one_position (by omega) pre rep lt)
    simp only [direct,ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl,rfl,-⟩ := same
    obtain ⟨j,inc,jsucc⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have jv : j.val = i.val + 1 := by simpa using jsucc
    simp only [call,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,inc]
    refine WorldEnded.after_writes a paid ?_
    exact ih _ j _ (by omega) (by rw [jv]; exact next) wf (kept short) active pass

theorem GraphHost.index_positions (b : GraphHost host m live word entry pat edge bound)
    (prune : PruneHost host m live header flag word index out bound)
    (g : query.graph.KeyGraph) (few : g.nodes.val < bound) (edges : g.edges.val.length ≤ bound)
    (rows : Slice (alloc.vec.Vec Usize)) (valid : OutsRep g rows.val) (short : RowsBounded g rows.val)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior) :
    query.graph.KeyGraph.index_positions (table.IndexBuffer.Blanket host) g rows state ⦃ r =>
      WorldEnded m live prior id
        (query.graph.KeyGraph.index_positions QueryTable.directIds g rows ()) (r.1,(r.2.1,()),r.2.2) ⦄ := by
  have fits := (MergeWrites.empty (bound := bound)).layout b.cells b.start
  obtain ⟨t,⟨next,run,active,pass,direct⟩ | ⟨reason,run,stop⟩⟩ :=
    b.merge.empty_decision b.width here paid
  case inr =>
    simp only [query.graph.KeyGraph.index_positions,run,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid fits stop rfl
  obtain ⟨init,empty,rep⟩ := spec_imp_exists idSet_new_spec
  rw [direct,ok.injEq] at empty
  subst init
  unfold query.graph.KeyGraph.index_positions
  simp only [run,direct_new_ids,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.after_writes fits paid ?_
  exact b.index_rows prune g few edges g.nodes.val rows 0#usize next (by simp)
    ⟨valid,by simp [IndexedRows],by simp⟩ rep short active pass

end Lemma.Ir.Execution
