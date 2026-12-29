module
public import Proofs.Query.GraphPositionScan

@[expose] public section

open Aeneas Aeneas.Std Result WP ControlFlow Lemma.Proofs

namespace Lemma.Link.QueryGraph

open Lemma.Ir QueryTable HeapSpec eval.query.graph
open plan.occurrences.Direct.Insts

variable {g : eval.query.graph.KeyGraph} {i : Usize} {ids : List Nat}
  {outs : Slice (alloc.vec.Vec Usize)} {dense : eval.query.table.IdSet}

theorem row_mut {row : alloc.vec.Vec Usize} (get : outs.val[i.val]? = some row) :
    Slice.index_mut_usize outs i = ok (row,outs.set i) := by
  simp [Slice.index_mut_usize, Slice.index_usize, get]

theorem row_put_back {row : alloc.vec.Vec Usize} (get : outs.val[i.val]? = some row) :
    outs.set i row = outs := by
  apply Slice.ext
  rw [Slice.set_val_eq]
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp get
  exact List.set_getElem_self lt

theorem index_one_position (hroom : g.nodes.val + 2 ≤ Usize.max)
    (pre : RowsPrefix g outs.val ids i.val) (rep : IdSetRep dense ids)
    (more : i.val < outs.val.length) :
    eval.query.graph.KeyGraph.index_position_row directIds g outs i dense () ⦃ r =>
      ∃ next marks js, r = (.Ok (),next,marks,()) ∧
        IdSetRep marks js ∧ RowsPrefix g next.val js (i.val+1) ∧
        (RowsBounded g outs.val → RowsBounded g next.val) ⦄ := by
  obtain ⟨row,get⟩ : ∃ t, outs.val[i.val]? = some t := ⟨_,List.getElem?_eq_getElem more⟩
  have valid : ∀ e ∈ row.deref.val, e.val < g.edges.val.length := by
    rw [deref_val]
    intro e mem
    obtain ⟨ed,atEdge,_⟩ := (pre.outs.2 _ _ get e).mp mem
    exact (List.getElem?_eq_some_iff.mp atEdge).1
  unfold eval.query.graph.KeyGraph.index_position_row
  rw [slice_index_ok get,bind_ok]
  by_cases many : alloc.vec.Vec.len row > 1#usize
  case neg =>
    simp only [many,↓reduceIte,spec_ok]
    exact ⟨_,_,_,rfl,rep,pre.skip,id⟩
  obtain ⟨_,call,dst,rfl,good⟩ := spec_imp_exists (position_row_spec valid)
  simp only [many,↓reduceIte,call,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  by_cases empty : dst.val = []
  · simp [alloc.vec.Vec.is_empty,empty]
    exact ⟨_,rep,pre.skip⟩
  have len := pre.count rep.2.1
  have count := pre.outs.1
  have fresh : i.val ∉ ids := fun m => Nat.lt_irrefl _ (pre.prior _ m)
  obtain ⟨⟨added,marks⟩,ins,_,marked⟩ :=
    spec_imp_exists (idSet_insert_spec rep i (by omega))
  rw [ite_eq_right fresh] at marked
  obtain ⟨perm,positions⟩ := good.resolve_left empty
  rw [deref_val] at perm
  have nonempty : alloc.vec.Vec.is_empty dst = ok false := by simp [alloc.vec.Vec.is_empty,empty]
  simp only [nonempty,Bool.false_eq_true,↓reduceIte,row_mut get,row_put_back get,direct_insert_id,ins,uncurry,bind_ok,
    spec_ok]
  refine ⟨_,_,_,rfl,marked,?_⟩
  rw [Slice.set_val_eq]
  exact ⟨pre.write get perm positions,fun h => h.write get perm⟩

theorem index_positions_spec (kg : eval.query.graph.KeyGraph) (hroom : kg.nodes.val + 2 ≤ Usize.max)
    (rows : Slice (alloc.vec.Vec Usize)) (ho : OutsRep kg rows.val) :
    eval.query.graph.KeyGraph.index_positions directIds kg rows () ⦃ r =>
      ∃ marks dst, r = (.Ok marks,dst,()) ∧ OutsRep kg dst.val ∧ RowIndex kg dst.val (some marks) ⦄ := by
  obtain ⟨empty,new,rep⟩ := spec_imp_exists idSet_new_spec
  unfold eval.query.graph.KeyGraph.index_positions
  simp only [direct_new_ids,new,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  unfold eval.query.graph.KeyGraph.index_positions_loop
  apply loop.spec_decr_nat
    (measure := fun (s : Slice (alloc.vec.Vec Usize) × Unit × eval.query.table.IdSet × Usize) =>
      kg.nodes.val - s.2.2.2.val)
    (inv := fun s => ∃ js, IdSetRep s.2.2.1 js ∧ RowsPrefix kg s.1.val js s.2.2.2.val)
  · rintro ⟨o,⟨⟩,marks,n⟩ ⟨js,h,m⟩
    dsimp only at h m ⊢
    unfold eval.query.graph.KeyGraph.index_positions_loop.body
    by_cases more : n < Slice.len o
    · have lt : n.val < o.val.length := by simpa using more
      have count := m.outs.1
      obtain ⟨_,call,dst,updated,ks,rfl,wf,next,_⟩ :=
        spec_imp_exists (index_one_position hroom m h lt)
      obtain ⟨j,inc,jsucc⟩ := usize_add_ok (x := n) (y := 1#usize) (by scalar_tac)
      have jv : j.val = n.val + 1 := by simpa using jsucc
      simp only [more,↓reduceIte,call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        inc,spec_ok]
      exact ⟨⟨ks,wf,by rw [jv]; exact next⟩,by omega⟩
    · simp only [more,↓reduceIte,spec_ok]
      exact ⟨_,_,rfl,m.outs,js,h,m.indexed⟩
  · exact ⟨[],rep,ho,by simp [IndexedRows],by simp⟩

end Lemma.Link.QueryGraph
