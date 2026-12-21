module
public import Proofs.Plan.ReportsShared

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Ir.Execution Lemma.Proofs

namespace Lemma.Link

variable {rp : ir.program.Program} {ra : ir.annotations.Annotations} {A : Annotations}
  {v : plan.occurrences.DefinitionWalk} {D : Definition} {dl : Nat}

theorem DefinitionWalkRep.read (rep : DefinitionWalkRep rp ra A v (D,dl)) (i : Usize)
    {item : Option Nat × Expr × Ann} (atRoot : (D.rootsOf A dl)[i.val]? = some item) :
    ∃ occ, plan.occurrences.DefinitionWalk.at v i = ok occ ∧
      List.Forall₂ (OccurrenceRep rp ra) occ.val (Expr.occ item.2.2 item.2.1) := by
  let rs := D.rootsOf A dl
  change rs[i.val]? = some item at atRoot
  have inside : i.val < rs.length := (List.getElem?_eq_some_iff.mp atRoot).choose
  have ends : RootEnds rs (v.roots.val.map fun root => root.end.val) := rep.2
  have atEnd : ∀ j, j < rs.length → ∃ root, v.roots.val[j]? = some root ∧
      root.end.val = rootOffset rs (j+1) := by
    intro j hj
    have entry := ends.2 j hj
    rw [List.getElem?_map] at entry
    exact Option.map_eq_some_iff.mp entry
  obtain ⟨last,getLast,lastVal⟩ := atEnd i.val inside
  have before : ∃ start, (if i = 0#usize then ok (v,0#usize) else do
      let j ← i - 1#usize
      let r ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice plan.occurrences.Root) v.roots j
      ok (v,r.end)) = ok (v,start) ∧ start.val = rootOffset rs i.val := by
    split
    · rename_i h
      subst i
      exact ⟨_,rfl,by simp [rootOffset]⟩
    · rename_i h
      obtain ⟨j,sub,hj⟩ := HeapSpec.usize_sub_ok (x := i) (y := 1#usize) (by scalar_tac)
      have succ : j.val + 1 = i.val := by scalar_tac
      obtain ⟨prev,getPrev,valPrev⟩ := atEnd j.val (by omega)
      exact ⟨_,by rw [sub,bind_ok,HeapSpec.vec_index_ok getPrev,bind_ok],by rwa [succ] at valPrev⟩
  obtain ⟨start,getStart,startVal⟩ := before
  have rows : List.Forall₂ (OccurrenceRep rp ra) v.entries.val
      (rs.flatMap fun r => Expr.occ r.2.2 r.2.1) := by
    have rel := rep.1
    simp only [Definition.occs,Definition.roots,List.flatMap_map] at rel
    exact rel
  have fits : start ≤ last.end ∧ last.end ≤ v.entries.slice.length := by
    constructor
    · show start.val ≤ last.end.val
      rw [startVal,lastVal,rootOffset_next atRoot]
      omega
    · show last.end.val ≤ v.entries.val.length
      rw [lastVal,rows.length_eq]
      exact rootsOcc_take_length_le rs _
  unfold plan.occurrences.DefinitionWalk.at
  rw [getStart,bind_ok]
  simp only [uncurry,HeapSpec.vec_index_ok getLast,bind_ok]
  simp only [alloc.vec.Vec.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index,fits]
  refine ⟨_,rfl,?_⟩
  have selected := List.forall₂_take (last.end.val - start.val) (List.forall₂_drop start.val rows)
  rw [lastVal,startVal,rootOffset_slice atRoot] at selected
  simpa only [Slice.from_val,List.slice,lastVal,startVal,show v.entries.slice.val = v.entries.val from rfl] using selected

theorem DefinitionWalkRep.member (rep : DefinitionWalkRep rp ra A v (D,dl)) (i : Usize)
    {member : MemberDecl} (found : D.members[i.val]? = some member) :
    ∃ occ, plan.occurrences.DefinitionWalk.at v i = ok occ ∧
      List.Forall₂ (OccurrenceRep rp ra) occ.val (Expr.occ (A.member dl member.label) member.expr) := by
  apply rep.read i (item := (some member.label, member.expr, A.member dl member.label))
  rw [rootsOf_eq,List.getElem?_append_left]
  · simp [memberRoots,memberRootsL,found]
  · simpa [memberRoots,memberRootsL] using (List.getElem?_eq_some_iff.mp found).choose

private def rowStart (A : Annotations) (dl : Nat) (D : Definition) (t : Nat) :=
  D.members.length + ((D.tables.take t).flatMap (tableRoots A dl)).length

private theorem rowStart_get {t r : Nat} {T : Table} {R : UnitRow}
    (ht : D.tables[t]? = some T) (hr : T.rows[r]? = some R) :
    (D.rootsOf A dl)[rowStart A dl D t + r]? = some (none,R.size,A.size dl T.measure R.name) := by
  have split : D.tables = D.tables.take t ++ T :: D.tables.drop (t+1) := by
    obtain ⟨valid,eq⟩ := List.getElem?_eq_some_iff.mp ht
    conv => lhs; rw [← List.take_append_drop t D.tables,List.drop_eq_getElem_cons valid,eq]
  rw [rootsOf_eq]
  have first : (memberRoots A dl D).length = D.members.length := by simp [memberRoots,memberRootsL]
  unfold rowStart
  conv => lhs; arg 1; arg 2; rw [split,List.flatMap_append,List.flatMap_cons]
  rw [List.getElem?_append_right (by omega), first, Nat.add_assoc, Nat.add_sub_cancel_left,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left]
  · simp [tableRoots,hr]
  · rw [tableRoots_length]
    exact (List.getElem?_eq_some_iff.mp hr).choose

theorem DefinitionWalkRep.row (rep : DefinitionWalkRep rp ra A v (D,dl)) {rd : ir.program.Definition}
    (defRep : DefRep rp.exprs.nodes.val rd D) (t r : Usize) {T : Table} {R : UnitRow}
    (ht : D.tables[t.val]? = some T) (hr : T.rows[r.val]? = some R) :
    ∃ occ, plan.occurrences.DefinitionWalk.row v rd t r = ok occ ∧
      List.Forall₂ (OccurrenceRep rp ra) occ.val (Expr.occ (A.size dl T.measure R.name) R.size) := by
  have entry := rowStart_get (A := A) (dl := dl) ht hr
  have within := (List.getElem?_eq_some_iff.mp entry).choose
  have limit := rep.2.1
  simp only [List.length_map] at limit
  have bound : rowStart A dl D t.val + r.val < Usize.max := by
    have := v.roots.property
    omega
  have tableBound := (List.getElem?_eq_some_iff.mp ht).choose
  have loop : plan.occurrences.DefinitionWalk.row_loop rd.tables t (alloc.vec.Vec.len rd.members)
      0#usize ⦃ i => i.val = rowStart A dl D t.val ⦄ := by
    unfold plan.occurrences.DefinitionWalk.row_loop plan.occurrences.DefinitionWalk.row_loop.body
    apply loop.spec_decr_nat
      (measure := fun (q : Usize × Usize) => t.val - q.2.val)
      (inv := fun q => q.2.val ≤ t.val ∧ q.1.val = rowStart A dl D q.2.val)
    · rintro ⟨idx,j⟩ ⟨hj,hi⟩
      simp only at hj hi ⊢
      split
      · rename_i lt
        have before : j.val < t.val := lt
        have get := List.getElem?_eq_getElem (by omega : j.val < D.tables.length)
        obtain ⟨raw,hraw,hrel⟩ := PremTable_of_rep defRep get
        rw [HeapSpec.vec_index_ok hraw,bind_ok]
        have next : rowStart A dl D (j.val+1) = idx.val + raw.rows.val.length := by
          rw [hi,hrel.2.length_eq]
          unfold rowStart
          rw [List.take_add_one,get,List.flatMap_append]
          simp [tableRoots_length,Nat.add_assoc]
        have le : rowStart A dl D (j.val+1) ≤ rowStart A dl D t.val := by
          have smaller := flatMap_take_len A dl (D.tables.take t.val) (j.val+1)
          rw [List.take_take,Nat.min_eq_left before] at smaller
          exact Nat.add_le_add_left smaller _
        step as ⟨index,hindex⟩
        step as ⟨cursor,hcursor⟩
        exact ⟨by omega,by rw [hcursor,next]; scalar_tac,by omega⟩
      · rename_i stop
        have same : j.val = t.val := by scalar_tac
        simpa [same] using hi
    · simp [rowStart,defRep.1.length_eq]
  obtain ⟨i,call,eq⟩ := spec_imp_exists loop
  obtain ⟨j,inc,jval⟩ := HeapSpec.usize_add_ok (x := i) (y := r) (by omega)
  unfold plan.occurrences.DefinitionWalk.row
  simp only [call,bind_ok,inc]
  apply rep.read j (item := (none,R.size,A.size dl T.measure R.name))
  rwa [show j.val = rowStart A dl D t.val + r.val by omega]

theorem definitionWalk_at {P : Program} {sh : plan.Shared} {d : Usize}
    (walks : List.Forall₂ (CheckedWalkRep rp ra A) sh.occs.val P.definitions.zipIdx)
    (hd : NatRep d dl) (hD : P.definitions[dl]? = some D) :
    ∃ walk, sh.occs.val[d.val]? = some walk ∧ DefinitionWalkRep rp ra A walk.walk (D,dl) := by
  have item : P.definitions.zipIdx[dl]? = some (D,dl) :=
    by
      obtain ⟨valid,eq⟩ := List.getElem?_eq_some_iff.mp hD
      rw [List.getElem?_eq_getElem (by simpa using valid),List.getElem_zipIdx,eq]
      simp
  rw [hd.1]
  obtain ⟨walk,get,rep⟩ := forall₂_getElem?' walks item
  exact ⟨walk,get,rep.1⟩

end Lemma.Link
