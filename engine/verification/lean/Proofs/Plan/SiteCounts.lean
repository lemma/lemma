module
public import Proofs.Steps.Replay

@[expose] public section

open Aeneas Aeneas.Std Result WP ControlFlow Lemma.Proofs

namespace Lemma.Link.RoomUnit
open HeapSpec eval.query.graph
abbrev EdgeTable := alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))
abbrev SiteCounts := alloc.vec.Vec Usize

def CountsRows (c : SiteCounts) (r : EdgeTable) : Prop :=
  (c.val.map fun n => n.val) = (r.val.map fun v => v.val.length)

private theorem push_count {c : SiteCounts} {r r' : EdgeTable} (same : CountsRows c r)
    (d : Usize) (edge : eval.heap.Seg × Usize)
    (pushed : (do
      let (v, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) r d
      let w ← v.push edge
      ok (back w)) = ok r') :
    ∃ c', (do
      let (n, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) c d
      let k ← n + 1#usize
      ok (back k)) = ok c' ∧ CountsRows c' r' := by
  obtain ⟨⟨v,back⟩,atRow,rest⟩ := (bind_eq_ok ..).mp pushed
  obtain ⟨w,added,last⟩ := (bind_eq_ok ..).mp rest
  have values := Replay.vec_push_ok_val added
  have room := w.property
  rw [values,List.length_append,List.length_singleton] at room
  have get : r.val[d.val]? = some v := by
    rw [alloc.vec.Vec.index_mut_slice_index] at atRow
    simp only [alloc.vec.Vec.index_mut_usize] at atRow
    obtain ⟨x,idx,eq⟩ := (bind_eq_ok ..).mp atRow
    cases ok_injective eq
    exact (vec_index_usize_eq_ok_iff ..).mp idx
  rw [vec_index_mut_ok get] at atRow
  cases ok_injective atRow
  cases ok_injective last
  unfold CountsRows at same
  have h := congrArg (fun a => a[d.val]?) same
  simp only [List.getElem?_map,get,Option.map_some] at h
  obtain ⟨n,sel,len⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨k,inc,eq⟩ := usize_add_ok (x := n) (y := 1#usize) (by scalar_tac)
  refine ⟨c.set d k,by simp [vec_index_mut_ok sel,inc],?_⟩
  simp only [CountsRows,alloc.vec.Vec.set_val_eq,List.map_set,same,values,List.length_append,
    List.length_singleton,eq,len]
  rfl

private abbrev Scan (T : Type) := T × Usize → Result (ControlFlow (T × Usize) T)

private theorem count_scan (fill : Scan EdgeTable) (count : Scan SiteCounts)
    {r final : EdgeTable} {c : SiteCounts} {i : Usize} (same : CountsRows c r)
    (run : loop fill (r,i) = ok final)
    (body : ∀ r c i action, CountsRows c r → fill (r,i) = ok action →
      match action with
      | .done rows => ∃ out, count (c,i) = ok (.done out) ∧ CountsRows out rows
      | .cont (rows,j) => ∃ out, count (c,i) = ok (.cont (out,j)) ∧ CountsRows out rows ∧ i.val < j.val) :
    ∃ out, loop count (c,i) = ok out ∧ CountsRows out final := by
  apply spec_imp_exists
  apply loop.spec_decr_nat (measure := fun (q : SiteCounts × Usize) => Usize.max - q.2.val)
    (inv := fun q => ∃ rows, CountsRows q.1 rows ∧ loop fill (rows,q.2) = ok final)
  · rintro ⟨cs,k⟩ ⟨rs,rel,more⟩
    dsimp only at rel more ⊢
    rw [loop.eq_def] at more
    obtain ⟨act,stepFill,tail⟩ := (bind_eq_ok ..).mp more
    have sim := body rs cs k act rel stepFill
    cases act with
    | done rows =>
      obtain ⟨v,hv,m⟩ := sim
      cases ok_injective tail
      rw [hv,spec_ok]
      exact m
    | cont q =>
      obtain ⟨rows,j⟩ := q
      obtain ⟨v,hv,m,lt⟩ := sim
      rw [hv,spec_ok]
      exact ⟨⟨rows,m,tail⟩,by dsimp only; scalar_tac⟩
  · exact ⟨r,same,run⟩

private theorem member_counts (ctx : eval.context.Ctx) (d : Usize)
    {r final : EdgeTable} {c : SiteCounts} (same : CountsRows c r)
    (run : fill_site_edges_loop1_loop0 ctx.program.exprs ctx.program.definitions
      ctx.program.measures ctx.program.root ctx.annotations ctx.tables.members
      ctx.tables.measure_tables ctx.tables.unit_rows ctx.tables.size_of
      ctx.tables.application_of.entries ctx.tables.application_of.slots ctx.tables.applications
      ctx.tables.member_anns ctx.tables.unit_ranks ctx.request r d 0#usize = ok final) :
    ∃ out, site_counts_loop1_loop0 ctx.program.exprs ctx.program.definitions
      ctx.program.measures ctx.program.root ctx.annotations ctx.tables.members
      ctx.tables.measure_tables ctx.tables.unit_rows ctx.tables.size_of
      ctx.tables.application_of.entries ctx.tables.application_of.slots ctx.tables.applications
      ctx.tables.member_anns ctx.tables.unit_ranks ctx.request c d 0#usize = ok out ∧
      CountsRows out final := by
  unfold fill_site_edges_loop1_loop0 at run
  unfold site_counts_loop1_loop0
  refine count_scan _ _ same run ?_
  intro rows counts i action rel step
  simp only [fill_site_edges_loop1_loop0.body,site_counts_loop1_loop0.body] at step ⊢
  obtain ⟨defn,read,rest⟩ := (bind_eq_ok ..).mp step
  rw [read,bind_ok]
  split at rest
  next h =>
    rw [ite_eq_left h]
    obtain ⟨opt,edge,later⟩ := (bind_eq_ok ..).mp rest
    rw [edge,bind_ok]
    obtain ⟨next,append,tail⟩ := (bind_eq_ok ..).mp later
    obtain ⟨j,inc,eq⟩ := (bind_eq_ok ..).mp tail
    have hl : j.val = i.val + 1 := (usize_add_eq_ok.mp inc).2
    cases ok_injective eq
    cases opt with
    | none =>
      cases ok_injective append
      exact ⟨counts,by simp [core.option.Option.is_some,inc],rel,by omega⟩
    | some e =>
      obtain ⟨out,hout,agree⟩ := push_count rel d e append
      refine ⟨out,?_,agree,by omega⟩
      simp only [core.option.Option.is_some,Option.isSome_some,↓reduceIte,hout,bind_ok,inc]
  next h =>
    cases ok_injective rest
    exact ⟨counts,by rw [ite_eq_right h],rel⟩

/-- The counting pass follows the same successful lookups and row insertions
as the graph builder. No well-formedness of a particular target is assumed. -/
theorem site_counts_exact (ctx : eval.context.Ctx) {r final : EdgeTable}
    {c : SiteCounts} (same : CountsRows c r)
    (run : fill_site_edges ctx r = ok final) :
    ∃ out, site_counts ctx c = ok out ∧ CountsRows out final := by
  unfold fill_site_edges fill_site_edges_loop0 fill_site_edges_loop1 at run
  obtain ⟨mid,applications,members⟩ := (bind_eq_ok ..).mp run
  have first : ∃ cs, site_counts_loop0 ctx.program.exprs ctx.program.definitions
      ctx.program.measures ctx.program.root ctx.annotations ctx.tables.members
      ctx.tables.measure_tables ctx.tables.unit_rows ctx.tables.size_of
      ctx.tables.application_of.entries ctx.tables.application_of.slots ctx.tables.applications
      ctx.tables.member_anns ctx.tables.unit_ranks ctx.request c (alloc.vec.Vec.len ctx.program.definitions)
      ctx.tables.application_of.entries 0#usize = ok cs ∧ CountsRows cs mid := by
    unfold site_counts_loop0
    refine count_scan _ _ same applications ?_
    intro rows counts i action rel step
    simp only [fill_site_edges_loop0.body,site_counts_loop0.body] at step ⊢
    split at step
    next h =>
      rw [ite_eq_left h]
      obtain ⟨key,read,rest⟩ := (bind_eq_ok ..).mp step
      rw [read,bind_ok]
      obtain ⟨next,add,tail⟩ := (bind_eq_ok ..).mp rest
      obtain ⟨j,inc,eq⟩ := (bind_eq_ok ..).mp tail
      have hl : j.val = i.val + 1 := (usize_add_eq_ok.mp inc).2
      cases ok_injective eq
      rcases hkey : key.key with ⟨kd,kn,kc⟩
      simp only [hkey,uncurry_apply_pair] at add ⊢
      split at add
      next hd =>
        rw [ite_eq_left hd]
        obtain ⟨opt,lookup,append⟩ := (bind_eq_ok ..).mp add
        rw [lookup,bind_ok]
        cases opt with
        | none =>
          cases ok_injective append
          exact ⟨counts,by simp [core.option.Option.is_some,inc],rel,by omega⟩
        | some target =>
          obtain ⟨out,hout,agree⟩ := push_count rel kd
            (.Application kn,target) append
          refine ⟨out,?_,agree,by omega⟩
          simp only [core.option.Option.is_some,Option.isSome_some,↓reduceIte,hout,bind_ok,inc]
      next hd =>
        cases ok_injective add
        exact ⟨counts,by simp [hd,inc],rel,by omega⟩
    next h =>
      cases ok_injective step
      exact ⟨counts,by rw [ite_eq_right h],rel⟩
  obtain ⟨cs,applied,mapped⟩ := first
  rw [site_counts,applied,bind_ok]
  unfold site_counts_loop1
  refine count_scan _ _ mapped members ?_
  intro rows counts i action rel step
  simp only [fill_site_edges_loop1.body,site_counts_loop1.body] at step ⊢
  split at step
  next h =>
    obtain ⟨next,add,tail⟩ := (bind_eq_ok ..).mp step
    obtain ⟨j,inc,eq⟩ := (bind_eq_ok ..).mp tail
    have hl : j.val = i.val + 1 := (usize_add_eq_ok.mp inc).2
    cases ok_injective eq
    obtain ⟨out,hout,agree⟩ := member_counts ctx i rel add
    exact ⟨out,by simp [h,hout,inc],agree,by omega⟩
  next h =>
    cases ok_injective step
    exact ⟨counts,by rw [ite_eq_right h],rel⟩

end Lemma.Link.RoomUnit
