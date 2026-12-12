module
public import Proofs.Query.CanonVisit

/-! Buffers at a renamer build. The child list and mapped ids are live
together. Keyed cells also copy the rows and the suffix of values. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.eval.query.canon Lemma.eval.heap

namespace Lemma.Machine.GlobalBytes

abbrev Segs := alloc.vec.Vec Seg

def Swapped (h : Heap) (s : Swap) (id : Usize) : Prop :=
  ∃ v a b, SegmentSpace h id v ∧ SegmentSpace h s.a a ∧ SegmentSpace h s.b b ∧
    ((a.len.val ≤ v.val.length → ∃ t, swap_path_loop0 v b a.len = ok t ∧ GraphRoom t.val.length 16) ∧
     (b.len.val ≤ v.val.length → ∃ t, swap_path_loop1 v a b.len = ok t ∧ GraphRoom t.val.length 16))

theorem swapped {h nodes k x y} {s : Swap} {id : Usize} (word : Usize.max = 2^64-1)
    (wf : WfHeap nodes h) (cap : h.cells.val.length ≤ 2^55)
    (hp : PathRep h id.val k) (ha : PathRep h s.a.val x) (hb : PathRep h s.b.val y) :
    Swapped h s id := by
  obtain ⟨v,-,sv,rv⟩ := spec_imp_exists (segmentSpace wf hp cap)
  obtain ⟨a,-,sa,ra⟩ := spec_imp_exists (segmentSpace wf ha cap)
  obtain ⟨b,-,sb,rb⟩ := spec_imp_exists (segmentSpace wf hb cap)
  have size {p : Usize} {l} {t : Segs} (rep : PathRep h p.val l) (rel : List.Forall₂ SegRep t.val l) :
      t.val.length ≤ 2^55 := by
    rw [rel.length_eq]
    exact (pathRep_length_le wf rep).trans (rep.lt.le.trans cap)
  have vl := size hp rv
  have push (out : Segs) (bound : out.val.length ≤ 2^55) (i : Usize) (le : i.val ≤ v.val.length) :
      ∃ t, swap_path_loop0 v out i = ok t ∧ GraphRoom t.val.length 16 := by
    obtain ⟨t,run,eq⟩ := spec_imp_exists (swap_path_loop0_spec v out i le (by omega))
    refine ⟨t,run,graphRoom ?_ (by decide)⟩
    rw [eq,List.length_append,List.length_drop]
    unfold VecFits isizeMax
    omega
  rw [Swapped,swap_path_loop1_eq]
  exact ⟨v,a,b,sv,sa,sb,push b (size hb rb) _,push a (size ha ra) _⟩

def Extra (h : Heap) (mapped : alloc.vec.Vec Usize) : Cell → Prop
  | .Keyed r _ => ∃ sl old rows tail values,
      h.rows_of r = ok sl ∧ alloc.slice.Slice.to_vec Row.Insts.CoreCloneClone sl = ok old ∧
      Renamer.build_loop1 mapped old (alloc.vec.Vec.new _) 0#usize = ok rows ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Usize) mapped
        {start := old.len} = ok tail ∧ alloc.slice.Slice.to_vec core.clone.CloneUsize tail = ok values ∧
      GraphRoom old.val.length 24 ∧ GraphRoom rows.val.length 24 ∧ GraphRoom values.val.length 8
  | .Instance _ _ a => ∃ sl old args,
      h.args_of a = ok sl ∧ alloc.slice.Slice.to_vec Arg.Insts.CoreCloneClone sl = ok old ∧
      Renamer.build_loop2 mapped old (alloc.vec.Vec.new _) 0#usize = ok args ∧
      GraphRoom old.val.length 16 ∧ GraphRoom args.val.length 16
  | _ => True

theorem extra {h c} {mapped : alloc.vec.Vec Usize} (valid : KidsOk h c)
    (length : (cellKids h c).length = mapped.val.length) (cap : mapped.val.length ≤ 2^30 + 2^51) :
    Extra h mapped c := by
  cases c <;> simp only [Extra]
  case Keyed r v =>
    obtain ⟨sl,read,eq⟩ := spec_imp_exists (rows_of_spec h r valid.1)
    obtain ⟨old,copy,contents⟩ := spec_imp_exists
      (alloc.slice.Slice.to_vec_spec Row.Insts.CoreCloneClone sl (fun x _ => rfl))
    have same : old.val = spanOf h.rows.val r := by rw [← eq,contents]; rfl
    simp only [cellKids,cellParts,List.length_append,List.length_map] at length
    have le : old.val.length ≤ mapped.val.length := by rw [same]; omega
    obtain ⟨rows,build,shape⟩ := spec_imp_exists (build_loop1_spec mapped old le)
    have ix : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Usize) mapped
        {start := old.len} = ok (Slice.drop mapped.slice old.len) := by
      simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
      split
      · rfl
      · rename_i bad
        exact (bad (show old.len.val ≤ mapped.val.length by simpa using le)).elim
    obtain ⟨values,take,shapeV⟩ := spec_imp_exists
      (alloc.slice.Slice.to_vec_spec core.clone.CloneUsize (Slice.drop mapped.slice old.len) (fun x _ => rfl))
    have vals : values.val = mapped.val.drop old.val.length := by
      have := congrArg Slice.val shapeV
      show values.slice.val = _
      rw [← this]
      simp
      rfl
    refine ⟨sl,old,rows,_,values,read,copy,build,ix,take,graphRoom ?_ (by decide),
      graphRoom ?_ (by decide),graphRoom ?_ (by decide)⟩
    all_goals simp only [shape,vals,List.length_zipWith,List.length_drop,VecFits,isizeMax]; omega
  case Instance d p a =>
    obtain ⟨sl,read,eq⟩ := spec_imp_exists (args_of_spec h a valid)
    obtain ⟨old,copy,contents⟩ := spec_imp_exists
      (alloc.slice.Slice.to_vec_spec Arg.Insts.CoreCloneClone sl (fun x _ => rfl))
    have same : old.val = spanOf h.args.val a := by rw [← eq,contents]; rfl
    simp only [cellKids,cellParts,List.length_cons,List.length_map] at length
    have le : old.val.length + 1 ≤ mapped.val.length := by rw [same]; omega
    obtain ⟨args,build,shape⟩ := spec_imp_exists (build_loop2_spec mapped old le)
    refine ⟨sl,old,args,read,copy,build,graphRoom ?_ (by decide),graphRoom ?_ (by decide)⟩
    all_goals simp only [shape,List.length_zipWith,List.length_drop,VecFits,isizeMax]; omega

def Rebuild (r : Renamer) (h : Heap) (s : Swap) (id : Usize) (c : Cell) : Prop :=
  ∃ ks mapped same, kids h id = ok ks ∧
    Renamer.build_loop0 r s ks (alloc.vec.Vec.new _) true 0#usize = ok (mapped,same) ∧
    GraphRoom ks.val.length 8 ∧ GraphRoom mapped.val.length 8 ∧
    (same = false → Extra h mapped c) ∧ (cellKind c = 0 → Swapped h s id)

theorem rebuild {nodes h x y c} {r : Renamer} {s : Swap} {id : Usize}
    (word : Usize.max = 2^64-1) (wf : WfHeap nodes h) (small : CellsSmall h)
    (cap : h.cells.val.length ≤ 2^55) (hr : RenamerRep nodes h r)
    (ha : PathRep h s.a.val x) (hb : PathRep h s.b.val y)
    (hc : h.cells.val[id.val]? = some c) (hs : Stands nodes h id.val)
    (all : ∀ j ∈ cellKids h c, ∃ t, memoGet r s j = some t) : Rebuild r h s id c := by
  have valid := (stands_kids wf hs hc).1
  have count := cellKids_le small hc valid
  obtain ⟨ks,read,rep⟩ := spec_imp_exists (kids_spec h id hc valid (by omega))
  obtain ⟨⟨mapped,same⟩,run,rel,-⟩ := spec_imp_exists (build_loop0_spec hr.1 s ks
    (fun j hj => all j.val (by rw [← rep]; exact List.mem_map_of_mem hj)))
  have eq : ks.val.length = (cellKids h c).length := by rw [← rep,List.length_map]
  have len : (cellKids h c).length = mapped.val.length := eq.symm.trans rel.length_eq
  refine ⟨ks,mapped,same,read,run,graphRoom ?_ (by decide),graphRoom ?_ (by decide),
    fun _ => extra valid len (by omega),?_⟩
  · unfold VecFits isizeMax; omega
  · unfold VecFits isizeMax; omega
  intro kind
  obtain ⟨k,path⟩ := path_of_stands hc kind hs
  exact swapped word wf cap path ha hb

end Lemma.Machine.GlobalBytes
