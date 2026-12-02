module
public import Proofs.Steps.GivenReadsListComp

/-! Package F2-C3: the rows that a request makes (`rows_list`): `n` instances of a definition, each
at a position of the list, as the thunks of a list. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

/-- An instance with no argument, the lists of the heap staying small. -/
theorem gvr_make_instance_small {nodes : List ir.program.Node} (hI : GvInternAt nodes)
    {heap : eval.heap.Heap} {d p : Usize} {dl : Nat} {k : Key}
    (hw : WfHeap nodes heap.cells.val) (hr : heap.cells.val.length < Usize.max)
    (hd : NatRep d dl) (hp : PathRep heap.cells.val p.val k) (hcs : CellsSmall heap) :
    ∃ (id : Usize) (heap' : eval.heap.Heap),
      eval.cells.make_instance heap d p (alloc.vec.Vec.new eval.heap.Arg) = .ok (id, heap') ∧
      HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      CellsSmall heap' ∧ WfHeap nodes heap'.cells.val ∧
      InstanceRep nodes heap'.cells.val id.val (.mk dl k []) := by
  unfold eval.cells.make_instance
  have hlt := Lists.path_lt hp
  obtain ⟨id, heap', hint, hext, hlen, hwf, hcell, hshape, -⟩ :=
    hI heap (.Instance d p (alloc.vec.Vec.new eval.heap.Arg)) hw hr
      (by simp [cellParts]; exact hlt) (by simp [CellValid]) (by simp [CellInRange])
  exact ⟨id, heap', hint, hext, hlen, gv_cellsSmall_snoc hcs hshape (by simp [CellOk]), hwf,
    .mk hcell hd (Lists.pathMono hext hp) .nil⟩


/-- The thunks of the rows of a list. -/
def gvrRowThunk (dd : Nat) (kp : Key) (j : Nat) : Thunk :=
  .ready (.inst (.mk dd (kp ++ [.position (j + 1)]) []))

theorem gvr_rows_loop {nodes : List ir.program.Node} (hI : GvInternAt nodes)
    {heap1 : eval.heap.Heap} (definition : Usize) (dd : Nat) (hd : NatRep definition dd)
    (n : Usize) (hn30 : n.val ≤ 2 ^ 30) (list_path : Usize) (kp : Key)
    (hlp : PathRep heap1.cells.val list_path.val kp)
    (hroom : heap1.cells.val.length + 4 * n.val + 8 < Usize.max)
    (heapJ : eval.heap.Heap) (thunks : alloc.vec.Vec Usize) (j : Usize) (hj : j.val ≤ n.val)
    (hext : HeapExtends heap1 heapJ) (hwf : WfHeap nodes heapJ.cells.val) (hcs : CellsSmall heapJ)
    (hlen : heapJ.cells.val.length ≤ heap1.cells.val.length + 4 * j.val)
    (hth : List.Forall₂ (ThunkRep nodes heapJ.cells.val) (ids thunks)
      ((List.range j.val).map (gvrRowThunk dd kp))) :
    eval.given.rows_list_loop heapJ definition n list_path thunks j ⦃ r =>
      HeapExtends heap1 r.1 ∧ WfHeap nodes r.1.cells.val ∧ CellsSmall r.1 ∧
      r.1.cells.val.length ≤ heap1.cells.val.length + 4 * n.val ∧
      List.Forall₂ (ThunkRep nodes r.1.cells.val) (ids r.2)
        ((List.range n.val).map (gvrRowThunk dd kp)) ⦄ := by
  unfold eval.given.rows_list_loop eval.given.rows_list_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec Usize × Usize) => n.val - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ n.val ∧ HeapExtends heap1 q.1 ∧ WfHeap nodes q.1.cells.val ∧
      CellsSmall q.1 ∧ q.1.cells.val.length ≤ heap1.cells.val.length + 4 * q.2.2.val ∧
      List.Forall₂ (ThunkRep nodes q.1.cells.val) (ids q.2.1)
        ((List.range q.2.2.val).map (gvrRowThunk dd kp)))
  · rintro ⟨h1, th, j⟩ ⟨hj, hex, hw, hc, hl, ht⟩
    simp only at hj hex hw hc hl ht ⊢
    by_cases hlt : j.val < n.val
    · have hcmp : j < n := by scalar_tac
      simp only [hcmp, ↓reduceIte]
      obtain ⟨i, hie, hi⟩ := s1_spec_exists (show (j + 1#usize) ⦃ z => z.val = j.val + 1 ⦄ by step*)
      rw [hie]
      simp only [bind_ok]
      have hr1 : h1.cells.val.length < Usize.max := by omega
      obtain ⟨path, h2, hp2, hext2, hlen2, hcs2, hwf2, hpath, -⟩ :=
        gv_path_push_small hI hw hr1 (gv_pathRep_ext hex hlp)
          (show SegRep (eval.heap.Seg.Position i) (Segment.position (j.val + 1)) from
            ⟨hi, by unfold nameLimit; omega⟩) hc
      rw [hp2]
      simp only [bind_ok, uncurry]
      have hr2 : h2.cells.val.length < Usize.max := by omega
      obtain ⟨row, h3, hm3, hext3, hlen3, hcs3, hwf3, hrow⟩ :=
        gvr_make_instance_small hI hwf2 hr2 hd hpath hcs2
      rw [hm3]
      simp only [bind_ok, uncurry]
      have hr3 : h3.cells.val.length < Usize.max := by omega
      obtain ⟨⟨v, h4⟩, hv4, hg4, hval4⟩ := s1_spec_exists
        (Lists.value_inst_spec h3 row _ hwf3 hr3 hrow)
      simp only at hg4 hval4
      rw [hv4]
      simp only [bind_ok, uncurry]
      have hr4 : h4.cells.val.length < Usize.max := by have := hg4.2.2.1; omega
      obtain ⟨⟨i1, h5⟩, hv5, hg5, hth5⟩ := s1_spec_exists
        (Lists.thunk_ready_spec h4 v _ hg4.2.1 hr4 hval4)
      simp only at hg5 hth5
      rw [hv5]
      simp only [bind_ok, uncurry]
      have hthl : th.val.length = j.val := by
        have := ht.length_eq; simpa [ids] using this
      have hpush : th.val.length < Usize.max := by omega
      obtain ⟨th1, hth1e, hth1⟩ := s1_spec_exists (alloc.vec.Vec.push_spec th i1 hpush)
      rw [hth1e]
      simp only [bind_ok, spec_ok]
      have hext5 : HeapExtends heap1 h5 := hex.trans (hext2.trans (hext3.trans (hg4.1.trans hg5.1)))
      have hl5 : h5.cells.val.length ≤ heap1.cells.val.length + 4 * (j.val + 1) := by
        have := hg4.2.2.1; have := hg5.2.2.1; omega
      refine ⟨⟨by omega, hext5, hg5.2.1, hg5.2.2.2 (hg4.2.2.2 hcs3), by rw [hi]; exact hl5, ?_⟩,
        by omega⟩
      rw [hi, List.range_succ, List.map_append]
      have : ids th1 = ids th ++ [i1.val] := by simp [ids, hth1]
      rw [this]
      refine List.rel_append ?_ (.cons ?_ .nil)
      · exact ht.imp fun _ _ h' => Lists.thunkMono (hext2.trans (hext3.trans (hg4.1.trans hg5.1))) h'
      · exact hth5
    · have hcmp : ¬ (j < n) := by scalar_tac
      simp only [hcmp, ↓reduceIte, spec_ok]
      have hjn : j.val = n.val := by omega
      rw [hjn] at hl ht
      exact ⟨hex, hw, hc, hl, ht⟩
  · exact ⟨hj, hext, hwf, hcs, hlen, hth⟩


theorem gvr_rows_list {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {s : eval.given.Sup}
    {Φ : Frame} {I : Instance} {l : Nat} {Tm : Ty} (hI : GvInternAt ctx.program.exprs.nodes.val)
    (hwf : WfHeap ctx.program.exprs.nodes.val heap.cells.val) (hcs : CellsSmall heap)
    (hS : SupRep ctx.program.exprs.nodes.val heap.cells.val s Φ I l Tm)
    {definition : Usize} {dd : Nat} (hd : NatRep definition dd) {n : Usize} {nl : Nat}
    (hn : NatRep n nl) (hn30 : nl ≤ 2 ^ 29)
    (hroom : heap.cells.val.length + 4 * nl + 16 < Usize.max) :
    ∃ (i : Usize) (heap' : eval.heap.Heap),
      eval.given.rows_list heap s definition n =
        .ok (.Done (alloc.vec.Vec.new eval.outcome.Place) (.Val i), heap') ∧
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap'.cells.val ∧
      CellsSmall heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 4 * nl + 2 ∧
      ValueRep ctx.program.exprs.nodes.val heap'.cells.val i.val
        (.list ((List.range nl).map fun j =>
          Thunk.ready (.inst (.mk dd (I.path ++ [.label l, .position (j + 1)]) [])))) := by
  unfold eval.given.rows_list
  obtain ⟨base, hbe, hbase⟩ := s1_spec_exists (gv_instance_path hS.2.1)
  rw [hbe]
  simp only [bind_ok]
  have hr0 : heap.cells.val.length < Usize.max := by omega
  obtain ⟨lp, heap1, hlpe, hext1, hlen1, hcs1, hwf1, hlp, -⟩ :=
    gv_path_push_small hI hwf hr0 hbase
      (show SegRep (eval.heap.Seg.Label s.label) (Segment.label l) from hS.2.2.2.2.1) hcs
  rw [hlpe]
  simp only [bind_ok, uncurry]
  have hn30' : n.val ≤ 2 ^ 30 := by rw [hn.1]; omega
  have hloop := gvr_rows_loop hI definition dd hd n hn30' lp (I.path ++ [.label l]) hlp
    (by rw [hn.1]; omega) heap1 (alloc.vec.Vec.new Usize) 0#usize (by simp) (List.prefix_refl _)
    hwf1 hcs1 (by simp) (by simp [ids, alloc.vec.Vec.new])
  obtain ⟨⟨heap2, thunks⟩, hl2, hext2, hwf2, hcs2, hlen2, hth⟩ := s1_spec_exists hloop
  simp only at hext2 hwf2 hcs2 hlen2 hth
  rw [hl2]
  simp only [bind_ok, uncurry]
  have hthl : thunks.val.length = nl := by
    have := hth.length_eq; have hn1 := hn.1; simp [ids] at this; omega
  have hlen2' : heap2.cells.val.length ≤ heap1.cells.val.length + 4 * nl := by
    rw [← hn.1]; exact hlen2
  obtain ⟨⟨i, heap3⟩, hl3, hg3, hval⟩ := s1_spec_exists
    (Lists.value_list_spec heap2 thunks _ hwf2 (by omega) (by omega) hth)
  simp only at hg3 hval
  rw [hl3]
  simp only [bind_ok, uncurry]
  refine ⟨i, heap3, rfl, hext1.trans (hext2.trans hg3.1), hg3.2.1, hg3.2.2.2 hcs2, ?_, ?_⟩
  · have := hg3.2.2.1; omega
  · rw [hn.1] at hval
    have hmap : (List.range nl).map (gvrRowThunk dd (I.path ++ [.label l])) =
        (List.range nl).map fun j =>
          Thunk.ready (.inst (.mk dd (I.path ++ [.label l, .position (j + 1)]) [])) := by
      apply List.map_congr_left
      intro j _
      simp [gvrRowThunk]
    rw [hmap] at hval
    exact hval

end Lemma.Link
