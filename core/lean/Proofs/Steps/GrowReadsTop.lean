module
public import Proofs.Steps.GrowReadsList
public import Proofs.Steps.GrowGiven

/-! sl-run-16: the cells of `reads_top`, the reading of a supplied value at the type of the member
(`GrowHelper.readsTop`): an element (`reads_elem_grow`), a list (`reads_list_grow`), the rows of a
list (`rows_list`: the key of the member again, and per row its path, instance, value and ready
thunk, then the list), or `wrong`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine
open Lemma.Link.RoomLedger (SObj ObjRep)
open Lemma.Link.RoomCount (supObjs rowsObjs rowInst)

/-- The objects of a row of `rowsObjs`. -/
theorem mem_rowsObjs {rd : Nat} {key : Key} {n j : Nat} (hj : j < n) :
    SObj.key (key ++ [.position (j + 1)]) ∈ rowsObjs rd key n ∧
      SObj.inst (rowInst rd key j) ∈ rowsObjs rd key n ∧
      SObj.val (.inst (rowInst rd key j)) ∈ rowsObjs rd key n ∧
      SObj.thunk (.ready (.inst (rowInst rd key j))) ∈ rowsObjs rd key n := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [rowsObjs, List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inl ⟨j, hj, by simp⟩

/-- **The loop of the rows adds no cell besides the objects of the rows**: per row its path, its
instance, its value and its ready thunk. -/
theorem rows_loop_grow {nodes : List ir.program.Node}
    {heap1 : eval.heap.Heap} (definition : Usize) (dd : Nat) (hd : NatRep definition dd)
    (n : Usize) (hn30 : n.val ≤ 2 ^ 30) (list_path : Usize) (kp : Key)
    (hlp : PathRep heap1 list_path.val kp)
    (hroom : heap1.cells.val.length + 4 * n.val + 8 < Usize.max) (S : List SObj)
    (hSr : ∀ x ∈ rowsObjs dd kp n.val, x ∈ S)
    (heapJ : eval.heap.Heap) (thunks : alloc.vec.Vec Usize) (j : Usize) (hj : j.val ≤ n.val)
    (hext : HeapExtends heap1 heapJ) (hwf : WfHeap nodes heapJ) (hcs : CellsSmall heapJ)
    (hlen : heapJ.cells.val.length ≤ heap1.cells.val.length + 4 * j.val)
    (hth : List.Forall₂ (ThunkRep nodes heapJ) (ids thunks)
      ((List.range j.val).map (gvrRowThunk dd kp)))
    (hgr : Grow nodes S 0 heap1 heapJ) :
    eval.given.rows_list_loop heapJ definition n list_path thunks j ⦃ r =>
      HeapExtends heap1 r.1 ∧ WfHeap nodes r.1 ∧ CellsSmall r.1 ∧
      r.1.cells.val.length ≤ heap1.cells.val.length + 4 * n.val ∧
      List.Forall₂ (ThunkRep nodes r.1) (ids r.2)
        ((List.range n.val).map (gvrRowThunk dd kp)) ∧
      Grow nodes S 0 heap1 r.1 ⦄ := by
  unfold eval.given.rows_list_loop eval.given.rows_list_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec Usize × Usize) => n.val - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ n.val ∧ HeapExtends heap1 q.1 ∧ WfHeap nodes q.1 ∧
      CellsSmall q.1 ∧ q.1.cells.val.length ≤ heap1.cells.val.length + 4 * q.2.2.val ∧
      List.Forall₂ (ThunkRep nodes q.1) (ids q.2.1)
        ((List.range q.2.2.val).map (gvrRowThunk dd kp)) ∧
      Grow nodes S 0 heap1 q.1)
  · rintro ⟨h1, th, j⟩ ⟨hj, hex, hw, hc, hl, ht, hg⟩
    simp only at hj hex hw hc hl ht hg ⊢
    by_cases hlt : j.val < n.val
    · have hcmp : j < n := by scalar_tac
      simp only [hcmp, ↓reduceIte]
      obtain ⟨i, hie, hi⟩ := s1_spec_exists (show (j + 1#usize) ⦃ z => z.val = j.val + 1 ⦄ by step*)
      rw [hie]
      simp only [bind_ok]
      obtain ⟨hmk, hmi, hmv, hmt⟩ := mem_rowsObjs (rd := dd) (key := kp) hlt
      have hr1 : h1.cells.val.length + 2 ≤ Usize.max := by omega
      obtain ⟨⟨path, h2⟩, hp2, hg2, hpath, hgr2⟩ := s1_spec_exists
        (Apply.path_push_grow hw hr1 (gv_pathRep_ext hex hlp)
          (show SegRep (eval.heap.Seg.Position i) (Segment.position (j.val + 1)) from
            ⟨hi, by unfold nameLimit; omega⟩) (hSr _ hmk))
      simp only at hg2 hpath hgr2
      rw [hp2]
      simp only [bind_ok, uncurry]
      have hr2 : h2.cells.val.length + 2 ≤ Usize.max := by have := hg2.2.2.1; omega
      obtain ⟨⟨row, h3⟩, hm3, hg3, hrow, hgr3⟩ := s1_spec_exists
        (Apply.make_instance_grow (args := alloc.vec.Vec.new eval.heap.Arg) (al := []) hg2.2.1 hr2
          hd hpath (by simpa [alloc.vec.Vec.new] using InstArgsRep.nil)
          (by simp [alloc.vec.Vec.new]) (hSr _ hmi))
      simp only at hg3 hrow hgr3
      rw [hm3]
      simp only [bind_ok, uncurry]
      have hr3 : h3.cells.val.length + 2 ≤ Usize.max := by
        have := hg2.2.2.1; have := hg3.2.2.1; omega
      obtain ⟨⟨v, h4⟩, hv4, hg4, hval4, hgr4⟩ := s1_spec_exists
        (Apply.value_inst_grow h3 row _ hg3.2.1 hr3 hrow (hSr _ hmv))
      simp only at hg4 hval4 hgr4
      rw [hv4]
      simp only [bind_ok, uncurry]
      have hr4 : h4.cells.val.length + 2 ≤ Usize.max := by
        have := hg2.2.2.1; have := hg3.2.2.1; have := hg4.2.2.1; omega
      obtain ⟨⟨i1, h5⟩, hv5, hg5, hth5, hgr5⟩ := s1_spec_exists
        (thunk_ready_grow h4 v _ hg4.2.1 hr4 hval4 (hSr _ hmt))
      simp only at hg5 hth5 hgr5
      rw [hv5]
      simp only [bind_ok, uncurry]
      have hthl : th.val.length = j.val := by
        have := ht.length_eq; simpa [ids] using this
      have hpush : th.val.length < Usize.max := by omega
      obtain ⟨th1, hth1e, hth1⟩ := s1_spec_exists (alloc.vec.Vec.push_spec th i1 hpush)
      rw [hth1e]
      simp only [bind_ok, spec_ok]
      have hext25 : HeapExtends h1 h5 := HeapSpec.heapExtends_trans hg2.1
        (HeapSpec.heapExtends_trans hg3.1 (HeapSpec.heapExtends_trans hg4.1 hg5.1))
      have hext5 : HeapExtends heap1 h5 := HeapSpec.heapExtends_trans hex hext25
      have hl5 : h5.cells.val.length ≤ heap1.cells.val.length + 4 * (j.val + 1) := by
        have := hg2.2.2.1; have := hg3.2.2.1; have := hg4.2.2.1; have := hg5.2.2.1; omega
      refine ⟨⟨by omega, hext5, hg5.2.1, hg5.2.2.2 (hg4.2.2.2 (hg3.2.2.2 (hg2.2.2.2 hc))),
        by rw [hi]; exact hl5, ?_,
        grow_trans hg (grow_trans hgr2 (grow_trans hgr3 (grow_trans hgr4 hgr5)))⟩, by omega⟩
      rw [hi, List.range_succ, List.map_append]
      have : ids th1 = ids th ++ [i1.val] := by simp [ids, hth1]
      rw [this]
      refine List.rel_append ?_ (.cons ?_ .nil)
      · exact ht.imp fun _ _ h' => Lists.thunkMono hext25 h'
      · exact hth5
    · have hcmp : ¬ (j < n) := by scalar_tac
      simp only [hcmp, ↓reduceIte, spec_ok]
      have hjn : j.val = n.val := by omega
      rw [hjn] at hl ht
      exact ⟨hex, hw, hc, hl, ht, hg⟩
  · exact ⟨hj, hext, hwf, hcs, hlen, hth, hgr⟩

/-- **`rows_list` adds no cell besides the key of the member and the objects of its rows.** -/
theorem rows_list_grow {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {s : eval.given.Sup}
    {Φ : Frame} {l : Nat} {Tm : Ty}
    (hwf : WfHeap ctx.program.exprs.nodes.val heap) (hcs : CellsSmall heap)
    (hS : SupRep ctx.program.exprs.nodes.val heap s Φ Φ.instance l Tm)
    {definition : Usize} {dd : Nat} (hd : NatRep definition dd) {n : Usize} {nl : Nat}
    (hn : NatRep n nl) (hn30 : nl ≤ 2 ^ 29)
    (hroom : heap.cells.val.length + 4 * nl + 16 < Usize.max) :
    ReadsGrow ctx.program.exprs.nodes.val heap
      (SObj.key (Φ.instance.path ++ [.label l]) :: rowsObjs dd (Φ.instance.path ++ [.label l]) nl)
      (eval.given.rows_list heap s definition n) := by
  intro st heap' hrun S hS'
  have hSr : ∀ x ∈ rowsObjs dd (Φ.instance.path ++ [.label l]) nl, x ∈ S :=
    fun x hx => hS' x (List.mem_cons_of_mem _ hx)
  unfold eval.given.rows_list at hrun
  obtain ⟨base, hbe, hbase⟩ := s1_spec_exists (gv_instance_path hS.2.1)
  rw [hbe] at hrun
  simp only [bind_ok] at hrun
  have hr0 : heap.cells.val.length + 2 ≤ Usize.max := by omega
  obtain ⟨⟨lp, heap1⟩, hlpe, hg1, hlp, hgr1⟩ := s1_spec_exists
    (Apply.path_push_grow hwf hr0 hbase
      (show SegRep (eval.heap.Seg.Label s.label) (Segment.label l) from hS.2.2.2.2.1)
      (hS' _ List.mem_cons_self))
  simp only at hg1 hlp hgr1
  rw [hlpe] at hrun
  simp only [bind_ok, uncurry] at hrun
  have hn30' : n.val ≤ 2 ^ 30 := by rw [hn.1]; omega
  have hSr' : ∀ x ∈ rowsObjs dd (Φ.instance.path ++ [.label l]) n.val, x ∈ S := by
    rw [hn.1]; exact hSr
  have hloop := rows_loop_grow definition dd hd n hn30' lp (Φ.instance.path ++ [.label l]) hlp
    (by have := hg1.2.2.1; rw [hn.1]; omega) S hSr' heap1 (alloc.vec.Vec.new Usize) 0#usize
    (by simp) (HeapSpec.heapExtends_refl _) hg1.2.1 (hg1.2.2.2 hcs) (by simp)
    (by simp [ids, alloc.vec.Vec.new]) (grow_refl _ _ _)
  obtain ⟨⟨heap2, thunks⟩, hl2, hext2, hwf2, hcs2, hlen2, hth, hgr2⟩ := s1_spec_exists hloop
  simp only at hext2 hwf2 hcs2 hlen2 hth hgr2
  rw [hl2] at hrun
  simp only [bind_ok, uncurry] at hrun
  have hthl : thunks.val.length = nl := by
    have := hth.length_eq; have hn1 := hn.1; simp [ids] at this; omega
  have hlen2' : heap2.cells.val.length ≤ heap1.cells.val.length + 4 * nl := by
    rw [← hn.1]; exact hlen2
  have hmap : (List.range n.val).map (gvrRowThunk dd (Φ.instance.path ++ [.label l])) =
      (List.range nl).map fun j =>
        Thunk.ready (.inst (rowInst dd (Φ.instance.path ++ [.label l]) j)) := by
    rw [hn.1]
    apply List.map_congr_left
    intro j _
    simp [gvrRowThunk, rowInst]
  rw [hmap] at hth
  have hlistS : SObj.val (.list ((List.range nl).map fun j =>
      Thunk.ready (.inst (rowInst dd (Φ.instance.path ++ [.label l]) j)))) ∈ S :=
    hSr _ (by simp [rowsObjs])
  obtain ⟨⟨i, heap3⟩, hl3, -, -, hgr3⟩ := s1_spec_exists
    (value_list_grow heap2 thunks _ hwf2 (by have := hg1.2.2.1; omega) (by omega) hth hlistS)
  simp only at hgr3
  rw [hl3] at hrun
  simp only [bind_ok, uncurry] at hrun
  have e := congrArg Prod.snd (s1_ok_inj hrun)
  simp only at e
  subst e
  exact grow_trans hgr1 (grow_trans hgr2 hgr3)

/-- **`GrowHelper.readsTop`**: `reads_top` adds no cell besides the key of the member, the objects
of its reading and the raises of the frame. -/
theorem growHelper_readsTop_proof (hRaise : GvRaise) (hShapeLeaf : GvShapeLeaf)
    (hShapeElem : GvShapeElem) (hShapeTop : GvShapeTop) (H : AmHyps)
    (hPrim : GvPrimOutSBounded) (hRU : GvRatioUnitSize) : GrowHelper.readsTop := by
  intro ctx heap c L memo es s id Φ l T rv hE hPd hSz hMemT hS hrv hdim hc32 hnm hroom hcs st heap'
    hrun S hS'
  obtain ⟨D0, m0, hD0, hm0, hmT⟩ := hMemT
  have hMem : ∃ (D : Definition) (m : MemberDecl),
      c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m :=
    ⟨D0, m0, hD0, hm0⟩
  have hX : ∀ x ∈ supObjs c (Memo.ofEntries es) ⟨Φ, l, T⟩ T (Φ.instance.path ++ [.label l]) rv ++
      givenRaises c Φ T, x ∈ S := fun x hx => hS' x (List.mem_cons_of_mem _ hx)
  have hsup : ∀ x ∈ supObjs c (Memo.ofEntries es) ⟨Φ, l, T⟩ T (Φ.instance.path ++ [.label l]) rv,
      x ∈ S := fun x hx => hX x (List.mem_append_left _ hx)
  have hgr : ∀ x ∈ givenRaises c Φ T, x ∈ S := fun x hx => hX x (List.mem_append_right _ hx)
  obtain ⟨hP, hWP, hwf, hδ, hT⟩ := gvr_env_parts hE
  have hcost := gvr_cost_ge rv
  obtain ⟨rvR, hget⟩ := gvr_reqval_get hrv
  unfold eval.given.reads_top at hrun
  rw [gv_index_ok hget] at hrun
  simp only [bind_ok] at hrun
  obtain ⟨bsh, hb, hiff⟩ := hShapeTop ctx heap c L memo es s id rvR Φ Φ.instance l T rv hE hMem hS
    hget hrv hc32
  rw [hb] at hrun
  simp only [bind_ok] at hrun
  by_cases hbb : bsh = true
  · have hshape := hiff.mp hbb
    simp only [hbb, ↓reduceIte] at hrun
    obtain ⟨f, i, d, lb, ty⟩ := s
    cases ty with
    | Elem e =>
      have hty : TyRep (ir.syntax.Ty.Elem e) T := hS.2.2.2.2.2
      cases T with
      | elem E =>
        dsimp only at hrun
        rw [HeapSpec.copy_elem_ok] at hrun
        simp only [bind_ok] at hrun
        exact reads_elem_grow hRaise hShapeLeaf hShapeElem H hPrim hRU hE hPd hSz hMem hS hty hrv
          hc32 hnm hroom hcs _ st heap' hrun S hX
      | list _ => simp [TyRep] at hty
      | keyed _ _ => simp [TyRep] at hty
    | List e =>
      have hty : TyRep (ir.syntax.Ty.List e) T := hS.2.2.2.2.2
      cases T with
      | list E =>
        have hel : ElemRep e E := hty
        have hdimE : GvDimElem E := hdim
        dsimp only at hrun
        have hshape0 := hshape
        cases hshape with
        | @list _ xs he hitemsShape =>
          cases hrv with
          | @list _ v _ h hit =>
            rw [hget] at h
            obtain rfl := Option.some.inj h
            dsimp only at hrun
            rw [HeapSpec.copy_elem_ok] at hrun
            simp only [bind_ok] at hrun
            have hcc := gvr_list_cost (xs := xs)
            have hcge := gvr_costs_ge xs
            have htot2 : heap.cells.val.length + 16 + 2 * xs.length + ReqVal.costs xs + 8 <
                Usize.max := by omega
            have hn : xs.length ≤ 2 ^ 30 := by omega
            have hall : ∀ y ∈ xs, y.cost + 64 ≤ 2 ^ 32 := fun y hy => by
              have := gs_mem_cost hy
              simp only [ReqVal.cost] at hc32
              omega
            have hnall : ∀ y ∈ xs, y.Named := by
              cases hnm with
              | list hi _ => exact hi
            exact reads_list_grow hRaise hShapeLeaf hShapeElem H hPrim hRU hE hPd hSz hMem hS hel
              hdimE hit hshape0 htot2 hn hall hnall hcs _ st heap' hrun S hX
        | @rowsInst dd n0 =>
          cases hrv with
          | @rows _ n' nl h hn' =>
            rw [hget] at h
            obtain rfl := Option.some.inj h
            dsimp only at hrun
            cases e with
            | Inst ds =>
              dsimp only at hrun
              have hset : SetRep ds {dd} := hel
              obtain ⟨u, hu, hud⟩ := gvr_set_single hset
              have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) ds
                  0#usize = ok u := gv_index_ok (by simp [hu])
              rw [hidx] at hrun
              simp only [bind_ok] at hrun
              have hlt : dd < nameLimit := by
                have := hset.2.1 u.val (by simp [ids, hu])
                rwa [hud] at this
              have hrd : RoomCount.rowDef c Φ.instance.definition l = some dd :=
                QuerySearch.rowDef_eq hD0 hm0 (Or.inl hmT)
              simp only [ReqVal.cost] at hc32 hroom
              exact rows_list_grow hwf hcs hS ⟨hud, hlt⟩ hn' (by omega)
                (by omega) st heap' hrun S fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx
                  · exact hS' _ List.mem_cons_self
                  · exact hsup x (by
                      simp only [supObjs, RoomCount.ReadAt.rowDef, hrd]
                      exact hx)
            | _ => simp [ElemRep] at hel
        | @rowsRow dd n0 =>
          cases hrv with
          | @rows _ n' nl h hn' =>
            rw [hget] at h
            obtain rfl := Option.some.inj h
            dsimp only at hrun
            cases e with
            | Row d0 =>
              dsimp only at hrun
              have hrd : RoomCount.rowDef c Φ.instance.definition l = some dd :=
                QuerySearch.rowDef_eq hD0 hm0 (Or.inr hmT)
              simp only [ReqVal.cost] at hc32 hroom
              exact rows_list_grow hwf hcs hS hel hn' (by omega)
                (by omega) st heap' hrun S fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx
                  · exact hS' _ List.mem_cons_self
                  · exact hsup x (by
                      simp only [supObjs, RoomCount.ReadAt.rowDef, hrd]
                      exact hx)
            | _ => simp [ElemRep] at hel
      | elem _ => simp [TyRep] at hty
      | keyed _ _ => simp [TyRep] at hty
    | Keyed v ps =>
      have hty : TyRep (ir.syntax.Ty.Keyed v ps) T := hS.2.2.2.2.2
      cases T with
      | keyed a qs => cases hshape
      | elem _ => simp [TyRep] at hty
      | list _ => simp [TyRep] at hty
  · have hbf : bsh = false := by simpa using hbb
    rw [hbf] at hrun
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun
    exact wrong_grow hE hS (by omega) st heap' hrun S hgr

end Lemma.Link
