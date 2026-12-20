module
public import Proofs.Steps.GivenReadsRows

/-! `reads_top`, the reading of a supplied value of the type of the member. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

/-- The rows that a request makes: a list of `n` instances. -/
theorem gvr_top_rows {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {es : List Entry}
    {s : eval.given.Sup} {Φ : Frame} {I : Instance} {l : Nat} {T : Ty} {definition : Usize}
    {dd : Nat} {n : Usize} {nl : Nat}
    (hI : GvInternAt ctx.program.exprs.nodes.val)
    (hwf : WfHeap ctx.program.exprs.nodes.val heap) (hcs : CellsSmall heap)
    (hS : SupRep ctx.program.exprs.nodes.val heap s Φ I l T)
    (hd : NatRep definition dd) (hn : WordRep n nl)
    {reads : Nat} (hc32 : nl ≤ stepRoom)
    (hroom : ReadRoom heap (topCells (.rows nl)))
    (hD : ReadsSup c (Memo.ofEntries es) Φ I l T T (.rows nl) []
      (.val (.list ((List.range nl).map fun j =>
        Thunk.ready (.inst (.mk dd (I.path ++ [.label l, .position (j + 1)]) []))))))
    (hU : ∀ (M' : Memo) rs' o', ReadsSup c M' Φ I l T T (.rows nl) rs' o' → rs' = [] ∧
      o' = .val (.list ((List.range nl).map fun j =>
        Thunk.ready (.inst (.mk dd (I.path ++ [.label l, .position (j + 1)]) []))))) :
    ReadsSupAtF ctx heap c es Φ I l T T (.rows nl) (topCells (.rows nl)) reads
      (eval.given.rows_list heap s definition n) := by
  simp only [ReadRoom, topCells] at hroom
  obtain ⟨i, heap', hrun, hext, hwf', hcs', hlen, hval⟩ :=
    gvr_rows_list hI hwf hcs hS hd hn hc32 (by omega)
  rw [hrun]
  refine rsf_const rfl hext hwf' hcs' (by simp only [topCells]; omega) (.val hval) hD hU


theorem gvr_set_single {ds : alloc.vec.Vec Usize} {dd : Nat} (h : SetRep ds {dd}) :
    ∃ u : Usize, ds.val = [u] ∧ u.val = dd := by
  obtain ⟨hpw, -, hs⟩ := h
  have hnd : (ids ds).Nodup := hpw.imp (fun h => Nat.ne_of_lt h)
  have hcard : (ids ds).length = 1 := by
    have := List.toFinset_card_of_nodup hnd
    rw [← hs] at this
    simpa using this.symm
  rcases hl : ds.val with _ | ⟨u, _ | ⟨v, rest⟩⟩
  · simp [ids, hl] at hcard
  · refine ⟨u, rfl, ?_⟩
    have : ({dd} : Finset Nat) = {u.val} := by rw [hs]; simp [ids, hl]
    simpa using this.symm
  · simp [ids, hl] at hcard

/-- The value of a member adds four cells at least. -/
theorem gvr_top_ge (rv : ReqVal) : 4 ≤ topCells rv := by
  cases rv with
  | range a b => have := gvr_cost_ge a; show 4 ≤ 2 + leafCells a + leafCells b; omega
  | list xs => simp only [topCells]; omega
  | rows n => simp only [topCells]; omega
  | amount n fs => simp only [topCells, elemCells, leafCells]; omega
  | _ => simp [topCells, elemCells, leafCells]

/-- The paths that the items of a list read are as many as the units that they name. -/
theorem gvr_paths_length (xs : List ReqVal) :
    (ReqVal.list xs).pathsRead.length = (xs.map itemUnits).sum := by
  simp only [ReqVal.pathsRead]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : (itemPaths x).length = itemUnits x := by
      cases x <;> simp [itemPaths, itemUnits, amountPaths_length]
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih, hx]

/-- The readings of the paths of the items of a list, item by item. -/
theorem gvr_paths_split {R : Key → Nat → Prop} : ∀ {xs : List ReqVal} {ns : List Nat},
    List.Forall₂ R (xs.flatMap itemPaths) ns →
    ∃ nsl : List (List Nat),
      List.Forall₂ (fun x n => List.Forall₂ R (itemPaths x) n ∧ n.sum ≤ ns.sum) xs nsl ∧
      (nsl.map fun n => n.sum + n.length).sum = ns.sum + ns.length
  | [], ns, h => by
    simp only [List.flatMap_nil, List.forall₂_nil_left_iff] at h
    subst h
    exact ⟨[], .nil, rfl⟩
  | x :: xs, ns, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨na, nb, rfl, ha, hb⟩ := gvr_forall₂_split h
    obtain ⟨nsl, hall, hsum⟩ := gvr_paths_split hb
    have htail : List.Forall₂ (fun x n => List.Forall₂ R (itemPaths x) n ∧
        n.sum ≤ (na ++ nb).sum) xs nsl := by
      refine hall.imp fun x n hxn => ⟨hxn.1, ?_⟩
      have := hxn.2
      simp only [List.sum_append]
      omega
    refine ⟨na :: nsl, .cons ⟨ha, by simp⟩ htail, ?_⟩
    rw [List.map_cons, List.sum_cons, hsum, List.sum_append, List.length_append]
    omega

/-- An item of a list that has its shape reads the paths of an item. -/
theorem gvr_item_paths {c : Ctx} {d l : Nat} {E : Elem} {x : ReqVal}
    (h : Shape c d l (.elem E) x) : x.pathsRead = itemPaths x := by
  cases h <;> rfl

/-- What the readings of the items of a list need (`SeqKnown`), from what the reading of the list
has. -/
theorem gvr_list_known {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {es : List Entry}
    {I : Instance} {l : Nat} {E : Elem} {known : eval.given.KnownPaths} {xs : List ReqVal}
    {ns : List Nat} (hshape : Shape c I.definition l (.list E) (.list xs))
    (hstep : ReqStepRoom (.list xs)) (hnm : (ReqVal.list xs).Named)
    (hkn : KnownRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es)
      (Shape c I.definition l (.list E) (.list xs)) known (.list xs))
    (hns : List.Forall₂ (KnownReads heap known) (ReqVal.list xs).pathsRead ns)
    (hnsum : ns.sum ≤ pathsRoom) :
    ∃ bs, SeqKnown ctx heap c es I l E known bs xs ∧ bs.sum = ns.sum + ns.length := by
  obtain ⟨nsl, hall, hsum⟩ := gvr_paths_split (show List.Forall₂ _ (xs.flatMap itemPaths) ns from hns)
  refine ⟨nsl.map fun n => n.sum + n.length, ?_, hsum⟩
  intro k x hx
  have hmem := List.mem_of_getElem? hx
  have hsub : ReqVal.Sub x (.list xs) := .single (by simpa [ReqVal.parts] using hmem)
  have hsx : Shape c I.definition l (.elem E) x := by
    cases hshape with
    | list _ hi => exact hi x hmem
  have hg := given_forall₂_getElem? hall k
  rw [hx] at hg
  cases hn : nsl[k]? with
  | none => rw [hn] at hg; exact hg.elim
  | some n =>
    rw [hn] at hg
    refine ⟨hstep.sub hsub, ?_, (hkn.sub (y := x) (fun k' hk' => by
      have hk2 : k' ∈ x.pathsRead := hk'
      rw [gvr_item_paths hsx] at hk2
      show k' ∈ (ReqVal.list xs).pathsRead
      simp only [ReqVal.pathsRead, List.mem_flatMap]
      exact ⟨x, hmem, hk2⟩)).of_holds hshape, n, ?_, by omega, by simp [hn]⟩
    · cases hnm with
      | list hi => exact hi x hmem
    · rw [gvr_item_paths hsx]; exact hg.1

theorem helper_readsTop_proof (hRaise : GvRaise) (hShapeLeaf : GvShapeLeaf)
    (hShapeElem : GvShapeElem) (hShapeTop : GvShapeTop) (hAmount : Helper.readsAmountNamed)
    (hPrim : GvPrimOutSBounded) (hRU : GvRatioUnitSize) :
    Helper.readsTop := by
  intro ctx heap c memo es known s id Φ I l T rv ns hE hPd hSz hMem hS hrv hdim hstep hnm hkn hns
    hnsum hroom hcs
  obtain ⟨hP, hWP, hwf, hδ, hT⟩ := gvr_env_parts hE
  have hElem := helper_readsElem_proof hRaise hShapeLeaf hShapeElem hAmount hPrim hRU
  obtain ⟨rvR, hget⟩ := Lemma.Machine.reqValRep_node hrv
  unfold eval.given.reads_top
  rw [Lemma.Link.HeapSpec.vec_index_ok hget]
  simp only [bind_ok]
  obtain ⟨bsh, hb, hiff⟩ := hShapeTop ctx heap c memo es known _ s id rvR Φ I l T rv hE hMem hS hget
    hrv hnm hkn
  rw [hb]
  simp only [bind_ok]
  by_cases hbb : bsh = true
  · have hshape := hiff.mp hbb
    simp only [hbb, ↓reduceIte]
    obtain ⟨f, i, d, lb, ty⟩ := s
    cases ty with
    | Elem e =>
      have hty : TyRep (ir.syntax.Ty.Elem e) T := hS.2.2.2.2.2
      cases T with
      | elem E =>
        dsimp only
        rw [HeapSpec.copy_elem_ok]
        simp only [bind_ok]
        have hte : topCells rv = elemCells rv := by
          cases hshape <;> rfl
        rw [hte] at hroom ⊢
        exact hElem ctx heap c memo es known _ e id Φ I l (.elem E) E rv ns hE hPd hSz hMem hS hty
          hrv hdim hstep hnm hkn hns hnsum hroom hcs
      | list _ => simp [TyRep] at hty
      | keyed _ _ => simp [TyRep] at hty
    | List e =>
      have hty : TyRep (ir.syntax.Ty.List e) T := hS.2.2.2.2.2
      cases T with
      | list E =>
        have hel : ElemRep e E := hty
        have hdimE : GvDimElem E := hdim
        dsimp only
        have hshape0 := hshape
        cases hshape with
        | @list _ xs he hitemsShape =>
          cases hrv with
          | @list _ v _ h hit =>
            rw [hget] at h
            obtain rfl := Option.some.inj h
            dsimp only
            rw [HeapSpec.copy_elem_ok]
            simp only [bind_ok]
            have hself := hstep (.list xs) .refl
            obtain ⟨bs, hK, hbsum⟩ := gvr_list_known (ctx := ctx) (es := es) hshape0 hstep hnm hkn
              hns hnsum
            have hnl : ns.length ≤ stepRoom := by
              rw [← hns.length_eq]
              exact (gvr_paths_length xs).trans_le hself.2
            have hbs : bs.sum ≤ Usize.max := by omega
            rw [← hbsum]
            exact rsf_of_parts
              (fun st heap' hrun => (gvr_list_loop_sound hElem hE hPd hSz hMem hS hel hdimE hit
                hshape0 hK hbs hroom hself.1 hcs st heap' hrun).1)
              (gvr_list_loop_complete hElem hE hPd hSz hMem hS hel hdimE hit hshape0 hK hbs hroom
                hself.1 hcs)
        | @rowsInst dd n0 =>
          cases hrv with
          | @rows _ n' nl h hn' =>
            rw [hget] at h
            obtain rfl := Option.some.inj h
            dsimp only
            cases e with
            | Inst ds =>
              dsimp only
              have hset : SetRep ds {dd} := hel
              obtain ⟨u, hu, hud⟩ := gvr_set_single hset
              have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) ds
                  0#usize = ok u := Lemma.Link.HeapSpec.vec_index_ok (by simp [hu])
              rw [hidx]
              simp only [bind_ok]
              have hlt : dd < nameLimit := by
                have := hset.2.1 u.val (by simp [ids, hu])
                rw [hud] at this
                exact lt_of_lt_of_le this nodeLimit_room.2
              exact gvr_top_rows (gvInternAt_of hWP.1) hwf hcs hS ⟨hud, hlt⟩ hn' (hstep _ .refl) hroom
                (ReadsSup.rowsInst rfl)
                (fun M' rs' o' d => by
                  cases d with
                  | wrong hh => exact absurd Shape.rowsInst hh
                  | rowsInst hS' =>
                    have := Finset.singleton_inj.mp hS'
                    subst this
                    exact ⟨rfl, rfl⟩)
            | _ => simp [ElemRep] at hel
        | @rowsRow dd n0 =>
          cases hrv with
          | @rows _ n' nl h hn' =>
            rw [hget] at h
            obtain rfl := Option.some.inj h
            dsimp only
            cases e with
            | Row d0 =>
              dsimp only
              exact gvr_top_rows (gvInternAt_of hWP.1) hwf hcs hS ⟨hel.1, lt_of_lt_of_le hel.2 nodeLimit_room.2⟩ hn' (hstep _ .refl) hroom
                ReadsSup.rowsRow
                (fun M' rs' o' d => by
                  cases d with
                  | wrong hh => exact absurd Shape.rowsRow hh
                  | rowsRow => exact ⟨rfl, rfl⟩)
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
    rw [hbf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hn : ¬ Shape c I.definition l T rv := fun h => hbb (hiff.mpr h)
    have hcost : 4 ≤ topCells rv := gvr_top_ge rv
    unfold ReadRoom at hroom
    obtain ⟨o, heap', hr, hext, hlen', hcs', hwf', ho⟩ :=
      gvr_wrong hRaise hE hS (by omega) hcs
    rw [hr]
    exact rsf_const rfl hext hwf' hcs' (by omega) ho (.wrong hn)
      (fun M' rs' o' d => readsSup_unshaped hn d)

end Lemma.Link
