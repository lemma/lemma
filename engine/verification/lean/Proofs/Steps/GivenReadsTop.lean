module
public import Proofs.Steps.GivenReadsRows

/-! Package F2-C3: `reads_top`, the reading of a supplied value of the type of the member. -/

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
    (hd : NatRep definition dd) (hn : NatRep n nl)
    (hc32 : (ReqVal.rows nl).cost + 64 ≤ 2 ^ 32)
    (hroom : heap.cells.val.length + (ReqVal.rows nl).cost + 8 < Usize.max)
    (hD : ReadsSup c (Memo.ofEntries es) Φ I l T T (.rows nl) []
      (.val (.list ((List.range nl).map fun j =>
        Thunk.ready (.inst (.mk dd (I.path ++ [.label l, .position (j + 1)]) []))))))
    (hU : ∀ (M' : Memo) rs' o', ReadsSup c M' Φ I l T T (.rows nl) rs' o' → rs' = [] ∧
      o' = .val (.list ((List.range nl).map fun j =>
        Thunk.ready (.inst (.mk dd (I.path ++ [.label l, .position (j + 1)]) []))))) :
    ReadsSupAtF ctx heap c es Φ I l T T (.rows nl) (eval.given.rows_list heap s definition n) := by
  simp only [ReqVal.cost] at hc32 hroom
  obtain ⟨i, heap', hrun, hext, hwf', hcs', hlen, hval⟩ :=
    gvr_rows_list hI hwf hcs hS hd hn (by omega) (by omega)
  rw [hrun]
  refine rsf_const rfl hext hwf' hcs' (by simp only [ReqVal.cost]; omega) (.val hval) hD hU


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

theorem helper_readsTop_proof (hRaise : GvRaise) (hShapeLeaf : GvShapeLeaf)
    (hShapeElem : GvShapeElem) (hShapeTop : GvShapeTop) (hAmount : Helper.readsAmountNamed)
    (hPrim : GvPrimOutSBounded) (hRU : GvRatioUnitSize) :
    Helper.readsTop := by
  intro ctx heap c L memo es s id Φ I l T rv hE hPd hSz hMem hS hrv hdim hc32 hnm hroom hcs
  obtain ⟨hP, hWP, hwf, hδ, hT⟩ := gvr_env_parts hE
  have hcost := gvr_cost_ge rv
  have hElem := helper_readsElem_proof hRaise hShapeLeaf hShapeElem hAmount hPrim hRU
  obtain ⟨rvR, hget⟩ := gvr_reqval_get hrv
  unfold eval.given.reads_top
  rw [gv_index_ok hget]
  simp only [bind_ok]
  obtain ⟨bsh, hb, hiff⟩ := hShapeTop ctx heap c L memo es s id rvR Φ I l T rv hE hMem hS hget hrv hc32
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
        exact hElem ctx heap c L memo es _ e id Φ I l (.elem E) E rv hE hPd hSz hMem hS hty hrv hdim
          hc32 hnm hroom hcs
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
            exact rsf_of_parts
              (fun st heap' hrun => (gvr_list_loop_sound hElem hE hPd hSz hMem hS hel hdimE hit hshape0
                htot2 hn hall hnall hcs st heap' hrun).1)
              (gvr_list_loop_complete hElem hE hPd hSz hMem hS hel hdimE hit hshape0 htot2 hn hall hnall hcs)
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
                  0#usize = ok u := gv_index_ok (by simp [hu])
              rw [hidx]
              simp only [bind_ok]
              have hlt : dd < nameLimit := by
                have := hset.2.1 u.val (by simp [ids, hu])
                rwa [hud] at this
              exact gvr_top_rows (gvInternAt_of hWP.1) hwf hcs hS ⟨hud, hlt⟩ hn' hc32 hroom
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
              exact gvr_top_rows (gvInternAt_of hWP.1) hwf hcs hS hel hn' hc32 hroom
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
    obtain ⟨o, heap', hr, hext, hlen', hcs', hwf', ho⟩ :=
      gvr_wrong hRaise hE hS (by omega) hcs
    rw [hr]
    exact rsf_const rfl hext hwf' hcs' (by omega) ho (.wrong hn)
      (fun M' rs' o' d => readsSup_unshaped hn d)

end Lemma.Link
