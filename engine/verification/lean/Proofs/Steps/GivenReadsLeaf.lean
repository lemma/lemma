module
public import Proofs.Steps.GivenReadsRatio
public import Proofs.Steps.KeyedBasics

/-! `reads_leaf`, the reading of a supplied value that is no range and no list. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

/-- The measure of the Rust element type of a member is a named one: its dimension is a `Vec` of
measures below `nameLimit` and exponents of an `i64`. -/
theorem gvr_measRep_named {m : ir.syntax.Meas} {M : Meas} (h : MeasRep m M) : M.Named := by
  cases m with
  | Ratio => cases M <;> simp_all [MeasRep, Meas.Named]
  | Dimension v =>
    cases M with
    | ratio => simp [MeasRep] at h
    | dimension d =>
      obtain ⟨-, hlt, hd⟩ := h
      refine ⟨fun k hk => ?_, fun k => ?_⟩
      · have hne : d k ≠ 0 := by simpa using hk
        rw [hd k] at hne
        cases hf : v.val.find? (fun p => p.1.val == k) with
        | none => simp [hf] at hne
        | some p =>
          have hm := List.mem_of_find?_eq_some hf
          have hk' : p.1.val = k := by simpa using List.find?_some hf
          rw [← hk']
          exact lt_of_lt_of_le (hlt p hm).1 measureLimit_le
      · rw [hd k]
        cases hf : v.val.find? (fun p => p.1.val == k) with
        | none => simp
        | some p =>
          simp only [Option.map_some, Option.getD_some]
          have := p.2.hmin
          have := p.2.hmax
          constructor <;> simp_all

theorem gvr_cost_ge (rv : ReqVal) : 4 ≤ leafCells rv := by
  cases rv <;> simp [leafCells] <;> omega

theorem gvr_reqval_get {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {i : Nat}
    {x : Ir.ReqVal} (h : ReqValRep vals heap i x) : ∃ r, vals[i]? = some r := by
  cases h <;> rename_i h' <;> exact ⟨_, h'⟩


theorem helper_readsLeaf_proof (hRaise : GvRaise) (hShapeLeaf : GvShapeLeaf)
    (hAmount : Helper.readsAmountNamed) (hPrim : GvPrimOutSBounded) (hRU : GvRatioUnitSize) :
    Helper.readsLeaf := by
  intro ctx heap c memo es known s e id Φ I l Tm E rv ns hE hPd hSz hMem hS hEl hnr hrv hstep hnm hkn
    hns hnsum hhelper hcs
  obtain ⟨hP, hWP, hwf, hδ, hT⟩ := gvr_env_parts hE
  have hcost := gvr_cost_ge rv
  have hroom := hhelper
  unfold ReadRoom at hroom
  have hlen : heap.cells.val.length + 2 ≤ Usize.max := by omega
  obtain ⟨rvR, hget⟩ := gvr_reqval_get hrv
  unfold eval.given.reads_leaf
  rw [gv_index_ok hget]
  simp only [bind_ok]
  obtain ⟨bsh, hb, hiff⟩ := hShapeLeaf ctx heap c memo es known _ s e id rvR Φ I l Tm E rv hE hMem hS hEl
    hnr hget hrv hnm hkn
  rw [hb]
  simp only [bind_ok]
  by_cases hbb : bsh = true
  · have hshape := hiff.mp hbb
    simp only [hbb, ↓reduceIte]
    cases hrv with
    | @bool _ b0 h =>
      rw [hget] at h
      obtain rfl := Option.some.inj h
      have hshape0 := hshape
      cases hshape
      obtain ⟨⟨i, heap1⟩, h1, hg, hv⟩ := s1_spec_exists (Lists.value_bool_spec heap b0 hwf hlen)
      simp only at hg hv
      dsimp only
      rw [h1]
      simp only [bind_ok, uncurry]
      refine rsf_const rfl hg.1 hg.2.1 (hg.2.2.2 hcs) (by have := hg.2.2.1; simp [leafCells]; omega)
        (.val hv) .bool ?_
      intro M' rs' o' d
      cases d with
      | wrong hh => exact absurd hshape0 hh
      | bool => exact ⟨rfl, rfl⟩
    | @num _ r q0 h hv hq =>
      rw [hget] at h
      obtain rfl := Option.some.inj h
      have hshape0 := hshape
      cases hshape with
      | number hfit =>
        dsimp only
        rw [rational_clone_eq]
        simp only [bind_ok]
        obtain ⟨⟨i, heap1⟩, h1, hg, hv'⟩ := s1_spec_exists
          (Lists.value_num_spec heap r q0 hwf hlen
            (Rational.valid_iff.mpr ⟨hv, by rw [hq]; exact hfit⟩) hq)
        simp only at hg hv'
        rw [h1]
        simp only [bind_ok, uncurry]
        refine rsf_const rfl hg.1 hg.2.1 (hg.2.2.2 hcs)
          (by have := hg.2.2.1; simp [leafCells]; omega) (.val hv') (.num hfit) ?_
        intro M' rs' o' d
        cases d with
        | wrong hh => exact absurd hshape0 hh
        | num _ => exact ⟨rfl, rfl⟩
    | @text _ v ps h hp =>
      rw [hget] at h
      obtain rfl := Option.some.inj h
      have hshape0 := hshape
      cases hshape with
      | text hl hs =>
        dsimp only
        obtain ⟨i, heap1, h1, hint, hrep⟩ := s1_value_text hwf hlen (alloc.vec.Vec.deref v) ps
          (by rw [deref_val]; exact hp)
        rw [h1]
        simp only [bind_ok, uncurry]
        have htl : (alloc.vec.Vec.deref v).val.length < nameLimit := by
          rw [s1_deref_val]
          cases hnm with
          | text _ hc => rw [← hp, List.length_map] at hc; exact hc
        refine rsf_const rfl hint.1 hint.2.1 (s1_small_of_interned hcs hint htl)
          (by have := hint.2.2.2.1; simp [leafCells]; omega) (.val hrep) (.text hshape0) ?_
        intro M' rs' o' d
        cases d with
        | wrong hh => exact absurd hshape0 hh
        | text _ => exact ⟨rfl, rfl⟩
    | @amount _ r v n fs h hv hq hf =>
      rw [hget] at h
      obtain rfl := Option.some.inj h
      have hshape0 := hshape
      cases hshape with
      | amount hfit hne hu hd =>
        dsimp only
        have hknT : KnownRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es) True known
            (.amount n fs) := fun k hk => by
          obtain ⟨q, i, kp, h1, h2, h3, h4⟩ := hkn k hk
          exact ⟨q, i, kp, h1, h2, h3, h4.1, h4.2.1, h4.2.2.1, fun _ => h4.2.2.2 hshape0⟩
        have hfsl : fs.length ≤ Usize.max / 64 := hstep _ .refl
        exact hAmount ctx heap c memo es known s r (alloc.vec.Vec.deref v) Φ I l Tm _ n fs ns hE hPd hSz hMem
          hS (Rational.valid_iff.mpr ⟨hv, by rw [hq]; exact hfit⟩) hq (by simpa using hf) hshape0
          (by
            cases e with
            | Measure m => exact gvr_measRep_named hEl
            | _ => exact absurd hEl (by simp [ElemRep]))
          hnm hknT hns hnsum hhelper hfsl hcs
    | @ratio _ r u n h hv hq =>
      rw [hget] at h
      obtain rfl := Option.some.inj h
      have hshape0 := hshape
      cases hshape with
      | ratio hfit =>
        dsimp only
        obtain ⟨o, heap', o0, hrun, hext, hlen', hcs', hwf', hrep, hmap⟩ :=
          gvr_ratio hPrim hRU hE hS (Rational.valid_iff.mpr ⟨hv, by rw [hq]; exact hfit⟩) hq
            (by omega) hcs
        rw [hrun]
        refine rsf_const rfl hext hwf' hcs' (by simp [leafCells]; omega) hrep
          (.ratio hshape0 hmap) ?_
        intro M' rs' o' d
        cases d with
        | wrong hh => exact absurd hshape0 hh
        | ratio _ ho' => exact ⟨rfl, Option.some.inj (ho'.symm.trans hmap)⟩
    | range h hx hy =>
      cases hshape with
      | range ha hb => exact absurd rfl (hnr _)
    | list h hi => cases hshape
    | rows h hn => cases hshape
  · have hbf : bsh = false := by simpa using hbb
    rw [hbf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hn : ¬ Shape c I.definition l (.elem E) rv := fun h => hbb (hiff.mpr h)
    obtain ⟨o, heap', hr, hext, hlen', hcs', hwf', ho⟩ :=
      gvr_wrong hRaise hE hS (by omega) hcs
    rw [hr]
    exact rsf_const rfl hext hwf' hcs' (by omega) ho (.wrong hn)
      (fun M' rs' o' d => readsSup_unshaped hn d)

end Lemma.Link
