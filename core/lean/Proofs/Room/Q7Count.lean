module
public import Proofs.Room.Q6Walk
import all Aeneas.Data.List.List

/-! `plan::room` (`query_room`), `count_of`: its walk with a stack is `Room.cntB`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

theorem resize_take' {α : Type} (l : List α) (n : Nat) (a : α) (h : n ≤ l.length) :
    l.resize n a = l.take n := by
  simp [List.resize, Nat.sub_eq_zero_of_le h]

theorem cnt_clone (c : plan.room.Cnt) : plan.room.Cnt.Insts.CoreCloneClone.clone c = ok c := rfl

/-- The item that the walk pushes for the next part: where the stack has a stale item, over it. -/
theorem put_at_spec (stack1 : alloc.vec.Vec plan.room.Part) (top : Usize) (g : plan.room.Part)
    (htl : top.val ≤ stack1.val.length) (hcap : stack1.val.length < Usize.max) :
    (if top < alloc.vec.Vec.len stack1 then
        (do
          let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            plan.room.Part) stack1 top
          ok (back g))
      else alloc.vec.Vec.push stack1 g) ⦃ r =>
      r.val.take (top.val + 1) = stack1.val.take top.val ++ [g] ∧
      r.val.length = max stack1.val.length (top.val + 1) ⦄ := by
  split
  · rename_i h
    have h' : top.val < stack1.val.length := (vec_len_lt stack1 top).mp h
    simp only [alloc.vec.Vec.index_mut_slice_index]
    rw [vec_idx_mut top (List.getElem?_eq_getElem h')]
    simp only [bind_ok]
    apply (spec_ok (stack1.set top g)).mpr
    rw [alloc.vec.Vec.set_val_eq]
    refine ⟨take_set_succ _ _ _ h', by simp; omega⟩
  · rename_i h
    have h' : ¬ top.val < stack1.val.length := fun h2 => h ((vec_len_lt stack1 top).mpr h2)
    have he : top.val = stack1.val.length := by omega
    step as ⟨s2, hs2⟩
    rw [hs2, he]
    simp

theorem needsL_map (e : Expr) (i : Nat) (h : needsL e i = false) : isMapE e = false := by
  cases e <;> simp_all [needsL, isMapE]

theorem opsRep_pop (ops : List plan.room.Cnt) (c : Cnt) (E : List Cnt) (h : OpsRep ops (c :: E)) :
    OpsRep (ops.take (ops.length - 1)) E := by
  unfold OpsRep at h ⊢
  rw [List.reverse_cons] at h
  have hl := h.length_eq
  simp only [List.length_append, List.length_reverse, List.length_singleton] at hl
  obtain ⟨l, x, rfl⟩ : ∃ l x, ops = l ++ [x] := by
    rcases List.eq_nil_or_concat ops with h0 | ⟨l, x, h1⟩
    · subst h0; simp at hl
    · exact ⟨l, x, by simpa using h1⟩
  have := (forall₂_concat_inv h).1
  simpa using this

theorem opsRep_push (ops : List plan.room.Cnt) (c : plan.room.Cnt) (C : Cnt) (E : List Cnt)
    (h : OpsRep ops E) (hc : CntRep c C) : OpsRep (ops ++ [c]) (C :: E) := by
  unfold OpsRep at h ⊢
  rw [List.reverse_cons]
  exact List.rel_append h (List.Forall₂.cons hc List.Forall₂.nil)

theorem idsOk_index (ids : List Usize) (f : plan.room.Part) (L : LFr) (h : IdsOk ids f L)
    (i : Nat) (hi : i < (nodeParts L.n).length) :
    ∃ u : Usize, ids[f.start.val + i]? = some u ∧ (nodeParts L.n)[i]? = some u.val := by
  unfold IdsOk at h
  have hi' : i < (((ids.drop f.start.val).take f.count.val).map (·.val)).length := by rw [h]; exact hi
  simp only [List.length_map] at hi'
  refine ⟨((ids.drop f.start.val).take f.count.val)[i], ?_, ?_⟩
  · rw [List.getElem_take, List.getElem_drop]
    exact List.getElem?_eq_getElem _
  · rw [← h, List.getElem?_map, List.getElem?_eq_getElem hi']
    rfl

/-- The measure of the walk: what is left of the items up to `top`. -/
def countM (nodes : List ir.program.Node) (stack : List plan.room.Part) (top : Nat) : Nat :=
  ((stack.take top).map (frameM nodes)).sum

/-- The loop of `count_of`. -/
theorem count_of_loop_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (N : Nat) (hin : PlanInputs rp ra P A) (rows : U128) (d : Usize)
    (low row arg : Slice (alloc.vec.Vec (Usize × plan.room.Cnt))) (E0 : Env)
    (henv : EnvRep rp ra P N ⟨rp, ra, rows, d, low, row, arg⟩ E0) (B : Nat) (hB : B ≤ 2 ^ 62)
    (e0 : Expr) (x0 : Ann) (conc : Bool) (ops : alloc.vec.Vec plan.room.Cnt)
    (ids : alloc.vec.Vec Usize) (vals : alloc.vec.Vec plan.room.Cnt)
    (stack : alloc.vec.Vec plan.room.Part) (top : Usize) (res : plan.room.Cnt)
    (hI : CInv P A N conc E0 rp ra B e0 x0 ops ids vals stack top res) :
    plan.room.count_of_loop zeroC rp.exprs.nodes rp.exprs.slots rp.definitions rp.measures rp.root
      ra rows d low row arg conc rp.exprs.nodes ra ops ids vals stack top res ⦃ r =>
      CntRep r (cntB P A N conc E0 e0 x0) ⦄ := by
  have hrep : P.Representable := hin.2.2.2.2.1
  have hwf : WfExprs rp.exprs.nodes.val := hin.2.1.1
  have hm64 := pl2_usize_max_64 hrep.1
  unfold plan.room.count_of_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.room.Cnt × alloc.vec.Vec Usize ×
        alloc.vec.Vec plan.room.Cnt × alloc.vec.Vec plan.room.Part × Usize × plan.room.Cnt) =>
      countM rp.exprs.nodes.val q.2.2.2.1.val q.2.2.2.2.1.val)
    (inv := fun q => CInv P A N conc E0 rp ra B e0 x0 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1
      q.2.2.2.2.2)
  · rintro ⟨ops, ids, vals, stack, top, res⟩ hI
    simp only at hI ⊢
    unfold plan.room.count_of_loop.body
    split
    · rename_i htp
      have htp' : 0 < top.val := by scalar_tac
      rcases hI with ⟨h0, -⟩ | ⟨-, pre, ft, Lt, hst, hfr, hvp, hvt, hch, hpw, hhd, hidl, hvl, hops,
        htl, hsl⟩
      · omega
      step as ⟨i3, hi3⟩
      have hst' : stack.val.take (i3.val + 1) = pre.map (·.1) ++ [ft] := by
        rw [show i3.val + 1 = top.val by omega]; exact hst
      obtain ⟨hft, hpre, hpl, hi3l⟩ := stack_top stack.val _ ft i3.val hst' (by omega)
      rw [vec_idx i3 hft]
      simp only [bind_ok]
      obtain ⟨hF, hFi⟩ := hfr (ft, Lt) (by simp)
      have hZ := items_length_le P A N conc E0 hrep _ hch (fun p hp => (hfr p hp).1)
      have hZs := items_start_le P A N conc E0 hrep pre (ft, Lt) hch (fun p hp => (hfr p hp).1)
      obtain ⟨hd, hhd1, hd0, hd1, hd2, hd3, hd4⟩ := hhd
      have hst0 := hZs hd hhd1
      simp only [List.length_append, List.length_singleton] at hZ
      simp only [hd0] at hst0
      have hc28 := hasExpr_parts_28 hrep hF.has
      have hcnt := hF.count
      have hpw' := List.pairwise_append.mp hpw
      have hbef : ∀ p ∈ pre, Before p (ft, Lt) := fun p hp => hpw'.2.2 p hp (ft, Lt) (by simp)
      have hc28' : ft.count.val ≤ 2 ^ 28 := by rw [hF.count]; exact hc28
      have hvs : ft.vals.val ≤ ft.start.val := hF.vs
      have hnc : ft.next.val ≤ ft.count.val := hF.next
      have hidsl : ids.val.length ≤ 2 ^ 57 := by
        have : 2 ^ 28 * pre.length ≤ 2 ^ 28 * 2 ^ 28 := Nat.mul_le_mul_left _ (by omega)
        rw [hidl]
        omega
      have hopsl : ops.val.length ≤ B + 2 ^ 57 + 1 := by
        have h1 : ops.val.length = (opsAfter P A N conc E0 ft Lt).length := by
          have := hops.length_eq; simpa using this
        have h2 := opsAfter_length P A N conc E0 ft Lt
        have h3 : Lt.ops.length ≤ B + ft.start.val := hF.opsl
        rw [h1]
        omega
      have hPR : List.Forall₂ (ExprRep rp.exprs.nodes.val) (nodeParts Lt.n) Lt.e.parts :=
        ExprRep.parts_rep hF.expr hF.node
      have hPRl : (nodeParts Lt.n).length = Lt.e.parts.length := hPR.length_eq
      have hcnt' : ft.count.val = Lt.e.parts.length := hF.count
      split
      · -- the next part
        rename_i hnx
        have hnx' : ft.next.val < ft.count.val := by scalar_tac
        step as ⟨i4, hi4⟩
        step with alloc.vec.Vec.index_mut_usize_spec stack i3 (by omega) as ⟨p, back, hp, hback⟩
        have hp' : p = ft := by rw [hp]; simpa [List.getElem?_eq_getElem hi3l] using hft
        subst back
        rw [hp']
        rw [vec_idx ft.expr hF.node]
        simp only [bind_ok]
        obtain ⟨b, hb, hbv⟩ := spec_ex (needs_part_spec hF.expr hF.node ft.next)
        rw [hb]
        simp only [bind_ok]
        subst hbv
        by_cases hneed : needsL Lt.e ft.next.val = true
        · simp only [hneed, ↓reduceIte]
          sorry
        · have hneed' : needsL Lt.e ft.next.val = false := by simpa using hneed
          simp only [hneed', Bool.false_eq_true, ↓reduceIte]
          have hvlen : vals.val.length < Usize.max := by omega
          step as ⟨vals1, hvals1⟩
          have hm := needsL_map _ _ hneed'
          have hpush : ft.pushed = false := by rw [hF.pushed, hm]; rfl
          have hpa : partsAt rp.exprs.nodes.val ft.expr.val = nodeParts Lt.n := by
            unfold partsAt; rw [hF.node]
          let ft2 : plan.room.Part := { ft with next := i4 }
          have hset : (stack.set i3 ft2).val.take top.val = pre.map (·.1) ++ [ft2] := by
            rw [alloc.vec.Vec.set_val_eq, show top.val = i3.val + 1 by omega]
            exact stack_set_take _ _ _ _ _ hst' hi3l
          refine ⟨Or.inr ⟨htp', pre, ft2, Lt, hset, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
          · intro q hq
            rcases List.mem_append.mp hq with hq | hq
            · exact hfr q (List.mem_append_left _ hq)
            · simp only [List.mem_singleton] at hq
              subst hq
              exact ⟨⟨hF.node, hF.expr, hF.ann, hF.has, hF.count, by simp only [ft2]; omega,
                by simp only [ft2]; rw [hpush, hm]; rfl, hF.vs, hF.opsl⟩, hFi⟩
          · intro q hq
            rw [hvals1]
            exact valsOk_append P A N conc E0 _ _ _ _ _ (hvp q hq)
          · intro k hk
            rw [hvals1]
            simp only [ft2] at hk ⊢
            by_cases hkl : k < ft.next.val
            · exact valsOk_append P A N conc E0 _ _ _ _ _ hvt k hkl
            · have hke : k = ft.next.val := by omega
              subst hke
              refine ⟨by simp; omega, ?_⟩
              rw [List.getElem_append_right (by omega)]
              simp only [show ft.vals.val + ft.next.val - vals.val.length = 0 by omega,
                List.getElem_cons_zero]
              unfold want
              rw [hneed']
              exact zeroC_rep
          · exact chain_last P A N conc E0 pre (ft, Lt) (ft2, Lt) hch rfl rfl rfl
          · exact pairwise_last pre (ft, Lt) (ft2, Lt) hpw rfl rfl
          · exact headOk_last E0 pre (ft, Lt) (ft2, Lt) e0 x0 ⟨hd, hhd1, hd0, hd1, hd2, hd3, hd4⟩
              rfl rfl rfl
          · exact hidl
          · rw [hvals1]; simp only [ft2, List.length_append, List.length_singleton]; omega
          · exact hops
          · simp; omega
          · simpa using hsl
          · unfold countM
            rw [hset, hst]
            simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
            have hnl : ft.next.val < (partsAt rp.exprs.nodes.val ft.expr.val).length := by
              rw [hpa, hPRl]; omega
            have := frameM_next rp.exprs.nodes.val ft ft2
              (partsAt rp.exprs.nodes.val ft.expr.val)[ft.next.val] rfl (by simp only [ft2]; omega)
              (List.getElem?_eq_getElem hnl)
            have := wt_pos (partsAt rp.exprs.nodes.val ft.expr.val)[ft.next.val]
            omega
      · -- the item is done
        rename_i hnx
        sorry
    · rename_i htp
      have htp' : top.val = 0 := by scalar_tac
      rcases hI with ⟨-, hres⟩ | ⟨h0, -⟩
      · simpa using hres
      · omega
  · exact hI

end Lemma.Link.RoomQ
