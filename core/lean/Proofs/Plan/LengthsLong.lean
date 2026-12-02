module
public import Specification.Link.Plan
public import Proofs.Plan.LengthsLongLean
public import Proofs.Plan.BoundSize

/-! `Decide.long`: the worklist of `Lengths::long` checks every expression of the evidence. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open Classical

theorem hasExpr_of_sub (P : Program) {e0 u : Expr} (h : P.HasExpr e0) (hu : u.Sub e0) :
    P.HasExpr u := by
  obtain ⟨D, hD, h⟩ := h
  refine ⟨D, hD, ?_⟩
  rcases h with ⟨m, hm, hs⟩ | ⟨t, ht, r, hr, hs⟩
  · exact Or.inl ⟨m, hm, Relation.ReflTransGen.trans hu hs⟩
  · rcases hs with hs | rfl
    · exact Or.inr ⟨t, ht, r, hr, Or.inl (Relation.ReflTransGen.trans hu hs)⟩
    · rcases Relation.ReflTransGen.cases_tail hu with rfl | ⟨b, -, hb⟩
      · exact Or.inr ⟨t, ht, r, hr, Or.inr rfl⟩
      · simp [Expr.parts] at hb

/-- The loop of `Lengths::long`. -/
theorem lm_long_loop (p : ir.program.Program) (an : ir.annotations.Annotations)
    (s : Slice plan.occurrences.Application) (rows : Usize)
    (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program) (A : Annotations)
    (N : Nat) (hw : WfAnnotations ra) (hP : ProgramRep rp P) (hann : AnnRep ra P A)
    (hl : LengthsRep ⟨p, an, s, rows⟩ rp ra P A N) (hrep : P.Representable)
    (d : Usize) (dl : Nat) (hd : NatRep d dl) (S : Nat) (hS : S ≤ 4294967295) (e0 : Expr)
    (hHas : P.HasExpr e0) (hsub : P.SubMembers dl e0) (L0 : LItem)
    (stack : alloc.vec.Vec plan.lengths.Item) (T : List LItem)
    (hT : List.Forall₂ (ItemRep rp ra) stack.val T) (hTsub : ∀ li ∈ T, li.expr.Sub e0)
    (hTbl : ∀ li ∈ T, li.2.2.1.length + annSize li.ann ≤ S)
    (hiff0 : LongItem P A N dl L0 ↔ ∀ li ∈ T, LongItem P A N dl li)
    (hsz0 : annSizes (T.map LItem.ann) = S) :
    plan.lengths.Lengths.long_loop0 p an s rows d an stack 0#usize ⦃ r =>
      r = true ↔ LongItem P A N dl L0 ⦄ := by
  have hl0 := hl
  obtain ⟨rfl, rfl, hxs, hrows⟩ := hl
  unfold plan.lengths.Lengths.long_loop0 plan.lengths.Lengths.long_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.lengths.Item × Usize) => S - q.2.val)
    (inv := fun q => ∃ T : List LItem, List.Forall₂ (ItemRep p an) q.1.val T ∧
      q.2.val ≤ T.length ∧ (∀ li ∈ T, li.expr.Sub e0) ∧
      (∀ li ∈ T, li.2.2.1.length + annSize li.ann ≤ S) ∧
      (LongItem P A N dl L0 ↔ ∀ li ∈ T.drop q.2.val, LongItem P A N dl li) ∧
      q.2.val + annSizes ((T.drop q.2.val).map LItem.ann) = S)
  · rintro ⟨cur, nx⟩ ⟨T, hT, hnx, hTsub, hTbl, hiff, hsz⟩
    simp only at hnx hiff hsz hT ⊢
    simp only [alloc.vec.Vec.index_slice_index]
    have hlen := hT.length_eq
    by_cases hlt : nx < alloc.vec.Vec.len cur
    · simp only [hlt, ↓reduceIte]
      have hlt' : nx.val < T.length := by have := (vec_len_lt cur nx).mp hlt; omega
      obtain ⟨li, hli⟩ : ∃ li, T[nx.val]? = some li := ⟨T[nx.val], by simp [hlt']⟩
      obtain ⟨it, hit, hrepi⟩ := forall₂_getElem?' hT hli
      rw [vec_idx nx hit]
      simp only [bind_ok]
      obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := hrepi
      have hli_mem : li ∈ T := List.mem_of_getElem? hli
      have hsubli := hTsub li hli_mem
      have hbli := hTbl li hli_mem
      have hHasli := hasExpr_of_sub P hHas hsubli
      have hmem : P.MembersOf dl li.expr := hsub _ hsubli
      have hpos := annSize_pos li.ann
      have hbl1 : (alloc.vec.Vec.deref it.bl).val.length + 1 ≤ Usize.max := by
        have := hr5.length_eq
        have := usize_max_ge_32
        simp only [Lemma.Proofs.deref_val]
        omega
      step with lm_binders_of_part (alloc.vec.Vec.deref it.bl) li.2.2.1 (by simpa using hr5) false
        hbl1 as ⟨v, hv⟩
      step as ⟨nx1, hnx1⟩
      obtain ⟨n, hn⟩ := PremNode_of_rep hr1
      rw [vec_idx it.expr hn]
      simp only [bind_ok]
      have hcnt : li.expr.parts.length < nameLimit := by
        obtain ⟨_, _, _, _, _, _, hcE, _⟩ := hrep.2.2.1
        exact (hcE li.expr hHasli).1
      have hfit := nodeParts_fit_of_counted hr1 hn hcnt
      obtain ⟨parts, hparts, hids⟩ := node_parts_ids n hfit
      rw [hparts]
      simp only [bind_ok]
      obtain ⟨i4, hi4, hi4v⟩ := hr2.parts_len
      rw [hi4]
      simp only [bind_ok]
      have hpr := ExprRep.parts_rep hr1 hn
      have hparts_rep : List.Forall₂ (ExprRep p.exprs.nodes.val) (ids parts) li.expr.parts := by
        rw [hids]; exact hpr
      have hplen : parts.val.length = li.expr.parts.length := by
        have := hparts_rep.length_eq; simpa [ids] using this
      have hdrop := drop_eq_cons T nx.val li hli
      have hli_drop : li ∈ T.drop nx.val := by rw [hdrop]; exact List.mem_cons_self ..
      have hnxS : nx.val < S := by
        rw [hdrop] at hsz
        simp only [List.map_cons, annSizes] at hsz
        have := annSize_pos li.ann
        omega
      have hLongLi : LongItem P A N dl L0 → LongItem P A N dl li := fun h =>
        (hiff.mp h) li hli_drop
      by_cases hne : (alloc.vec.Vec.len parts != i4) = true
      · simp only [hne, ↓reduceIte, spec_ok]
        constructor
        · intro h; exact absurd h (by simp)
        · intro h
          have hloc := ((long_iff P A N dl li).mp (hLongLi h)).1.1
          have heq : alloc.vec.Vec.len parts = i4 := by
            apply UScalar.eq_of_val_eq
            rw [alloc.vec.Vec.len_val, hi4v]
            exact hplen.trans hloc.symm
          exact absurd hne (by simp [heq])
      · simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hlen2 : li.ann.parts.length = li.expr.parts.length := by
          have h1 : alloc.vec.Vec.len parts = i4 := by simpa only [bne_iff_ne, ne_eq, not_not] using hne
          have h2 := congrArg (fun x : Usize => x.val) h1
          simp only [alloc.vec.Vec.len_val] at h2
          have h3 : parts.val.length = i4.val := h2
          exact hi4v.symm.trans (h3.symm.trans hplen)
        have hbl' : List.Forall₂ (fun (r : Usize) (n : Nat) => r.val = n) (alloc.vec.Vec.deref v).val
            li.2.2.1 := by
          simpa using hv
        have htl := lm_total_local ⟨p, an, s, rows⟩ p an P A N hw hP hann hl0 d dl hd it.frames li.1 hr3
          it.in_body it.ann li.ann hr2 hr1 hn hmem
        step with htl as ⟨b, hb⟩
        rw [hr4] at hb
        by_cases hbt : b = true
        · simp only [hbt, ↓reduceIte]
          have hls := lm_long_self ⟨p, an, s, rows⟩ p an P A N hw hP hann hl0 d dl hd
            (alloc.vec.Vec.deref v) li.2.2.1 hbl' it.ann li.ann hr2 hr1 hn hmem
          step with hls as ⟨b1, hb1⟩
          by_cases hb1t : b1 = true
          · simp only [hb1t, ↓reduceIte]
            obtain ⟨o, ho, hmatch⟩ := ExprRep.body_op_rep hr1 hn
            rw [ho]
            simp only [bind_ok]
            have hbody : o.isSome = li.expr.bodyOp?.isSome := by
              revert hmatch
              rcases o with _ | ⟨a, b⟩ <;> rcases hbo : li.expr.bodyOp? with _ | ⟨x, y⟩ <;> simp
            have hdb := long_drop_bound T nx.val li hli hlen2
            have hpush_s : cur.val.length + parts.val.length ≤ Usize.max := by
              have := usize_max_ge_32
              rw [hlen, hplen]
              have h2 : (T.drop nx.val).length = T.length - nx.val := by simp
              omega
            have hbl1' : v.val.length + 1 ≤ Usize.max := by
              have h1 := hv.length_eq
              have h2 := hr5.length_eq
              have h3 := hbl1
              simp only [Lemma.Proofs.deref_val] at h3
              simp at h1
              omega
            have hpush := lm_long_push p an hw it.ann li.ann hr2 it.frames li.1 hr3 it.in_body li.2.1
              hr4 v li.2.2.1 (by simpa using hv) parts li.expr hparts_rep o.isSome hbody hlen2 cur
              hpush_s hbl1'
            step with hpush as ⟨cur1, cs, hcur1, hcs⟩
            obtain ⟨hh1, hh2, hh3⟩ := long_step_lists T nx.val li hli hlen2
            refine ⟨⟨T ++ childrenOf li.1 li.2.1 li.2.2.1 li.expr li.ann, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
            · rw [hcur1]; exact List.rel_append hT hcs
            · simp only [List.length_append]; omega
            · intro c hc
              rcases List.mem_append.mp hc with h | h
              · exact hTsub c h
              · exact Relation.ReflTransGen.trans
                  (Relation.ReflTransGen.single (children_mem_expr _ _ _ _ _ c h)) hsubli
            · intro c hc
              rcases List.mem_append.mp hc with h | h
              · exact hTbl c h
              · have h1 := children_bl_length _ _ _ _ _ c h
                have h2 := annSize_child (children_mem_ann _ _ _ _ _ c h)
                omega
            · have hloc : LocOk P A N dl li := ⟨hlen2, hb.mp hbt, hb1.mp hb1t⟩
              rw [hnx1, hh2]
              constructor
              · intro h
                have hli' := (long_iff P A N dl li).mp (hLongLi h)
                intro y hy
                rcases List.mem_append.mp hy with hy | hy
                · exact (hiff.mp h) y (by rw [hdrop]; exact List.mem_cons_of_mem _ hy)
                · exact hli'.2 y hy
              · intro h
                apply hiff.mpr
                intro y hy
                rw [hdrop] at hy
                rcases List.mem_cons.mp hy with rfl | hy
                · exact (long_iff P A N dl y).mpr ⟨hloc, fun c hc => h c (List.mem_append_right _ hc)⟩
                · exact h y (List.mem_append_left _ hy)
            · rw [hnx1]; omega
            · rw [hnx1]; omega
          · simp only [hb1t, Bool.false_eq_true, ↓reduceIte, spec_ok]
            constructor
            · intro h; exact absurd h (by simp)
            · intro h
              have hloc := ((long_iff P A N dl li).mp (hLongLi h)).1.2
              exact hb1t (hb1.mpr hloc.2)
        · simp only [hbt, Bool.false_eq_true, ↓reduceIte, spec_ok]
          constructor
          · intro h; exact absurd h (by simp)
          · intro h
            have hloc := ((long_iff P A N dl li).mp (hLongLi h)).1.2
            exact hbt (hb.mpr hloc.1)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : T.length ≤ nx.val := by
        have : ¬ nx.val < cur.val.length := fun h => hlt ((vec_len_lt cur nx).mpr h)
        omega
      rw [List.drop_eq_nil_of_le hge] at hiff
      simpa using hiff
  · refine ⟨T, hT, by simp, hTsub, hTbl, ?_, by simpa using hsz0⟩
    simpa using hiff0

/-- `Lengths::long` is `Long`. -/
theorem Decide.long_proof : Decide.long := by
  intro rp ra P A lens N d expr frames a dl e x hin hHas hl hd hF he ha hmem
  obtain ⟨hprog, hwp, hann, hwa, hrep, harep⟩ := hin
  apply PremDecides_of_spec
  unfold plan.lengths.Lengths.long
  have hS := annSize_ref_le hwa ha
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new plan.lengths.Item)
    ({ expr, ann := a, frames, in_body := false, bl := alloc.vec.Vec.new Usize } :
      plan.lengths.Item) (by simp; scalar_tac) as ⟨stack, hstack⟩
  refine lm_long_loop lens.program lens.annotations lens.apps lens.rows rp ra P A N hwa hprog hann hl
    hrep d dl hd (annSize x) hS e hHas hmem (P.framesOf A N dl, false, [], e, x) stack
    [(P.framesOf A N dl, false, [], e, x)] ?_ ?_ ?_ ?_ ?_
  · rw [hstack]
    simp only [alloc.vec.Vec.new]
    refine List.Forall₂.cons ?_ List.Forall₂.nil
    exact ⟨he, ha, hF, rfl, List.Forall₂.nil⟩
  · intro li hli
    simp only [List.mem_singleton] at hli
    subst hli
    exact Relation.ReflTransGen.refl
  · intro li hli
    simp only [List.mem_singleton] at hli
    subst hli
    simp [LItem.ann]
  · simp [LongItem]
  · simp [annSizes, LItem.ann]

end Lemma.Link
