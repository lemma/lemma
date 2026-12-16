module
public import Proofs.Plan.WidthInputs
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
          let (_, back) ← alloc.vec.Vec.index_mut_usize stack1 top
          ok (back g))
      else alloc.vec.Vec.push stack1 g) ⦃ r =>
      r.val.take (top.val + 1) = stack1.val.take top.val ++ [g] ∧
      r.val.length = max stack1.val.length (top.val + 1) ⦄ := by
  split
  · rename_i h
    have h' : top.val < stack1.val.length := (vec_len_lt stack1 top).mp h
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

theorem needsL_map (e : Expr) (i : Nat) (h : needsL e i = false) : bodyE e = false := by
  cases e <;> simp_all [needsL, bodyE]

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
    (i : Nat) (hi : i < (xnp L.c L.n).length) :
    ∃ u : Usize, ids[f.start.val + i]? = some u ∧ (xnp L.c L.n)[i]? = some u.val := by
  unfold IdsOk at h
  have hi' : i < (((ids.drop f.start.val).take f.count.val).map (·.val)).length := by rw [h]; exact hi
  simp only [List.length_map] at hi'
  refine ⟨((ids.drop f.start.val).take f.count.val)[i], ?_, ?_⟩
  · rw [List.getElem_take, List.getElem_drop]
    exact List.getElem?_eq_getElem _
  · rw [← h, List.getElem?_map, List.getElem?_eq_getElem hi']
    rfl

/-- Two lists related at each place: the elements at one place are related. -/
theorem f2_at {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' →
    ∀ {i : Nat} {a : α} {b : β}, l[i]? = some a → l'[i]? = some b → R a b
  | _, _, .nil, _, _, _, h, _ => by simp at h
  | _, _, .cons hr ht, i, _, _, h1, h2 => by
    cases i with
    | zero => simp at h1 h2; subst h1; subst h2; exact hr
    | succ i => simp at h1 h2; exact f2_at ht h1 h2

/-- The parts of an expression of a program are expressions of the program. -/
theorem hasExpr_partQ {P : Program} {e p : Expr} (h : P.HasExpr e) (hp : p ∈ e.parts) :
    P.HasExpr p := by
  obtain ⟨D, hD, h⟩ := h
  refine ⟨D, hD, ?_⟩
  rcases h with ⟨m, hm, hs⟩ | ⟨t, ht, r, hr, hs⟩
  · exact Or.inl ⟨m, hm, Relation.ReflTransGen.head hp hs⟩
  · rcases hs with hs | rfl
    · exact Or.inr ⟨t, ht, r, hr, Or.inl (Relation.ReflTransGen.head hp hs)⟩
    · simp [Expr.parts] at hp

/-- `count_parts`: `xnp`. -/
theorem count_parts_spec (n : ir.program.Node) (c : Bool) (h : (nodeParts n).length + 1 ≤ Usize.max) :
    plan.room.count_parts n c ⦃ r => ids r = xnp c n ⦄ := by
  unfold plan.room.count_parts
  obtain ⟨cp, hcp, hcpv⟩ := node_parts_ids n (by omega)
  rw [hcp]
  simp only [bind_ok]
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    simp [xnp, hcpv]
  · simp only [↓reduceIte]
    rw [counts_body_node]
    simp only [bind_ok]
    cases hm : bodyN n
    · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      simp [xnp, hm, hcpv]
    · simp only [↓reduceIte]
      obtain ⟨a, b, hab⟩ : ∃ a b, n = .Map a b ∨ n = .Product a b := by
        cases n <;> simp [bodyN] at hm
        · exact ⟨_, _, Or.inl rfl⟩
        · exact ⟨_, _, Or.inr rfl⟩
      rcases hab with rfl | rfl <;>
      (have hl : cp.val.length = 2 := by
         have := congrArg List.length hcpv; simpa [ids, nodeParts] using this
       have hb : cp.val[1]? = some b := by
         have := congrArg (fun l => l[1]?) hcpv
         simp only [ids, nodeParts, List.getElem?_map] at this
         rw [List.getElem?_eq_getElem (by omega)] at this ⊢
         simp only [Option.map_some, List.getElem?_cons_succ, List.getElem?_cons_zero,
           Option.some.injEq] at this
         exact congrArg some (UScalar.eq_of_val_eq this)
       have hcap : cp.val.length < Usize.max := by
         simp [nodeParts] at h; omega
       step as ⟨b1, hb1⟩
       step as ⟨r, hr⟩
       have hb1' : b1 = b := by
         rw [List.getElem?_eq_getElem (by omega)] at hb
         simp only [Option.some.injEq] at hb
         rw [hb1]; simpa using hb
       subst hb1'
       have : ids cp = [a.val, b1.val] := by simpa [nodeParts] using hcpv
       simp only [ids] at this ⊢
       rw [hr, List.map_append, this]
       simp [xnp, bodyN, nodeParts])

/-- The measure of the walk: what is left of the items up to `top`. -/
def countM (nodes : List ir.program.Node) (stack : List plan.room.Part) (top : Nat) : Nat :=
  ((stack.take top).map (frameM nodes)).sum

/-- The loop of `count_of`. -/
theorem count_of_loop_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (N : Nat) (hin : BudgetInputs rp ra P A) (rows : U128) (d : Usize)
    (low row arg : Slice (alloc.vec.Vec (Usize × plan.room.Cnt))) (E0 : Env)
    (henv : EnvRep rp ra P N ⟨rp, ra, rows, d, low, row, arg⟩ E0) (B : Nat) (hB : B ≤ 2 ^ 29)
    (e0 : Expr) (x0 : Ann) (conc : Bool) (ops : alloc.vec.Vec plan.room.Cnt)
    (ids : alloc.vec.Vec Usize) (vals : alloc.vec.Vec plan.room.Cnt)
    (stack : alloc.vec.Vec plan.room.Part) (top : Usize) (res : plan.room.Cnt)
    (hI : CInv P A N conc E0 rp ra B e0 x0 ops ids vals stack top res) :
    plan.room.count_of_loop zeroC rp.exprs.nodes rp.exprs.slots rp.definitions rp.measures rp.root
      ra rows d low row arg rp.exprs.nodes ra ops ids vals stack top res ⦃ r =>
      CntRep r (cntB P A N conc E0 e0 x0) ⦄ := by
  have hrep : Walkable P := hin.2.2.2.2.1
  have hwf : WfExprs rp.exprs.nodes.val := hin.2.1.1
  have hword : 4294967295 ≤ Usize.max := by scalar_tac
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
      simp only [List.length_map] at hpl
      rw [vec_idx i3 hft]
      simp only [bind_ok]
      obtain ⟨hF, hFi⟩ := hfr (ft, Lt) (by simp)
      have hZ := items_length_le P A N E0 hrep _ hch (fun p hp => (hfr p hp).1)
      have hZs := items_start_le P A N E0 pre (ft, Lt) hch (fun p hp => (hfr p hp).1)
      obtain ⟨hd, hhd1, hd0, hd1, hd2, hd3, hd4, hd5⟩ := hhd
      have hst0 := hZs hd hhd1
      simp only [List.length_append, List.length_singleton] at hZ
      simp only [hd0] at hst0
      have hc28 := xparts_len_28 (c := Lt.c) (hasExpr_parts_28 hrep hF.has)
      have hcnt := hF.count
      have hpw' := List.pairwise_append.mp hpw
      have hbef : ∀ p ∈ pre, Before p (ft, Lt) := fun p hp => hpw'.2.2 p hp (ft, Lt) (by simp)
      have hc28' : ft.count.val ≤ 2 ^ 28 := by rw [hF.count]; exact hc28
      have hvs : ft.vals.val ≤ ft.start.val := hF.vs
      have hnc : ft.next.val ≤ ft.count.val := hF.next
      have hspace : 4 * pathSlots (pre.map (·.2.e)) ≤ Usize.max := by
        have hchain : (pre.map (·.2.e)).IsChain (fun a b => b ∈ a.parts) :=
          List.isChain_map_of_isChain _ (fun p q h => linked_parts P A N E0 h) hch.left_of_append
        have hhas : ∀ e ∈ pre.map (·.2.e), P.HasExpr e := by
          intro e he
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
          exact (hfr p (List.mem_append_left _ hp)).1.has
        exact pathSlots_bound (hrep.1) _ hchain hhas
          (by rw [List.length_map]; omega) (fun e he => hasExpr_parts_28 hrep (hhas e he))
      have hidsl : 2 * ids.val.length ≤ Usize.max + 2 ^ 29 := by rw [hidl]; omega
      have hopsl : ops.val.length ≤ B + ids.val.length + 1 := by
        have h1 : ops.val.length = (opsAfter P A N E0 ft Lt).length := by
          have := hops.length_eq; simpa using this
        have h2 := opsAfter_length P A N E0 ft Lt
        have h3 : Lt.ops.length ≤ B + ft.start.val := hF.opsl
        rw [h1]
        omega
      have hPR : List.Forall₂ (ExprRep rp.exprs.nodes.val) (xnp Lt.c Lt.n) (xparts Lt.c Lt.e) :=
        xparts_rep hF.expr hF.node Lt.c
      have hPRl : (xnp Lt.c Lt.n).length = (xparts Lt.c Lt.e).length := hPR.length_eq
      have hcnt' : ft.count.val = (xparts Lt.c Lt.e).length := hF.count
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
          have hi4v : i4.val = ft.next.val + 1 := by scalar_tac
          let ft2 : plan.room.Part :=
            { ft with next := i4, pushed := (bodyE Lt.e && decide (2 ≤ i4.val)) }
          have hft2 : ft2 = { ft with next := i4, pushed := (bodyE Lt.e && decide (2 ≤ i4.val)) } :=
            rfl
          have hlt0 : ft.next.val < (xparts Lt.c Lt.e).length := by omega
          apply spec_bind (Pₘ := fun (q : alloc.vec.Vec plan.room.Cnt × alloc.vec.Vec plan.room.Part) =>
            q.2.val = stack.val.set i3.val ft2 ∧ OpsRep q.1.val (opsAfter P A N E0 ft2 Lt) ∧
              q.1.val.length ≤ ops.val.length + 1)
          · have hops0 : OpsRep ops.val (opsAfter P A N E0 ft Lt) := hops
            split
            · rename_i h1
              have h1' : ft.next.val = 1 := by
                have := congrArg UScalar.val h1; simpa using this
              rw [counts_body_spec hF.expr hF.node]
              simp only [bind_ok]
              split
              · rename_i hmap
                obtain ⟨hl0, hr0⟩ := hvt 0 (by omega)
                simp only [Nat.add_zero] at hl0 hr0
                rw [vec_idx ft.vals (List.getElem?_eq_getElem hl0)]
                simp only [bind_ok]
                have hvlen : ops.val.length < Usize.max := by omega
                step as ⟨ops2, hops2⟩
                have hsi : (stack.set i3 { ft with next := i4 }).val[i3.val]? =
                    some { ft with next := i4 } := by
                  rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self hi3l]
                rw [vec_idx_mut i3 hsi]
                simp only [bind_ok]
                apply (spec_ok _).mpr
                have hpf : ft.pushed = false := by rw [hF.pushed, h1']; simp
                have hpt : ft2.pushed = true := by simp only [ft2, hi4v, h1', hmap]; decide
                refine ⟨?_, ?_, ?_⟩
                · simp only [alloc.vec.Vec.set_val_eq, List.set_set]
                  congr 1
                  simp only [ft2, hi4v, h1', hmap]
                  rfl
                · rw [hops2]
                  unfold opsAfter
                  simp only [hpt, ↓reduceIte]
                  unfold opsAfter at hops0
                  simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hops0
                  refine opsRep_push _ _ _ _ hops0 ?_
                  have hn0 : needsL Lt.e 0 = true := by
                    cases he : Lt.e <;> rw [he] at hmap <;> simp [bodyE] at hmap <;> simp [needsL]
                  have hw : want P A N E0 Lt 0 = partB P A N Lt.c (envOf E0 Lt) Lt.e Lt.x 0 := by
                    unfold want
                    simp only [hn0, ↓reduceIte]
                    exact kidB_eq_partB P A N Lt.c _ _ _ _ (fun h => by rcases h.2 with h | h <;> omega)
                  rw [← hw]; exact hr0
                · rw [hops2]; simp
              · rename_i hmap
                simp only [spec_ok]
                have hmap' : bodyE Lt.e = false := by simpa using hmap
                refine ⟨?_, ?_, le_refl _ |>.trans (by omega)⟩
                · rw [alloc.vec.Vec.set_val_eq]
                  congr 1
                  simp only [ft2, hmap', Bool.false_and]
                  rw [hF.pushed, hmap']; rfl
                · have : ft2.pushed = ft.pushed := by
                    simp only [ft2, hmap', Bool.false_and]; rw [hF.pushed, hmap']; rfl
                  unfold opsAfter at hops0 ⊢
                  rw [this]; exact hops0
            · rename_i h1
              have h1' : ft.next.val ≠ 1 := by
                intro h; apply h1; scalar_tac
              simp only [spec_ok]
              have : ft2.pushed = ft.pushed := by
                simp only [ft2, hi4v]; rw [hF.pushed]
                cases bodyE Lt.e <;> simp; omega
              refine ⟨?_, ?_, by omega⟩
              · rw [alloc.vec.Vec.set_val_eq]
                congr 1
                simp only [ft2] at this ⊢; rw [this]
              · unfold opsAfter at hops0 ⊢
                rw [this]; exact hops0
          · rintro ⟨ops1, stack1⟩ ⟨hs1, ho1, hol1⟩
            have hsl1 : stack1.val.length = stack.val.length := by rw [hs1]; simp
            apply spec_bind (Pₘ := fun ag => ag = (bodyE Lt.e && decide (ft.next.val = 2)))
            · rw [counts_body_spec hF.expr hF.node]
              split
              · rename_i h2
                have : ft.next.val = 2 := by have := congrArg UScalar.val h2; simpa using this
                simp [this]
              · rename_i h2
                have : ft.next.val ≠ 2 := by intro h; apply h2; scalar_tac
                simp [this]
            rintro ag rfl
            step as ⟨i5, hi5⟩
            obtain ⟨u, hu, hu'⟩ := idsOk_index ids.val ft Lt hFi ft.next.val (by omega)
            rw [vec_idx i5 (by rw [hi5]; exact hu)]
            simp only [bind_ok]
            apply spec_bind (Pₘ := fun cc => cc = xc Lt.c Lt.e ft.next.val)
            · rw [hF.conc]
              cases Lt.c <;> simp [xc]
            rintro cc rfl
            obtain ⟨ce, hce⟩ : ∃ ce, (xparts Lt.c Lt.e)[ft.next.val]? = some ce :=
              ⟨_, List.getElem?_eq_getElem hlt0⟩
            have hcrep : ExprRep rp.exprs.nodes.val u.val ce := f2_at hPR hu' hce
            obtain ⟨nc, hnc⟩ := exprRep_node hcrep
            rw [vec_idx u hnc]
            simp only [bind_ok]
            have hchas : P.HasExpr ce := hasExpr_partQ hF.has (mem_xparts (List.mem_of_getElem? hce))
            have hcPR0 := ExprRep.parts_rep hcrep hnc
            have hncl : (nodeParts nc).length ≤ 2 ^ 28 := by
              rw [hcPR0.length_eq]; exact hasExpr_parts_28 hrep hchas
            have hcPR := xparts_rep hcrep hnc (xc Lt.c Lt.e ft.next.val)
            step with count_parts_spec nc _ (by omega) as ⟨cp, hcpv⟩
            have hcpl : cp.val.length = (xnp (xc Lt.c Lt.e ft.next.val) nc).length := by
              rw [← hcpv]; simp [Lemma.Link.ids]
            have hcpl28 : cp.val.length ≤ 2 ^ 28 + 1 := by
              have := xnp_len (xc Lt.c Lt.e ft.next.val) nc; omega
            apply spec_bind (Pₘ := fun j : Usize => j.val = xidx Lt.e ft.next.val)
            · split
              · rename_i hag
                simp only [spec_ok]
                unfold xidx; simp only [hag, ↓reduceIte]; rfl
              · rename_i hag
                simp only [spec_ok]
                unfold xidx; simp only [hag, ↓reduceIte, Bool.false_eq_true]
            intro i6 hi6
            step with part_or_default_spec ra hin.2.2.2.1 ft.ann Lt.x hF.ann i6 as ⟨ar, har⟩
            rw [hi6] at har
            step with extend_usize_spec ids (alloc.vec.Vec.deref cp) (by simp; omega) as ⟨ids1, hids1⟩
            let g : plan.room.Part := ⟨u, ar, alloc.vec.Vec.len ids, alloc.vec.Vec.len cp, 0#usize,
              alloc.vec.Vec.len vals, false, xc Lt.c Lt.e ft.next.val⟩
            step with put_at_spec stack1 top g (by omega) (by omega) as ⟨stack2, hs2a, hs2b⟩
            step as ⟨top1, htop1⟩
            let Lg : LFr := ⟨opsAfter P A N E0 ft2 Lt, ce, Lt.x.parts.getD (xidx Lt.e ft.next.val) default,
              nc, xc Lt.c Lt.e ft.next.val⟩
            have hgs : g.start.val = ft.start.val + ft.count.val := by
              show (alloc.vec.Vec.len ids).val = _
              rw [alloc.vec.Vec.len_val]; simp only [alloc.vec.Vec.length]; omega
            have hgv : g.vals.val = ft.vals.val + ft.next.val := by
              show (alloc.vec.Vec.len vals).val = _
              rw [alloc.vec.Vec.len_val]; simp only [alloc.vec.Vec.length]; omega
            have hgc : g.count.val = (xparts Lg.c ce).length := by
              show (alloc.vec.Vec.len cp).val = _
              rw [alloc.vec.Vec.len_val]; simp only [alloc.vec.Vec.length]; rw [hcpl, hcPR.length_eq]
            have hFg : FrOk P rp ra B g Lg :=
              ⟨hnc, hcrep, har, hchas, hgc, by simp [g], by simp [g], by show g.vals.val ≤ g.start.val; omega,
                by
                  have h2 := opsAfter_length P A N E0 ft2 Lt
                  have h3 : Lt.ops.length ≤ B + ft.start.val := hF.opsl
                  show (opsAfter P A N E0 ft2 Lt).length ≤ B + g.start.val
                  omega, rfl⟩
            have hFt2 : FrOk P rp ra B ft2 Lt :=
              ⟨hF.node, hF.expr, hF.ann, hF.has, hF.count, by simp only [ft2]; omega, rfl, hF.vs,
                hF.opsl, hF.conc⟩
            have hlink : Linked P A N E0 (ft2, Lt) (g, Lg) := by
              refine ⟨by simp only [ft2]; omega, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩ <;>
                simp only [ft2, hi4v, Nat.add_sub_cancel]
              · exact hneed
              · exact hce
              · rfl
              · exact hgs
              · exact hgv
              · rfl
            have hch2 : ((pre ++ [(ft2, Lt)]) ++ [(g, Lg)]).IsChain (Linked P A N E0) := by
              rw [List.isChain_append]
              refine ⟨chain_last P A N E0 pre (ft, Lt) (ft2, Lt) hch rfl rfl rfl,
                List.isChain_singleton _, ?_⟩
              intro a ha b hb
              simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
                Option.mem_def, Option.some.injEq, List.head?_cons] at ha hb
              subst ha; subst hb; exact hlink
            have hfr2 : ∀ p ∈ (pre ++ [(ft2, Lt)]) ++ [(g, Lg)], FrOk P rp ra B p.1 p.2 := by
              intro q hq
              simp only [List.mem_append, List.mem_singleton] at hq
              rcases hq with (hq | hq) | hq
              · exact (hfr q (List.mem_append_left _ hq)).1
              · subst hq; exact hFt2
              · subst hq; exact hFg
            have hlen2 := items_length_le P A N E0 hrep _ hch2 hfr2
            simp only [List.length_append, List.length_singleton] at hlen2
            refine ⟨Or.inr ⟨by omega, pre ++ [(ft2, Lt)], g, Lg, ?_, ?_, ?_, ?_, hch2, ?_, ?_, ?_, ?_, ?_,
              ?_, ?_⟩, ?_⟩
            · rw [htop1, hs2a, hs1, show top.val = i3.val + 1 by omega]
              rw [stack_set_take _ _ _ _ _ hst' hi3l]
              simp
              rfl
            · intro q hq
              refine ⟨hfr2 q hq, ?_⟩
              rw [hids1]
              simp only [List.mem_append, List.mem_singleton] at hq
              rcases hq with (hq | hq) | hq
              · refine idsOk_append _ _ _ _ (hfr q (List.mem_append_left _ hq)).2 ?_
                have := (hbef q hq).1
                dsimp only at this ⊢
                omega
              · subst hq
                exact idsOk_append _ _ _ _ hFi (by show ft.start.val + ft.count.val ≤ _; omega)
              · subst hq
                unfold IdsOk
                show ((((ids.val ++ (alloc.vec.Vec.deref cp).val).drop
                  (alloc.vec.Vec.len ids).val).take (alloc.vec.Vec.len cp).val).map (·.val)) =
                  xnp (xc Lt.c Lt.e ft.next.val) nc
                simp only [alloc.vec.Vec.len_val]
                rw [show (alloc.vec.Vec.deref cp).val = cp.val by simp [alloc.vec.Vec.deref, Slice.from_val], List.drop_left,
                  List.take_length]
                exact hcpv
            · intro q hq
              simp only [List.mem_append, List.mem_singleton] at hq
              rcases hq with hq | hq
              · exact hvp q hq
              · subst hq
                exact valsOk_congr P A N E0 _ ft ft2 Lt _ _ hvt rfl (by simp only [ft2]; omega)
            · intro k hk; simp [g] at hk
            · rw [List.pairwise_append]
              refine ⟨pairwise_last pre (ft, Lt) (ft2, Lt) hpw rfl rfl, List.pairwise_singleton _ _, ?_⟩
              intro a ha b hb
              simp only [List.mem_singleton] at hb
              subst hb
              simp only [List.mem_append, List.mem_singleton] at ha
              rcases ha with ha | ha
              · obtain ⟨hb1, hb2⟩ := hbef a ha
                simp only at hb1 hb2
                exact ⟨show a.1.start.val + a.1.count.val ≤ g.start.val by omega,
                  show a.1.vals.val + (a.1.next.val - 1) ≤ g.vals.val by omega⟩
              · subst ha
                exact ⟨by show ft.start.val + ft.count.val ≤ g.start.val; omega,
                  by show ft.vals.val + (i4.val - 1) ≤ g.vals.val; omega⟩
            · exact headOk_append E0 _ _ e0 x0
                (headOk_last E0 pre (ft, Lt) (ft2, Lt) e0 x0 ⟨hd, hhd1, hd0, hd1, hd2, hd3, hd4, hd5⟩ rfl rfl rfl)
            · rw [hids1]; simp only [List.length_append, g, alloc.vec.Vec.len_val]; simp
            · simp [g]
            · unfold opsAfter; simpa [g] using ho1
            · rw [hs2b]; omega
            · rw [hs2b, hsl1, Nat.max_le]; exact ⟨hsl, by omega⟩
            · unfold countM
              rw [htop1, hs2a, hs1, show top.val = i3.val + 1 by omega,
                stack_set_take _ _ _ _ _ hst' hi3l, hst']
              simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
              have hpa : partsAt rp.exprs.nodes.val ft.expr.val ft.conc = xnp Lt.c Lt.n := by
                unfold partsAt; rw [hF.node, hF.conc]
              have h1 : frameM rp.exprs.nodes.val ft = frameM rp.exprs.nodes.val ft2 + 2 * wt u.val :=
                frameM_next rp.exprs.nodes.val ft ft2 u.val rfl rfl (by simp only [ft2]; omega)
                (by rw [hpa]; exact hu')
              have h2 : frameM rp.exprs.nodes.val g < 2 * wt u.val :=
                frameM_new rp.exprs.nodes.val hwf g u.val nc rfl rfl hnc (by
                  show (xnp (xc Lt.c Lt.e ft.next.val) nc).length ≤ _
                  rw [← hcpl]; scalar_tac)
              simp only [g] at h2
              omega
        · have hneed' : needsL Lt.e ft.next.val = false := by simpa using hneed
          simp only [hneed', Bool.false_eq_true, ↓reduceIte]
          have hvlen : vals.val.length < Usize.max := by omega
          step as ⟨vals1, hvals1⟩
          have hm := needsL_map _ _ hneed'
          have hpush : ft.pushed = false := by rw [hF.pushed, hm]; rfl
          have hpa : partsAt rp.exprs.nodes.val ft.expr.val ft.conc = xnp Lt.c Lt.n := by
            unfold partsAt; rw [hF.node, hF.conc]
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
                by simp only [ft2]; rw [hpush, hm]; rfl, hF.vs, hF.opsl, hF.conc⟩, hFi⟩
          · intro q hq
            rw [hvals1]
            exact valsOk_append P A N E0 _ _ _ _ _ (hvp q hq)
          · intro k hk
            rw [hvals1]
            simp only [ft2] at hk ⊢
            by_cases hkl : k < ft.next.val
            · exact valsOk_append P A N E0 _ _ _ _ _ hvt k hkl
            · have hke : k = ft.next.val := by omega
              subst hke
              refine ⟨by simp; omega, ?_⟩
              rw [List.getElem_append_right (by omega)]
              simp only [show ft.vals.val + ft.next.val - vals.val.length = 0 by omega,
                List.getElem_cons_zero]
              unfold want
              rw [hneed']
              exact zeroC_rep
          · exact chain_last P A N E0 pre (ft, Lt) (ft2, Lt) hch rfl rfl rfl
          · exact pairwise_last pre (ft, Lt) (ft2, Lt) hpw rfl rfl
          · exact headOk_last E0 pre (ft, Lt) (ft2, Lt) e0 x0 ⟨hd, hhd1, hd0, hd1, hd2, hd3, hd4, hd5⟩
              rfl rfl rfl
          · exact hidl
          · rw [hvals1]; simp only [ft2, List.length_append, List.length_singleton]; omega
          · exact hops
          · simp; omega
          · simpa using hsl
          · unfold countM
            rw [hset, hst]
            simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
            have hnl : ft.next.val < (partsAt rp.exprs.nodes.val ft.expr.val ft.conc).length := by
              rw [hpa, hPRl]; omega
            have := frameM_next rp.exprs.nodes.val ft ft2
              (partsAt rp.exprs.nodes.val ft.expr.val ft.conc)[ft.next.val] rfl rfl
              (by simp only [ft2]; omega) (List.getElem?_eq_getElem hnl)
            have := wt_pos (partsAt rp.exprs.nodes.val ft.expr.val ft.conc)[ft.next.val]
            omega
      · -- the item is done
        rename_i hnx
        have hnx' : ft.next.val = ft.count.val := by
          have : ¬ ft.next.val < ft.count.val := by scalar_tac
          omega
        apply spec_bind (Pₘ := fun (o : alloc.vec.Vec plan.room.Cnt) => OpsRep o.val Lt.ops)
        · split
          · rename_i hpu
            have hpu' : ft.pushed = true := by simpa using hpu
            unfold opsAfter at hops
            simp only [hpu', ↓reduceIte] at hops
            have hl1 : 1 ≤ ops.val.length := by
              have := hops.length_eq; simp at this; omega
            step as ⟨i4, hi4⟩
            have hi4' : i4.val = ops.val.length - 1 := by scalar_tac
            step with alloc.vec.Vec.resize_spec plan.room.Cnt.Insts.CoreCloneClone ops i4 zeroC (cnt_clone zeroC) as ⟨o, ho⟩
            rw [ho, resize_take' _ _ _ (by omega), hi4']
            exact opsRep_pop _ _ _ hops
          · rename_i hpu
            have hpu' : ft.pushed = false := by simpa using hpu
            simp only [spec_ok]
            unfold opsAfter at hops
            simpa [hpu'] using hops
        · intro ops1 hops1
          rw [vec_idx ft.expr hF.node]
          simp only [bind_ok]
          have hK : KidsRep vals.val ft.vals.val Lt.e (kidB P A N Lt.c (envOf E0 Lt) Lt.e Lt.x) := by
            intro i hi hn
            have := parts_le_xparts Lt.c Lt.e
            obtain ⟨h1, h2⟩ := hvt i (by omega)
            refine ⟨h1, ?_⟩
            unfold want at h2
            simp only [hn, ↓reduceIte] at h2
            exact h2
          have henv' : EnvRep rp ra P N ⟨rp, ra, rows, d, low, row, arg⟩ (envOf E0 Lt) :=
            ⟨henv.prog, henv.ann, henv.rows, henv.d, henv.dlt, henv.low, henv.row, henv.arg,
              henv.proj⟩
          have hK2 : Lt.c = true → bodyE Lt.e = true →
              ∃ h : ft.vals.val + 2 < (alloc.vec.Vec.deref vals).val.length,
                CntRep (alloc.vec.Vec.deref vals).val[ft.vals.val + 2]
                  (kidB P A N Lt.c (envOf E0 Lt) Lt.e Lt.x 2) := by
            intro hc hm
            obtain ⟨l, b, he | he⟩ := bodyE_cases hm <;>
            (have h3 : (xparts Lt.c Lt.e).length = 3 := by
               rw [he, hc]; simp [xparts, bodyE, Expr.parts]
             obtain ⟨h1, h2⟩ := hvt 2 (by omega)
             refine ⟨by simpa [alloc.vec.Vec.deref, Slice.from_val] using h1, ?_⟩
             unfold want at h2
             rw [he] at h2 ⊢
             simpa [needsL, alloc.vec.Vec.deref, Slice.from_val] using h2)
          rw [hF.conc]
          step with node_count_spec rp ra P A N hin _ (envOf E0 Lt) henv' (alloc.vec.Vec.deref ops1)
            (by simpa [alloc.vec.Vec.deref, Slice.from_val, envOf] using hops1) hF.node hF.expr ft.ann
            Lt.x hF.ann (alloc.vec.Vec.deref vals) ft.vals _
            (by simpa [alloc.vec.Vec.deref, Slice.from_val] using hK) Lt.c hK2
            as ⟨value, hvalue⟩
          rw [← cntB_unfold] at hvalue
          step with alloc.vec.Vec.resize_spec plan.room.Cnt.Insts.CoreCloneClone vals ft.vals zeroC (cnt_clone zeroC) as ⟨vals1, hvals1⟩
          step with alloc.vec.Vec.resize_spec core.clone.CloneUsize ids ft.start 0#usize (by rfl) as ⟨ids1, hids1⟩
          rw [resize_take' _ _ _ (by omega)] at hvals1
          rw [resize_take' _ _ _ (by omega)] at hids1
          have hcm : 1 ≤ countM rp.exprs.nodes.val stack.val top.val - countM rp.exprs.nodes.val stack.val i3.val := by
            unfold countM
            rw [show top.val = i3.val + 1 by omega, hst', hpre]
            simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
            have := frameM_pos rp.exprs.nodes.val ft
            omega
          split
          · rename_i hi30
            have hi30' : i3.val = 0 := by scalar_tac
            have hpre0 : pre = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hpre0
            simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hhd1
            subst hhd1
            simp only [spec_ok]
            refine ⟨Or.inl ⟨hi30', ?_⟩, ?_⟩
            · rw [← hd2, ← hd3, ← hd5, ← envOf_head E0 _ hd4]
              exact hvalue
            · have : countM rp.exprs.nodes.val stack.val i3.val = 0 := by
                unfold countM; rw [hi30']; simp
              omega
          · rename_i hi30
            have hi30' : 0 < i3.val := by
              have : i3.val ≠ 0 := fun h => hi30 (by scalar_tac)
              omega
            obtain ⟨pre', ⟨fp, Lp⟩, hpre'⟩ : ∃ pre' q, pre = pre' ++ [q] := by
              rcases List.eq_nil_or_concat pre with h0 | ⟨l, x, h1⟩
              · subst h0; simp at hpl; omega
              · exact ⟨l, x, by simpa using h1⟩
            subst hpre'
            have hvl1 : vals1.val.length = ft.vals.val := by rw [hvals1]; simp; omega
            step as ⟨vals2, hvals2⟩
            have hlk : Linked P A N E0 (fp, Lp) (ft, Lt) :=
              (List.isChain_append.mp hch).2.2 (fp, Lp) (by simp) (ft, Lt) (by simp)
            obtain ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8⟩ := hlk
            simp only at hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8
            have hFp := (hfr (fp, Lp) (by simp)).1
            refine ⟨Or.inr ⟨hi30', pre', fp, Lp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
            · simpa using hpre
            · intro q hq
              refine ⟨(hfr q (List.mem_append_left _ hq)).1, ?_⟩
              rw [hids1]
              refine idsOk_take _ _ _ _ (hfr q (List.mem_append_left _ hq)).2 ?_
              exact (hbef q (by simpa using hq)).1
            · intro q hq
              rw [hvals2, hvals1]
              refine valsOk_append P A N E0 _ _ _ _ _ (valsOk_take P A N E0 _ _ _ _ _
                (hvp q (by simp [hq])) ?_)
              exact (hbef q (by simp [hq])).2
            · intro k hk
              rw [hvals2, hvals1]
              by_cases hkl : k < fp.next.val - 1
              · exact valsOk_append P A N E0 _ _ _ _ _ (valsOk_take P A N E0 _ _ _ _ _
                  (hvp (fp, Lp) (by simp)) (by simp only; omega)) k hkl
              · have hke : k = fp.next.val - 1 := by omega
                subst hke
                refine ⟨by simp; omega, ?_⟩
                rw [List.getElem_append_right (by simp; omega)]
                simp only [List.length_take, show fp.vals.val + (fp.next.val - 1) -
                  min ft.vals.val vals.val.length = 0 by omega, List.getElem_cons_zero]
                unfold want
                simp only [hl2, ↓reduceIte]
                rw [linked_value P A N E0 (fp, Lp) (ft, Lt)
                  ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8⟩ hFp.pushed]
                exact hvalue
            · exact (List.isChain_append.mp hch).1
            · exact (List.pairwise_append.mp hpw).1
            · refine ⟨hd, ?_, hd0, hd1, hd2, hd3, hd4, hd5⟩
              have hne : (pre' ++ [(fp, Lp)]).head?.isSome := by cases pre' <;> simp
              rw [List.head?_append] at hhd1
              obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hne
              rw [hy] at hhd1 ⊢
              simpa using hhd1
            · rw [hids1]; simp; omega
            · rw [hvals2]; simp; omega
            · rw [← hl5]; exact hops1
            · omega
            · exact hsl
            · omega
    · rename_i htp
      have htp' : top.val = 0 := by scalar_tac
      rcases hI with ⟨-, hres⟩ | ⟨h0, -⟩
      · simpa using hres
      · omega
  · exact hI

theorem extend_cnt_spec (v : alloc.vec.Vec plan.room.Cnt) (s : Slice plan.room.Cnt)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice plan.room.Cnt.Insts.CoreCloneClone v s ⦃ r =>
      r.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  have hl : v.length + s.length ≤ Usize.max := by simpa using h
  simp only [hl, ↓reduceDIte]
  have hc := List.clone_spec (clone := plan.room.Cnt.Insts.CoreCloneClone.clone) (l := s.val)
    (fun x _ => cnt_clone x)
  refine spec_bind hc ?_
  intro s' hs'
  simp [hs'.1]

/-- `count_of`: `Room.cntB` of the expression with its evidence, the operands `base` in scope. -/
theorem count_of_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (N : Nat) (hin : BudgetInputs rp ra P A) (rows : U128) (d : Usize)
    (low row arg : Slice (alloc.vec.Vec (Usize × plan.room.Cnt))) (E0 : Env)
    (henv : EnvRep rp ra P N ⟨rp, ra, rows, d, low, row, arg⟩ E0)
    (base : Slice plan.room.Cnt) (hbase : OpsRep base.val E0.ops) (hB : base.val.length ≤ 2 ^ 29)
    (expr : Usize) (e0 : Expr) (hexpr : ExprRep rp.exprs.nodes.val expr.val e0)
    (hhas : P.HasExpr e0) (ann : plan.AnnRef) (x0 : Ann) (hx : AnnRefRep ra ann x0) (conc : Bool) :
    plan.room.count_of ⟨rp, ra, rows, d, low, row, arg⟩ base expr ann conc ⦃ r =>
      CntRep r (cntB P A N conc E0 e0 x0) ⦄ := by
  have hrep : Walkable P := hin.2.2.2.2.1
  have hword : 4294967295 ≤ Usize.max := by scalar_tac
  unfold plan.room.count_of
  step with extend_cnt_spec (alloc.vec.Vec.new plan.room.Cnt) base (by simp)
    as ⟨ops, hops⟩
  obtain ⟨n0, hn0⟩ := exprRep_node hexpr
  rw [vec_idx expr hn0]
  simp only [bind_ok]
  have hPR := ExprRep.parts_rep hexpr hn0
  have hl28 : (nodeParts n0).length ≤ 2 ^ 28 := by
    rw [hPR.length_eq]; exact hasExpr_parts_28 hrep hhas
  step with count_parts_spec n0 conc (by omega) as ⟨cp, hcpv⟩
  have hPRx := xparts_rep hexpr hn0 conc
  have hcpl : cp.val.length = (xnp conc n0).length := by rw [← hcpv]; simp [Lemma.Link.ids]
  step with extend_usize_spec (alloc.vec.Vec.new Usize) (alloc.vec.Vec.deref cp) (by simp)
    as ⟨ids, hids⟩
  step as ⟨stack, hstack⟩
  simp only [plan.room.cnt_zero, bind_ok]
  let ft0 : plan.room.Part := ⟨expr, ann, 0#usize, alloc.vec.Vec.len cp, 0#usize, 0#usize, false, conc⟩
  let L0 : LFr := ⟨E0.ops, e0, x0, n0, conc⟩
  have hcd : (alloc.vec.Vec.deref cp).val = cp.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
  have hc0 : ft0.count.val = (xparts conc e0).length := by
    show (alloc.vec.Vec.len cp).val = _
    rw [alloc.vec.Vec.len_val]; simp only [alloc.vec.Vec.length]; rw [hcpl, hPRx.length_eq]
  have hF0 : FrOk P rp ra base.val.length ft0 L0 :=
    ⟨hn0, hexpr, hx, hhas, hc0, by simp [ft0], by simp [ft0], by simp [ft0],
      by have := hbase.length_eq; simp at this; show E0.ops.length ≤ _; simp [ft0]; omega, rfl⟩
  refine count_of_loop_spec rp ra P A N hin rows d low row arg E0 henv base.val.length hB e0 x0 conc
    ops ids _ stack 1#usize zeroC ?_
  refine Or.inr ⟨by simp, [], ft0, L0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hstack]; rfl
  · intro q hq
    simp only [List.nil_append, List.mem_singleton] at hq
    subst hq
    refine ⟨hF0, ?_⟩
    unfold IdsOk
    rw [hids, hcd]
    show (((([] ++ cp.val).drop 0).take (alloc.vec.Vec.len cp).val).map (fun u : Usize => u.val)) =
      xnp conc n0
    simp only [List.nil_append, List.drop_zero, alloc.vec.Vec.len_val, alloc.vec.Vec.length,
      List.take_length]
    exact hcpv
  · intro q hq; simp at hq
  · intro k hk; simp [ft0] at hk
  · exact List.isChain_singleton _
  · exact List.pairwise_singleton _ _
  · exact ⟨(ft0, L0), by simp, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [hids, hcd]; simp [ft0]
  · simp [ft0]
  · unfold opsAfter
    simp only [ft0, Bool.false_eq_true, ↓reduceIte]
    rw [hops]; simpa using hbase
  · rw [hstack]; simp
  · rw [hstack]; simp

end Lemma.Link.RoomQ
