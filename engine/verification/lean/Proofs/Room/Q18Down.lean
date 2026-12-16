module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.Q17Child

/-! `plan::room` (`query_room`), the walk of `walk_root`: one step down, the item of the next child
pushed (with the operand of a body pushed first). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

/-- The item that the walk pushes for the next child: where the stack has a stale item, over it. -/
theorem put_visit_spec (stack1 : alloc.vec.Vec plan.room.Visit) (top : Usize) (g : plan.room.Visit)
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

theorem forall₂_drop_get {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} {k : Nat}
    (h : List.Forall₂ R (l.drop k) l') (j : Nat) (hj : j < l'.length) :
    ∃ x, l[k + j]? = some x ∧ R x l'[j] := by
  have hl := h.length_eq
  have hj' : j < (l.drop k).length := by omega
  have hkj : k + j < l.length := by simp at hj'; omega
  refine ⟨l[k + j], List.getElem?_eq_getElem hkj, ?_⟩
  have := get_of_forall₂ h j hj' hj
  simpa [List.getElem_drop] using this

variable (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
  (A : Annotations) (N : Nat) (reg : Bool) (n : Nat) (M : Nat → Nat → Nat) (e1 mm : Nat)
  (E0 : Env)

/-- The count of a child that is not the body of a pushed operand is the count of the part. -/
theorem kid_cnt_eq (o : Occ) (i : Nat) (hi : i < (kidOccs P A N reg o).length)
    (hnb : ¬ (pushesL o.e o.a = true ∧ i = 1)) :
    cnt P A N (kidOccs P A N reg o)[i].W (kidOccs P A N reg o)[i].e (kidOccs P A N reg o)[i].a =
        kidCnt P A N false o.W o.e o.a i ∧
      cntB P A N true (kidOccs P A N reg o)[i].C (kidOccs P A N reg o)[i].e
        (kidOccs P A N reg o)[i].a = kidCnt P A N true o.C o.e o.a i := by
  have KF := kidOccs_facts P A N reg o i hi
  have hgd : o.a.parts.getD i default = (kidOccs P A N reg o)[i].a := by
    simp [List.getD_eq_getElem?_getD, KF.a]
  rw [(KF.same hnb).1, (KF.same hnb).2.1, kidCnt_part P A N false o.W o.e o.a KF.e,
    kidCnt_part P A N true o.C o.e o.a KF.e, hgd]
  exact ⟨rfl, rfl⟩

theorem down_spec [policy : ReadPolicy P] (hin : BudgetInputs rp ra P A) (w : plan.room.Walk) (hwreg : w.reg = reg)
    (d : Usize) (anc : List Expr) (o : Occ) (X : FoldsN) (s0 : WS) (pre : List plan.room.Visit)
    (V : plan.room.Visit) (j : Nat) (s : WS)
    (hM : MidI rp ra P A N reg n M e1 mm E0 anc o X s0 pre V j s) (hj : j < V.count.val) :
    WB rp ra w d s.tup ⦃ r => ∃ y, r = .cont y ∧ ∃ t : WS, y = t.tup ∧
      ∃ c V2 g, FreshI rp ra P A N reg n E0 (anc ++ [o.e]) c
        (stepL P A N reg n M e1 mm X (((kidOccs P A N reg o).take j).flatMap (occO P A N reg)))
        t (pre ++ [V2]) g ∧
      ∀ t', PopI P A N reg n M e1 mm c
        (stepL P A N reg n M e1 mm X (((kidOccs P A N reg o).take j).flatMap (occO P A N reg)))
        t (pre ++ [V2]) g t' → MidI rp ra P A N reg n M e1 mm E0 anc o X s0 pre V (j + 1) t' ⦄ := by
  have hrep : Walkable P := hin.2.2.2.2.1
  have hwa : WfAnnotations ra := hin.2.2.2.1
  have hword : 4294967295 ≤ Usize.max := by scalar_tac
  have hF := hM.fresh
  obtain ⟨V', hst, hocc, hkids, hcount, hvals, hprod, hnext, hpushed, hsaved⟩ := hM.item
  have htopv : s.top.val = anc.length + 1 := by rw [hM.top]; exact hF.depth
  obtain ⟨out, ops_w, ops_c, abs, saved, kids, vals_w, vals_c, stack, top⟩ := s
  dsimp only at hM hst htopv
  simp only [WB, WS.tup]
  unfold plan.room.walk_root_loop0.body
  simp only [hwreg]
  have htp : top > 0#usize := by scalar_tac
  simp only [htp, ↓reduceIte]
  step as ⟨i8, hi8⟩
  have hstl := hM.topl
  dsimp only at hstl
  have hst' : stack.val.take (i8.val + 1) = pre ++ [V'] := by
    rw [show i8.val + 1 = top.val by omega]; exact hst
  obtain ⟨hV', hpre, hpl, hi8l⟩ := stack_top stack.val pre V' i8.val hst' (by omega)
  rw [vec_idx i8 hV']
  simp only [bind_ok]
  have hk : KRep rp ra V'.occ o := hocc ▸ hF.occ
  obtain ⟨node, hn⟩ := exprRep_node hk.1
  rw [vec_idx V'.occ.expr hn]
  simp only [bind_ok]
  have hcv : V'.count.val = (kidOccs P A N reg o).length := by rw [hcount]; exact hF.count
  have hjk : j < (kidOccs P A N reg o).length := by rw [← hF.count]; exact hj
  have hlt : V'.next < V'.count := by scalar_tac
  simp only [hlt, ↓reduceIte]
  step as ⟨i9, hi9⟩
  simp only [vec_idx_mut i8 hV', bind_ok]
  apply spec_bind (pushes_spec hk.1 hn V'.occ.ann o.a hk.2.1)
  rintro body rfl
  -- the facts of the state before the step
  have hun := mid_plain P A N reg o j hjk
  obtain ⟨hpw, hpc, hpa, hps⟩ := hM.plain hun
  dsimp only at hpw hpc hpa hps
  have hkidsv : kids.val = s0.kids.val := hM.kids
  have hvl : vals_w.val.length = s0.vals_w.val.length + j := hM.valsl
  have hvcl : vals_c.val.length = s0.vals_w.val.length + j := hM.valcl
  have hVk : V'.kids.val = V.kids.val := by rw [hkids]
  have hVv : V'.vals.val = s0.vals_w.val.length := by rw [hvals, hF.vals]
  have hcnt28 : V.count.val ≤ 2 ^ 28 := by
    rw [hF.count]; exact kidOccs_length_le P A N reg hrep o hF.has
  have hkl0 : V.kids.val + V.count.val = s0.kids.val.length := hF.kidl
  have hanc : anc.length + 1 ≤ 2 ^ 28 := by
    have := chain_length_le hrep _ hF.chain (fun e he => by
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hF.hasA e he
      · exact hF.has)
    simpa using this
  have hkb : 4 * s0.kids.val.length ≤ Usize.max := by
    have hh : ∀ e ∈ anc ++ [o.e], P.HasExpr e := by
      intro e he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hF.hasA e he
      · exact hF.has
    have hh' := pathSlots_bound (hrep.1) _ hF.chain hh (by simpa using hanc)
      (fun e he => hasExpr_parts_28 hrep (hh e he))
    rw [pathSlots_append, show pathSlots [o.e] = o.e.parts.length by simp [pathSlots]] at hh'
    exact le_trans (Nat.mul_le_mul_left 4 hF.kidsl) hh'
  obtain ⟨child, hchg, hkc⟩ := forall₂_drop_get hF.kids j hjk
  generalize hcg : (kidOccs P A N reg o)[j] = c at hkc
  have hKF := kidOccs_facts P A N reg o j hjk
  rw [hcg] at hKF
  have hchas : P.HasExpr c.e := hasExpr_partQ hF.has (List.mem_of_getElem? hKF.e)
  have hplc : c.e.parts.length ≤ Usize.max := by
    have := hasExpr_parts_28 hrep hchas; omega
  have hcgl : (kidOccs P A N reg c).length ≤ 2 ^ 28 := kidOccs_length_le P A N reg hrep c hchas
  have hchild : kids.val[V.kids.val + j]? = some child := by rw [hkidsv]; exact hchg
  have hc : (kidOccs P A N reg o)[j]? = some c := by rw [List.getElem?_eq_getElem hjk, hcg]
  have hi9v : i9.val = j + 1 := by rw [hi9, hnext]
  have hset : ∀ x : plan.room.Visit, (stack.set i8 x).val.take top.val = pre ++ [x] := by
    intro x
    rw [alloc.vec.Vec.set_val_eq, show top.val = i8.val + 1 by omega]
    exact stack_set_take _ _ _ _ _ hst' hi8l
  have hsetl : ∀ x : plan.room.Visit, (stack.set i8 x).val.length = stack.val.length := by
    intro x; simp [alloc.vec.Vec.set_val_eq]
  have hstl28 : stack.val.length ≤ 2 ^ 28 := hM.stl
  have hsetv : ∀ x : plan.room.Visit, (stack.val.set i8.val x).take top.val = pre ++ [x] := by
    intro x; have := hset x; rwa [alloc.vec.Vec.set_val_eq] at this
  have hopwl : ops_w.val.length ≤ 2 ^ 28 := by rw [hpw]; have := hF.opwl; omega
  have hopcl : ops_c.val.length ≤ 2 ^ 28 := by rw [hpc]; have := hF.opcl; omega
  have habsl : abs.val.length ≤ 2 ^ 28 := by rw [hpa]; have := hF.absl; omega
  have hsavl : 4 * saved.val.length ≤ Usize.max := by
    rw [hps]
    have hs := hF.savedl
    rcases hF.scope with h64 | h32
    · have hsmall : s0.abs.val.length ≤ 2 ^ 28 := by have := hF.absl; omega
      have := Nat.mul_le_mul hsmall hsmall
      rw [pl2_usize_max_64 h64]
      omega
    · cases h32 with
      | node depth part body =>
        have := Nat.mul_le_mul depth depth
        omega
  by_cases hb : pushesL o.e o.a = true ∧ j = 1
  · obtain ⟨hpl1, hj1⟩ := hb
    subst hj1
    have hn1 : V'.next = 1#usize := by rw [UScalar.eq_equiv, hnext]; rfl
    simp only [hpl1, hn1, ↓reduceIte]
    obtain ⟨l, b, al0, ab0, hb1, hb2, hb3⟩ := pushesL_body hpl1
    have hk0 : 0 < (kidOccs P A N reg o).length := by omega
    obtain ⟨hw0l, hc0l, hw0, hc0⟩ := hM.ent 0 (by omega) _ (List.getElem?_eq_getElem hk0)
    obtain ⟨hcw0, hcc0⟩ := kid_cnt_eq P A N reg o 0 hk0 (by omega)
    rw [hcw0] at hw0
    rw [hcc0] at hc0
    simp only [Nat.add_zero] at hw0l hc0l hw0 hc0
    have hvw0 : vals_w.val[V'.vals.val]? = some vals_w.val[s0.vals_w.val.length] := by
      rw [hVv]; exact List.getElem?_eq_getElem hw0l
    have hvc0 : vals_c.val[V'.vals.val]? = some vals_c.val[s0.vals_w.val.length] := by
      rw [hVv]; exact List.getElem?_eq_getElem hc0l
    rw [vec_idx V'.vals hvw0]
    simp only [bind_ok]
    step as ⟨ops_w1, hops_w1⟩
    rw [vec_idx V'.vals hvc0]
    simp only [bind_ok]
    step as ⟨ops_c1, hops_c1⟩
    step with alloc.vec.Vec.index_mut_usize_spec (stack.set i8 { V' with next := i9 }) i8
      (by simp [alloc.vec.Vec.set_val_eq]; omega) as ⟨v11, back1, hv11, hback1⟩
    simp only [alloc.vec.Vec.set_val_eq, List.getElem_set_self] at hv11
    subst hv11 hback1
    step with alloc.vec.Vec.index_mut_usize_spec
      ((stack.set i8 { V' with next := i9 }).set i8 { V' with next := i9, pushed := true }) i8
      (by simp [alloc.vec.Vec.set_val_eq]; omega) as ⟨v12, back2, hv12, hback2⟩
    simp only [alloc.vec.Vec.set_val_eq, List.getElem_set_self] at hv12
    subst hv12 hback2
    step with extend_abs_spec saved (alloc.vec.Vec.deref abs) (by rw [deref_val]; omega)
      as ⟨saved1, hsaved1⟩
    rw [deref_val] at hsaved1
    have halen : 0 < o.a.parts.length := by rw [hb3]; simp
    obtain ⟨al, hal, hrepal⟩ := AnnRefRep.part hwa hk.2.1 0#usize halen
    have hgd : o.a.parts.getD 0 default = o.a.parts[(0#usize).val] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem halen]
    rw [← hgd] at hrepal
    rw [hal]
    simp only [bind_ok]
    step with len_spec ra al _ hrepal (ann_len_lt hrepal) as ⟨i11, hi11⟩
    step with sat_add_cl i11 1#u128 _ 1 hi11 cl_one' as ⟨m, hm⟩
    step with abs_mul_spec abs o.abs (by rw [hpa]; exact hF.abs) m _ hm as ⟨abs1, habs1⟩
    step with sat_mul_cl V'.occ.frames _ _ _ hk.2.2 hw0.el as ⟨t, ht⟩
    have habs1l : abs1.val.length = abs.val.length := by
      have := habs1.length_eq; rw [hpa] at *; simp [absMul] at this ⊢
      have h2 := hF.abs.length_eq; simp at h2; omega
    step as ⟨abs2, habs2⟩
    step as ⟨i12, hi12⟩
    have hi12v : i12.val = V.kids.val + 1 := by rw [hi12, hVk]
    rw [vec_idx i12 (by rw [hi12v]; exact hchild)]
    simp only [bind_ok]
    rw [is_map_spec hk.1 hn]
    simp only [bind_ok]
    apply spec_bind (kids_of_spec P A N reg hin child c hkc hplc)
    intro grand hgrand
    have hgl : grand.val.length ≤ 2 ^ 28 := by rw [hgrand.length_eq]; exact hcgl
    step with extend_occ_spec kids (alloc.vec.Vec.deref grand)
      (by rw [deref_val, hkidsv]; omega) as ⟨kids1, hkids1⟩
    rw [deref_val] at hkids1
    step with put_visit_spec
      (((stack.set i8 { V' with next := i9 }).set i8 { V' with next := i9, pushed := true }).set i8
        { V' with next := i9, pushed := true, saved := saved.len }) top _
      (by simp [alloc.vec.Vec.set_val_eq]; omega)
      (by simp [alloc.vec.Vec.set_val_eq]; omega) as ⟨stack2, hs2a, hs2b⟩
    simp only [alloc.vec.Vec.set_val_eq, List.set_set, List.length_set] at hs2a hs2b
    step as ⟨top1, htop1⟩
    have hKb := hKF.body hpl1 rfl
    refine ⟨_, rfl, ⟨out, ops_w1, ops_c1, abs2, saved1, kids1, vals_w, vals_c, stack2, top1⟩, rfl,
      c, { V' with next := i9, pushed := true, saved := saved.len }, ⟨child, alloc.vec.Vec.len kids,
        alloc.vec.Vec.len grand, 0#usize, alloc.vec.Vec.len vals_w, false, 0#usize, isMapE o.e⟩, ?_⟩
    refine child_ok rp ra P A N reg n M e1 mm E0 hrep anc o X s0 pre V 1
      ⟨out, ops_w, ops_c, abs, saved, kids, vals_w, vals_c, stack, top⟩ hM hj c hc child hkc
      grand.val hgrand { V' with next := i9, pushed := true, saved := saved.len }
      ⟨hocc, hkids, hcount, hvals, hprod, hi9v, by simp [hpl1], fun _ => by simp [hps]⟩ _
      ⟨rfl, by simp, by simp, rfl, by simp, rfl, by simp [hKF.prod, hpl1]⟩
      ⟨out, ops_w1, ops_c1, abs2, saved1, kids1, vals_w, vals_c, stack2, top1⟩ rfl hkids1 rfl rfl
      (by simp only; rw [htop1]) (by simp only; rw [htop1, hs2a, hsetv])
      (by simp only; rw [hs2b]) ?_ (fun h => absurd ⟨hpl1, rfl⟩ h)
    intro _ _
    refine ⟨_, _, by rw [hops_w1, hpw], by rw [hops_c1, hpc], hw0, hc0,
      by rw [hsaved1, hps, hpa], ?_, by rw [habs2]; simp [habs1l, hpa]⟩
    show List.Forall₂ AbsR abs2.val c.abs.reverse
    rw [habs2, hKb.2.2.2, List.reverse_cons]
    refine List.rel_append ?_ (List.Forall₂.cons ⟨hk.2.2, ?_⟩ List.Forall₂.nil)
    · have h := habs1
      unfold AbsRep absMul at h
      exact h
    · rw [ht]
  · have hn1 : pushesL o.e o.a = true → ¬ V'.next = 1#usize := by
      intro hp h1; apply hb; refine ⟨hp, ?_⟩
      have := congrArg UScalar.val h1; simp at this; omega
    have hj0 : pushesL o.e o.a = true → j = 0 := by
      intro hp
      have h2 : (kidOccs P A N reg o).length = 2 := by rw [kidOccs_length]; simp [hp]
      have h1 : ¬ j = 1 := fun h => hb ⟨hp, h⟩
      omega
    split
    · rename_i hp
      simp only [hn1 hp, ↓reduceIte]
      step as ⟨i10, hi10⟩
      have hi10v : i10.val = V.kids.val + j := by rw [hi10, hVk, hnext]
      rw [vec_idx i10 (by rw [hi10v]; exact hchild)]
      simp only [bind_ok]
      apply spec_bind (kids_of_spec P A N reg hin child c hkc hplc)
      intro grand hgrand
      have hgl : grand.val.length ≤ 2 ^ 28 := by rw [hgrand.length_eq]; exact hcgl
      step with extend_occ_spec kids (alloc.vec.Vec.deref grand)
        (by rw [deref_val, hkidsv]; omega) as ⟨kids1, hkids1⟩
      rw [deref_val] at hkids1
      step with put_visit_spec (stack.set i8 { V' with next := i9 }) top _
        (by rw [hsetl]; omega) (by rw [hsetl]; omega) as ⟨stack2, hs2a, hs2b⟩
      step as ⟨top1, htop1⟩
      have hpush2 : V'.pushed = (pushesL o.e o.a && decide (2 ≤ j + 1)) := by
        rw [hpushed]
        cases hp : pushesL o.e o.a
        · rfl
        · have := hj0 hp; subst this; rfl
      have hpf2 : V'.pushed = false := by rw [hpushed]; exact hun
      let g : plan.room.Visit := ⟨child, alloc.vec.Vec.len kids, alloc.vec.Vec.len grand, 0#usize,
        alloc.vec.Vec.len vals_w, false, 0#usize, false⟩
      refine ⟨_, rfl, ⟨out, ops_w, ops_c, abs, saved, kids1, vals_w, vals_c, stack2, top1⟩, rfl, c,
        { V' with next := i9 }, g,
        child_ok rp ra P A N reg n M e1 mm E0 hrep anc o X s0 pre V j
        ⟨out, ops_w, ops_c, abs, saved, kids, vals_w, vals_c, stack, top⟩ hM hj c hc child hkc
        grand.val hgrand { V' with next := i9 }
        ⟨hocc, hkids, hcount, hvals, hprod, hi9v, hpush2, fun h => by rw [hpf2] at h; cases h⟩ g
        ⟨rfl, by simp [g], by simp [g], rfl, by simp [g], rfl, by simp [g, hKF.prod, hp, hj0 hp]⟩
        ⟨out, ops_w, ops_c, abs, saved, kids1, vals_w, vals_c, stack2, top1⟩ rfl hkids1 rfl rfl
        (by simp only; rw [htop1])
        (by simp only; rw [htop1, hs2a, hset])
        (by simp only; rw [hs2b, hsetl]) (fun hp h1 => absurd ⟨hp, h1⟩ hb)
        (fun _ => ⟨rfl, rfl, rfl, rfl⟩)⟩
    · rename_i hp
      step as ⟨i10, hi10⟩
      have hi10v : i10.val = V.kids.val + j := by rw [hi10, hVk, hnext]
      rw [vec_idx i10 (by rw [hi10v]; exact hchild)]
      simp only [bind_ok]
      rw [is_list_spec hk.1 hn]
      simp only [bind_ok]
      apply spec_bind (kids_of_spec P A N reg hin child c hkc hplc)
      intro grand hgrand
      have hgl : grand.val.length ≤ 2 ^ 28 := by rw [hgrand.length_eq]; exact hcgl
      step with extend_occ_spec kids (alloc.vec.Vec.deref grand)
        (by rw [deref_val, hkidsv]; omega) as ⟨kids1, hkids1⟩
      rw [deref_val] at hkids1
      step with put_visit_spec (stack.set i8 { V' with next := i9 }) top _
        (by rw [hsetl]; omega) (by rw [hsetl]; omega) as ⟨stack2, hs2a, hs2b⟩
      step as ⟨top1, htop1⟩
      have hpush2 : V'.pushed = (pushesL o.e o.a && decide (2 ≤ j + 1)) := by
        rw [hpushed]
        cases hp : pushesL o.e o.a
        · rfl
        · have := hj0 hp; subst this; rfl
      have hpf2 : V'.pushed = false := by rw [hpushed]; exact hun
      let g : plan.room.Visit := ⟨child, alloc.vec.Vec.len kids, alloc.vec.Vec.len grand, 0#usize,
        alloc.vec.Vec.len vals_w, false, 0#usize, isListE o.e⟩
      refine ⟨_, rfl, ⟨out, ops_w, ops_c, abs, saved, kids1, vals_w, vals_c, stack2, top1⟩, rfl, c,
        { V' with next := i9 }, g,
        child_ok rp ra P A N reg n M e1 mm E0 hrep anc o X s0 pre V j
        ⟨out, ops_w, ops_c, abs, saved, kids, vals_w, vals_c, stack, top⟩ hM hj c hc child hkc
        grand.val hgrand { V' with next := i9 }
        ⟨hocc, hkids, hcount, hvals, hprod, hi9v, hpush2, fun h => by rw [hpf2] at h; cases h⟩ g
        ⟨rfl, by simp [g], by simp [g], rfl, by simp [g], rfl, by simp [g, hKF.prod, hp]⟩
        ⟨out, ops_w, ops_c, abs, saved, kids1, vals_w, vals_c, stack2, top1⟩ rfl hkids1 rfl rfl
        (by simp only; rw [htop1])
        (by simp only; rw [htop1, hs2a, hset])
        (by simp only; rw [hs2b, hsetl]) (fun hp h1 => absurd ⟨hp, h1⟩ hb)
        (fun _ => ⟨rfl, rfl, rfl, rfl⟩)⟩

end Lemma.Link.RoomQ
