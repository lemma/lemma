module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.Q18Down

/-! `plan::room` (`query_room`), the walk of `walk_root`: the pop of an item after its last child.
The operand and the abstract frames of a body are restored, the counts of the parts made (`loop2`,
`loop4`), the count of the occurrence made (`node_count`), and the occurrence folded (`fold`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

variable (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
  (A : Annotations) (N : Nat) (reg : Bool) (n : Nat) (M : Nat → Nat → Nat) (e1 mm : Nat)
  (E0 : Env)

/-- The count of the child `j` of an occurrence, in its environment. -/
noncomputable def kidV (o : Occ) (conc : Bool) (j : Nat) : Cnt :=
  match (kidOccs P A N reg o)[j]? with
  | some c => if conc then cntB P A N true c.C c.e c.a else cnt P A N c.W c.e c.a
  | none => Cnt.zero

theorem kidV_some (o : Occ) (j : Nat) (c : Occ) (h : (kidOccs P A N reg o)[j]? = some c) :
    kidV P A N reg o false j = cnt P A N c.W c.e c.a ∧
      kidV P A N reg o true j = cntB P A N true c.C c.e c.a := by
  unfold kidV; rw [h]; exact ⟨rfl, rfl⟩

/-- What the counts of the parts are, after the walk of the children. -/
theorem kidV_facts (o : Occ) :
    (∀ j < (kidOccs P A N reg o).length, ¬ (pushesL o.e o.a = true ∧ j = 1) →
      kidV P A N reg o false j = kidCnt P A N false o.W o.e o.a j ∧
      kidV P A N reg o true j = kidCnt P A N true o.C o.e o.a j) ∧
    (pushesL o.e o.a = true → bodyE o.e = true →
      kidV P A N reg o false 1 = kidB P A N false o.W o.e o.a 1 ∧
      kidV P A N reg o true 1 = kidB P A N true o.C o.e o.a 1) := by
  refine ⟨fun j hj hnb => ?_, fun hp hm => ?_⟩
  · rw [(kidV_some P A N reg o j _ (List.getElem?_eq_getElem hj)).1,
      (kidV_some P A N reg o j _ (List.getElem?_eq_getElem hj)).2]
    exact kid_cnt_eq P A N reg o j hj hnb
  · have hl : 1 < (kidOccs P A N reg o).length := by rw [kidOccs_length]; simp [hp]
    have KF := kidOccs_facts P A N reg o 1 hl
    have hb := KF.body hp rfl
    have hgd : o.a.parts.getD 1 default = (kidOccs P A N reg o)[1].a := by
      simp [List.getD_eq_getElem?_getD, KF.a]
    rw [(kidV_some P A N reg o 1 _ (List.getElem?_eq_getElem hl)).1,
      (kidV_some P A N reg o 1 _ (List.getElem?_eq_getElem hl)).2,
      kidB_map1 P A N false o.W o.e o.a hm KF.e, kidB_map1 P A N true o.C o.e o.a hm KF.e, hgd,
      hb.1, hb.2.1]
    exact ⟨rfl, rfl⟩

/-- The counts of the parts that `loop2` makes, as `node_count` and `fold` read them. -/
theorem kidsInv_rep {W C : Env} {e : Expr} {x : Ann} {pushes : Bool} {count : Nat}
    {kw kc : List plan.room.Cnt} (h : KidsInv P A N W C e x pushes count e.parts.length kw kc) :
    KidsRep kw 0 e (kidB P A N false W e x) ∧ KidsRep kc 0 e (kidB P A N true C e x) ∧
      QKids kw e (kidCnt P A N false W e x) ∧ QKids kc e (kidCnt P A N true C e x) ∧
      (∀ c ∈ kw, ∃ K, CntRep c K) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i hi hn => ?_, fun i hi hn => ?_, fun i hi hq => ?_, fun i hi hq => ?_, fun c hc => ?_⟩
  · refine ⟨by omega, ?_⟩
    simpa using ((h3 i (by omega) (by omega)).needs hn).1
  · refine ⟨by omega, ?_⟩
    simpa using ((h3 i (by omega) (by omega)).needs hn).2
  · exact ⟨by omega, ((h3 i (by omega) (by omega)).qneeds hq).1⟩
  · exact ⟨by omega, ((h3 i (by omega) (by omega)).qneeds hq).2⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    exact (h3 i hi (by omega)).clw

/-- The parts of an application below `count`: the counts of the arguments. -/
theorem kidsInv_apply {W C : Env} {e : Expr} {x : Ann} {pushes : Bool} {count : Nat}
    {kw kc : List plan.room.Cnt} (h : KidsInv P A N W C e x pushes count e.parts.length kw kc)
    (hp : pushes = false) (hc : count ≤ e.parts.length) :
    ∀ g nl args, e = .apply g nl args → ∀ i < count, ∃ hi : i < kw.length,
      CntRep kw[i] (kidCnt P A N false W e x i) := by
  intro g nl args he i hi
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by omega, (h3 i (by omega) (by omega)).app hi (by simp [hp]) (by subst he; rfl)⟩

theorem pushesL_bodyOp {e : Expr} {a : Ann} (h : pushesL e a = true) : e.bodyOp?.isSome = true := by
  obtain ⟨l, b, -, -, hb, -, -⟩ := pushesL_body h
  rw [hb]; rfl

/-- The premises of `kids_loop2_spec` after the walk of every child. -/
theorem mid_loop_hyps [policy : ReadPolicy P] (anc : List Expr) (o : Occ) (X : FoldsN) (s0 : WS)
    (pre : List plan.room.Visit) (V : plan.room.Visit) (s : WS)
    (hM : MidI rp ra P A N reg n M e1 mm E0 anc o X s0 pre V V.count.val s) (V' : plan.room.Visit)
    (hVv : V'.vals.val = s0.vals_w.val.length) (hcount : V'.count = V.count) :
    (∀ j < V'.count.val, (pushesL o.e o.a = true ∨ ¬ (bodyE o.e = true ∧ j = 1)) →
      ∃ (h1 : V'.vals.val + j < s.vals_w.val.length) (h2 : V'.vals.val + j < s.vals_c.val.length),
        CntRep s.vals_w.val[V'.vals.val + j] (kidV P A N reg o false j) ∧
        CntRep s.vals_c.val[V'.vals.val + j] (kidV P A N reg o true j)) ∧
    (∀ j < V'.count.val, (pushesL o.e o.a = true ∨ ¬ (bodyE o.e = true ∧ j = 1)) →
      ¬ (pushesL o.e o.a = true ∧ j = 1) →
      kidV P A N reg o false j = kidCnt P A N false o.W o.e o.a j ∧
      kidV P A N reg o true j = kidCnt P A N true o.C o.e o.a j) ∧
    (pushesL o.e o.a = true → bodyE o.e = true →
      kidV P A N reg o false 1 = kidB P A N false o.W o.e o.a 1 ∧
      kidV P A N reg o true 1 = kidB P A N true o.C o.e o.a 1) := by
  have hF := hM.fresh
  have hc : V'.count.val = (kidOccs P A N reg o).length := by rw [hcount]; exact hF.count
  refine ⟨fun j hj _ => ?_, fun j hj _ hnb => (kidV_facts P A N reg o).1 j (by omega) hnb,
    (kidV_facts P A N reg o).2⟩
  have hj' : j < (kidOccs P A N reg o).length := by omega
  obtain ⟨h1, h2, hr1, hr2⟩ := hM.ent j (by rw [hcount] at hj; exact hj) _
    (List.getElem?_eq_getElem hj')
  have hks := kidV_some P A N reg o j _ (List.getElem?_eq_getElem hj')
  rw [hVv]
  exact ⟨h1, h2, hks.1 ▸ hr1, hks.2 ▸ hr2⟩

theorem cnt_resize_spec (v : alloc.vec.Vec plan.room.Cnt) (k : Usize) :
    alloc.vec.Vec.resize plan.room.Cnt.Insts.CoreCloneClone v k
      { v := 0#u128, ei := 0#u128, el := 0#u128, fa := 0#u128, ee := 0#u128, fe := 0#u128 } ⦃ r =>
      r.val = v.val.resize k.val zeroC ⦄ :=
  alloc.vec.Vec.resize_spec plan.room.Cnt.Insts.CoreCloneClone v k zeroC (cnt_clone zeroC)

theorem foldsRep_root {out : plan.room.Folds} {n : Nat} {X : FoldsN} (h : FoldsRep P out n X)
    (r : U128) : FoldsRep P { out with root := r } n X :=
  ⟨h.vmax, h.eimax, h.elmax, h.famax, h.lmax, h.partsmax, h.binmax, h.rdmax, h.rrmax, h.cells, h.rr, h.mat,
    h.places, h.rrfa, h.args, h.len, h.ok, h.cellsRuns⟩

/-- The state after the pop. -/
theorem pop_ok [policy : ReadPolicy P] (anc : List Expr) (o : Occ) (X : FoldsN) (s0 : WS)
    (pre : List plan.room.Visit) (V : plan.room.Visit) (s : WS)
    (hM : MidI rp ra P A N reg n M e1 mm E0 anc o X s0 pre V V.count.val s) (V' : plan.room.Visit)
    (hst : s.stack.val.take s.top.val = pre ++ [V']) (hVk : V'.kids = V.kids)
    (hVv : V'.vals.val = s0.vals_w.val.length)
    (ops_w1 ops_c1 : alloc.vec.Vec plan.room.Cnt) (abs2 saved1 : alloc.vec.Vec plan.room.Abs)
    (h1 : ops_w1.val = s0.ops_w.val) (h2 : ops_c1.val = s0.ops_c.val) (h3 : abs2.val = s0.abs.val)
    (h4 : saved1.val = s0.saved.val) (vw vc : plan.room.Cnt)
    (hvw : CntRep vw (cnt P A N o.W o.e o.a)) (hvc : CntRep vc (cntB P A N true o.C o.e o.a))
    (rr_fa : U128) (hrr : rr_fa.val = cl (o.rrOne P A N + (cnt P A N o.W o.e o.a).fa))
    (out1 : plan.room.Folds)
    (hX1 : FoldsRep P out1 n ((stepL P A N reg n M e1 mm X
      ((kidOccs P A N reg o).flatMap (occO P A N reg))).step P A N reg n M e1 mm o))
    (hroot1 : out1.root = s.out.root) (i8 : Usize) (hi8 : i8.val + 1 = s.top.val)
    (vals_w1 vals_c1 : alloc.vec.Vec plan.room.Cnt) (kids1 : alloc.vec.Vec plan.occurrences.Occurrence)
    (hvw1 : vals_w1.val = s.vals_w.val.resize V'.vals.val zeroC)
    (hvc1 : vals_c1.val = s.vals_c.val.resize V'.vals.val zeroC)
    (hkids1 : kids1.val = s.kids.val.resize V'.kids.val V'.occ) :
    (i8 = 0#usize → PopI P A N reg n M e1 mm o X s0 pre V
      ⟨{ out1 with root := rr_fa }, ops_w1, ops_c1, abs2, saved1, kids1, vals_w1, vals_c1, s.stack, i8⟩) ∧
    (∀ vals_w2 vals_c2 : alloc.vec.Vec plan.room.Cnt, vals_w2.val = vals_w1.val ++ [vw] →
      vals_c2.val = vals_c1.val ++ [vc] → i8 ≠ 0#usize → PopI P A N reg n M e1 mm o X s0 pre V
        ⟨out1, ops_w1, ops_c1, abs2, saved1, kids1, vals_w2, vals_c2, s.stack, i8⟩) := by
  have hF := hM.fresh
  have htop : s.top = s0.top := hM.top
  have hfold : FoldsRep P out1 n (stepL P A N reg n M e1 mm X (occO P A N reg o)) := by
    rw [occO_eq, stepL_perm P A N reg n M e1 mm X (List.perm_append_singleton _ _).symm,
      stepL_concat]
    exact hX1
  have hstl : s.top.val ≤ s.stack.val.length := hM.topl
  have hst' : s.stack.val.take (i8.val + 1) = pre ++ [V'] := by rw [hi8]; exact hst
  obtain ⟨-, hpre, -, -⟩ := stack_top s.stack.val pre V' i8.val hst' (by omega)
  have hkl : V'.kids.val ≤ s.kids.val.length := by
    rw [hVk, hM.kids, ← hF.kidl]; omega
  have hkt : kids1.val = s0.kids.val.take V.kids.val := by
    rw [hkids1, resize_take' _ _ _ hkl, hM.kids, hVk]
  have hvl : V'.vals.val ≤ s.vals_w.val.length := by rw [hVv, hM.valsl]; omega
  have hvcl : V'.vals.val ≤ s.vals_c.val.length := by rw [hVv, hM.valcl]; omega
  have hv1 : vals_w1.val = s0.vals_w.val := by
    rw [hvw1, resize_take' _ _ _ hvl, hVv, hM.valsp]
  have hv2 : vals_c1.val = s0.vals_c.val := by
    rw [hvc1, resize_take' _ _ _ hvcl, hVv, hM.valcp]
  have hs28 : s.stack.val.length ≤ 2 ^ 28 := hM.stl
  have htop0 : i8.val + 1 = s0.top.val := by rw [← htop]; exact hi8
  refine ⟨fun hz => ⟨htop0, hpre, by dsimp only; omega, hs28, h1, h2, h3, h4, hkt, fun _ => ⟨hv1, hv2, hrr⟩,
    fun hne => (hne (by rw [hz]; rfl)).elim, foldsRep_root P hfold rr_fa⟩,
    fun vw2 vc2 hw2 hc2 hnz => ⟨htop0, hpre, by dsimp only; omega, hs28, h1, h2, h3, h4, hkt, fun hz => ?_,
      fun _ => ⟨vw, vc, by rw [hw2, hv1], by rw [hc2, hv2], hvw, hvc, by rw [hroot1, hM.root]⟩,
      hfold⟩⟩
  exact (hnz (by rw [UScalar.eq_equiv]; simpa using hz)).elim

/-- The concrete count of the occurrence: for a `map`, the body is counted again with `binder 0`
taken abstractly, as the third part. -/
theorem vc_spec (hin : BudgetInputs rp ra P A) (rows : U128) (d : Usize)
    (low row arg : Slice (alloc.vec.Vec (Usize × plan.room.Cnt))) (E : Env)
    (henv : EnvRep rp ra P N ⟨rp, ra, rows, d, low, row, arg⟩ E) (ops : alloc.vec.Vec plan.room.Cnt) (hops : OpsRep ops.val E.ops)
    (hol : ops.val.length ≤ 2 ^ 28) {id : Nat} {node : ir.program.Node}
    (hn : rp.exprs.nodes.val[id]? = some node) {e : Expr} (he : ExprRep rp.exprs.nodes.val id e)
    (hhas : P.HasExpr e) (a : plan.AnnRef) (x : Ann) (hx : AnnRefRep ra a x)
    (parts : alloc.vec.Vec Usize) (hparts : ids parts = nodeParts node)
    (kc : alloc.vec.Vec plan.room.Cnt) (hKc : KidsRep kc.val 0 e (kidB P A N true E e x))
    (hkl : kc.val.length = e.parts.length) :
    (if bodyE e = true then do
      let inner_c ←
        alloc.vec.Vec.extend_from_slice plan.room.Cnt.Insts.CoreCloneClone
          (alloc.vec.Vec.new plan.room.Cnt) (alloc.vec.Vec.deref ops)
      let c1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice plan.room.Cnt) kc 0#usize
      let inner_c1 ← alloc.vec.Vec.push inner_c c1
      let kx ←
        alloc.vec.Vec.extend_from_slice plan.room.Cnt.Insts.CoreCloneClone
          (alloc.vec.Vec.new plan.room.Cnt) (alloc.vec.Vec.deref kc)
      let i11 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) parts 1#usize
      let ar ← plan.room.part_or_default ra a 1#usize
      let c2 ← plan.room.count_of ⟨rp, ra, rows, d, low, row, arg⟩ (alloc.vec.Vec.deref inner_c1) i11 ar false
      let kx1 ← alloc.vec.Vec.push kx c2
      plan.room.node_count ⟨rp, ra, rows, d, low, row, arg⟩ (alloc.vec.Vec.deref ops) node a (alloc.vec.Vec.deref kx1) 0#usize true
    else plan.room.node_count ⟨rp, ra, rows, d, low, row, arg⟩ (alloc.vec.Vec.deref ops) node a (alloc.vec.Vec.deref kc) 0#usize
      true) ⦃ vc => CntRep vc (cntNode P A N true E e x (kidB P A N true E e x)) ⦄ := by
  have hrep : Walkable P := hin.2.2.2.2.1
  have hwa : WfAnnotations ra := hin.2.2.2.1
  split
  · rename_i hme
    obtain ⟨l, b, hlb⟩ := bodyE_cases hme
    have hpe : e.parts = [l, b] := by rcases hlb with rfl | rfl <;> rfl
    have hkc2 : kc.val.length = 2 := by rw [hkl, hpe]; rfl
    obtain ⟨h0, hr0⟩ := hKc 0 (by simp [hpe]) (map_needs hme 0)
    step with extend_cnt_spec (alloc.vec.Vec.new plan.room.Cnt) (alloc.vec.Vec.deref ops)
      (by simp) as ⟨inner, hinner⟩
    step as ⟨c1, hc1⟩
    step with cnt_vec_push_spec inner c1 (by simp [hinner]; scalar_tac) as ⟨inner1, hinner1⟩
    step with extend_cnt_spec (alloc.vec.Vec.new plan.room.Cnt) (alloc.vec.Vec.deref kc)
      (by simp [hkc2]; scalar_tac) as ⟨kx, hkx⟩
    obtain ⟨u, p, hu, hp, hpu⟩ := part_id he hn parts hparts 1 (by simp [hpe])
    have hpb : p = b := by simpa [hpe] using hp.symm
    subst hpb
    rw [vec_idx 1#usize hu]
    simp only [bind_ok]
    step with part_or_default_spec ra hwa a x hx 1#usize as ⟨ar, har⟩
    have hK0 : CntRep c1 (kidCnt P A N true E e x 0) := by
      rw [hc1]
      rcases hlb with rfl | rfl <;> simpa [kidB, partB_eq_kidCnt] using hr0
    step with count_of_spec rp ra P A N hin rows d low row arg (E.push (kidCnt P A N true E e x 0))
      (envRep_ops P N henv _) (alloc.vec.Vec.deref inner1)
      (by rw [deref_val, hinner1, hinner]; simpa [deref_val, Env.push] using opsRep_push _ _ _ _ hops hK0)
      (by rw [deref_val, hinner1, hinner]; simp; omega) u p hpu
      (hasExpr_partQ hhas (by simp [hpe])) ar _ har false as ⟨c2, hc2⟩
    step with cnt_vec_push_spec kx c2 (by rw [hkx]; simp [hkc2]; scalar_tac)
      as ⟨kx1, hkx1⟩
    have hkx1' : kx1.val = kc.val ++ [c2] := by rw [hkx1, hkx]; simp
    refine node_count_spec rp ra P A N hin _ E henv (alloc.vec.Vec.deref ops)
      (by rw [deref_val]; exact hops) hn he a x hx (alloc.vec.Vec.deref kx1) 0#usize _ ?_ true ?_
    · intro i hi hnd
      obtain ⟨h, r⟩ := hKc i hi hnd
      refine ⟨by simp [hkx1']; omega, ?_⟩
      have h0i : (0#usize : Usize).val + i = 0 + i := rfl
      simp only [deref_val, hkx1', h0i, List.getElem_append_left h]
      exact r
    · intro _ _
      refine ⟨by simp [hkx1', hkc2], ?_⟩
      simp only [deref_val, hkx1', List.getElem_append, hkc2]
      rcases hlb with rfl | rfl <;>
      · simp only [kidB, ↓reduceIte, partB_eq_kidCnt]
        simpa using hc2
  · rename_i hme
    exact node_count_spec rp ra P A N hin _ E henv (alloc.vec.Vec.deref ops)
      (by rw [deref_val]; exact hops) hn he a x hx (alloc.vec.Vec.deref kc) 0#usize _
      (by rw [deref_val]; exact hKc) true (fun _ hb => by simp [hb] at hme)

theorem pop_spec [policy : ReadPolicy P] (hin : BudgetInputs rp ra P A) (w : plan.room.Walk)
    (hw : WalkRep ra P A N reg M e1 mm w) (d : Usize)
    (henv : EnvRep rp ra P N ⟨rp, ra, w.rows, d, w.low, w.row, w.arg⟩ E0)
    (anc : List Expr) (o : Occ) (X : FoldsN) (s0 : WS) (pre : List plan.room.Visit)
    (V : plan.room.Visit) (s : WS)
    (hM : MidI rp ra P A N reg n M e1 mm E0 anc o X s0 pre V V.count.val s) :
    WB rp ra w d s.tup ⦃ r => ∃ y, r = .cont y ∧ ∃ t : WS, y = t.tup ∧
      PopI P A N reg n M e1 mm o X s0 pre V t ⦄ := by
  have hrep : Walkable P := hin.2.2.2.2.1
  have hword : 4294967295 ≤ Usize.max := by scalar_tac
  have hF := hM.fresh
  have hvb : 4 * s0.vals_w.val.length ≤ Usize.max := by
    have hc := hF.chain.left_of_append
    have hlen := chain_length_le hrep _ hc hF.hasA
    exact le_trans (Nat.mul_le_mul_left 4 hF.valsl) (pathSlots_bound (hrep.1) _ hc
      hF.hasA hlen (fun e he => hasExpr_parts_28 hrep (hF.hasA e he)))
  obtain ⟨V', hst, hocc, hkids, hcount, hvals, hprod, hnext, hpushed, hsaved⟩ := hM.item
  have htopv : s.top.val = anc.length + 1 := by rw [hM.top]; exact hF.depth
  have hLH := mid_loop_hyps rp ra P A N reg n M e1 mm E0 anc o X s0 pre V s hM V'
    (by rw [hvals, hF.vals]) hcount
  have hPO := pop_ok rp ra P A N reg n M e1 mm E0 anc o X s0 pre V s hM V' hst hkids
    (by rw [hvals, hF.vals])
  obtain ⟨out, ops_w, ops_c, abs, saved, kids, vals_w, vals_c, stack, top⟩ := s
  dsimp only at hM hst htopv hLH hPO
  simp only [WB, WS.tup]
  unfold plan.room.walk_root_loop0.body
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
  have hge : ¬ V'.next < V'.count := by
    have : V'.next.val = V'.count.val := by rw [hnext, hcount]
    scalar_tac
  simp only [hge, ↓reduceIte]
  have hW : EnvRep rp ra P N ⟨rp, ra, w.rows, d, w.low, w.row, w.arg⟩ o.W := by
    rw [hF.W]; exact envRep_ops P N henv _
  have hC : EnvRep rp ra P N ⟨rp, ra, w.rows, d, w.low, w.row, w.arg⟩ o.C := by
    rw [hF.C]; exact envRep_ops P N henv _
  have hpl28 : o.e.parts.length ≤ 2 ^ 28 := hasExpr_parts_28 hrep hF.has
  have hPR := ExprRep.parts_rep hk.1 hn
  obtain ⟨parts, hparts, hpartsv⟩ := node_parts_ids node (by rw [hPR.length_eq]; omega)
  have hcle : V'.count.val ≤ o.e.parts.length := by
    rw [hcv, kidOccs_length]; split
    · rename_i hp; obtain ⟨l, b, al, ab, -, h2, -⟩ := pushesL_body hp; rw [h2]; simp
    · exact min_le_left _ _
  have hs28 : stack.val.length ≤ 2 ^ 28 := hM.stl
  have hopwl : s0.ops_w.val.length ≤ 2 ^ 28 := by have := hF.opwl; have := hF.depth; omega
  have hopcl : s0.ops_c.val.length ≤ 2 ^ 28 := by have := hF.opcl; have := hF.depth; omega
  have hsa : AbsRep s0.abs.val o.abs := hF.abs
  have hcntB : ∀ (kw : List plan.room.Cnt) (vw : plan.room.Cnt) (conc : Bool) (E : Env),
      CntRep vw (cntNode P A N conc E o.e o.a (kidB P A N conc E o.e o.a)) →
      CntRep vw (cntB P A N conc E o.e o.a) := by
    intro _ vw conc E h; rw [cntB_unfold]; exact h
  cases hp : pushesL o.e o.a
  · -- no operand pushed
    have hpf : V'.pushed = false := by rw [hpushed, hp]; rfl
    simp only [hpf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hpw, hpc, hpa, hps⟩ := hM.plain (by rw [hp]; rfl)
    rw [hparts]
    simp only [bind_ok]
    apply spec_bind (pushes_spec hk.1 hn V'.occ.ann o.a hk.2.1)
    rintro ph rfl
    rw [loop4_eq]
    apply spec_bind (kids_loop2_spec P A N rp ra hin w.rows d w.low w.row w.arg o.W o.C hW hC
      ops_w ops_c (by rw [hpw]; exact hF.opw) (by rw [hpc]; exact hF.opc)
      (by rw [hpw]; omega) (by rw [hpc]; omega) vals_w vals_c V'.count V'.vals hn hk.1 hF.has
      V'.occ.ann o.a hk.2.1 parts hpartsv (pushesL o.e o.a) pushesL_bodyOp
      (kidV P A N reg o false) (kidV P A N reg o true) hLH.1 hLH.2.1 hLH.2.2)
    rintro ⟨kw, kc⟩ hKI
    obtain ⟨hKw, hKc, hQw, hQc, hcl⟩ := kidsInv_rep P A N hKI
    step with node_count_spec rp ra P A N hin _ o.W hW (alloc.vec.Vec.deref ops_w)
      (by rw [deref_val, hpw]; exact hF.opw) hn hk.1 V'.occ.ann o.a hk.2.1
      (alloc.vec.Vec.deref kw) 0#usize _ (by rw [deref_val]; exact hKw) false (fun h => by cases h)
      as ⟨vw, hvw⟩
    rw [counts_body_spec hk.1 hn]
    simp only [bind_ok]
    apply spec_bind (vc_spec rp ra P A N hin w.rows d w.low w.row w.arg o.C hC ops_c (by rw [hpc]; exact hF.opc)
      (by rw [hpc]; omega) hn hk.1 hF.has V'.occ.ann o.a hk.2.1 parts hpartsv kc hKc
      (by have := hKI.2.1; omega))
    rintro vc hvc
    have hvw' := hcntB kw.val vw false o.W hvw
    have hvc' := hcntB kc.val vc true o.C hvc
    step with abs_sum5_spec abs o.abs (by rw [hpa]; exact hsa) as ⟨sa, hsa'⟩
    have hsite : SiteRep rp ra P A N V'.occ.expr.val
        ⟨node, V'.occ.ann, V'.occ.frames, sa, alloc.vec.Vec.deref abs, alloc.vec.Vec.deref ops_w,
          alloc.vec.Vec.deref kw, alloc.vec.Vec.deref kc, vw, vc, V'.count, V'.prod⟩ o := by
      refine ⟨hn, hk.1, hF.has, hk.2.1, hk.2.2, hsa', ?_, ?_, ?_, ?_, ?_, hvw', hvc', ?_, ?_⟩
      · rw [deref_val, hpa]; exact hsa
      · rw [deref_val, hpw]; exact hF.opw
      · rw [deref_val]; exact hQw
      · rw [deref_val]; exact hQc
      · rw [deref_val]; exact hcl
      · intro g nl args he
        have hpb : pushesL o.e o.a = false := hp
        refine ⟨?_, ?_⟩
        · rw [hcv, kidOccs_plain' P A N reg o hpb]; simp
        · intro i hi
          obtain ⟨h1, h2⟩ := kidsInv_apply P A N hKI hp hcle g nl args he i hi
          exact ⟨by rw [deref_val]; exact h1, by simpa [deref_val] using h2⟩
      · rw [hprod, hF.prod]
    apply spec_bind (fold_spec rp ra P A N hin reg M e1 mm w hw _ o hW hC V'.occ.expr.val _ hsite
      out n (stepL P A N reg n M e1 mm X ((kidOccs P A N reg o).flatMap (occO P A N reg)))
      (by have h := hM.folds; rwa [hF.count, List.take_length] at h))
    rintro ⟨rr_fa, out1⟩ ⟨hrr, hX1, hroot1⟩
    simp only [plan.room.cnt_zero, bind_ok]
    step with cnt_resize_spec vals_w V'.vals as ⟨vals_w1, hvw1⟩
    step with cnt_resize_spec vals_c V'.vals as ⟨vals_c1, hvc1⟩
    step with alloc.vec.Vec.resize_spec plan.occurrences.Occurrence.Insts.CoreCloneClone kids
      V'.kids V'.occ (occ_clone _) as ⟨kids1, hkids1⟩
    have hPO' := hPO ops_w ops_c abs saved hpw hpc hpa hps vw vc hvw' hvc' rr_fa hrr out1 hX1 hroot1
      i8 (by omega) vals_w1 vals_c1 kids1 hvw1 hvc1 hkids1
    have hvw1l : vals_w1.val.length < Usize.max := by
      have hVv' : V'.vals.val = s0.vals_w.val.length := by rw [hvals, hF.vals]
      have hl := hM.valsl
      dsimp only at hl
      rw [hvw1, resize_take' _ _ _ (by rw [hVv']; omega), List.length_take]
      omega
    have hvc1l : vals_c1.val.length < Usize.max := by
      have hVv' : V'.vals.val = s0.vals_w.val.length := by rw [hvals, hF.vals]
      have hl := hM.valcl
      dsimp only at hl
      rw [hvc1, resize_take' _ _ _ (by rw [hVv']; omega), List.length_take]
      omega
    split
    · rename_i hz
      exact (spec_ok _).mpr ⟨_, rfl, _, rfl, hPO'.1 hz⟩
    · rename_i hz
      step with alloc.vec.Vec.push_spec vals_w1 vw hvw1l as ⟨vals_w2, hvw2⟩
      step with alloc.vec.Vec.push_spec vals_c1 vc hvc1l as ⟨vals_c2, hvc2⟩
      exact ⟨_, rfl, _, rfl, hPO'.2 vals_w2 vals_c2 hvw2 hvc2 hz⟩
  · -- the operand of the body pushed
    have hcnt2 : (kidOccs P A N reg o).length = 2 := by rw [kidOccs_length]; simp [hp]
    have hpt : V'.pushed = true := by rw [hpushed, hp, ← hcount, hcv, hcnt2]; rfl
    simp only [hpt, ↓reduceIte]
    obtain ⟨cw, cc, hw1, hc1, hcw, hcc, hsv, hal⟩ := hM.pushd (by rw [hp, ← hcount, hcv, hcnt2]; rfl)
    have hsvd : V'.saved.val = s0.saved.val.length := hsaved hpt
    step as ⟨k, hk'⟩
    have hkv : k.val = s0.abs.val.length := by
      rw [hk', hsvd]; simp [hsv]
    step with abs_restore_spec abs saved V'.saved k (by rw [hkv, hal]; omega)
      (by rw [hkv, hsvd, hsv]; simp) as ⟨abs1, habs1l, habs1t⟩
    step with alloc.vec.Vec.resize_spec plan.room.Abs.Insts.CoreCloneClone abs1 k
      ⟨0#u128, 0#u128⟩ (abs_clone _) as ⟨abs2, habs2⟩
    step with alloc.vec.Vec.resize_spec plan.room.Abs.Insts.CoreCloneClone saved V'.saved
      ⟨0#u128, 0#u128⟩ (abs_clone _) as ⟨saved1, hsaved1⟩
    have habs2v : abs2.val = s0.abs.val := by
      rw [habs2, resize_take' _ _ _ (by rw [habs1l, hkv, hal]; omega), habs1t, hsvd, hsv, hkv,
        List.drop_left, List.take_length]
    have hsaved1v : saved1.val = s0.saved.val := by
      rw [hsaved1, resize_take' _ _ _ (by rw [hsvd, hsv]; simp), hsvd, hsv, List.take_left]
    have hnonempty : 1 ≤ ops_w.val.length := by simp [hw1]
    step as ⟨i10, hi10⟩
    have hi10v : i10.val = s0.ops_w.val.length := by rw [hi10]; simp [hw1]
    simp only [plan.room.cnt_zero, bind_ok]
    step with cnt_resize_spec ops_w i10 as ⟨ops_w1, hopw1⟩
    step with cnt_resize_spec ops_c i10 as ⟨ops_c1, hopc1⟩
    have hopw1v : ops_w1.val = s0.ops_w.val := by
      rw [hopw1, resize_take' _ _ _ (by rw [hi10v, hw1]; simp), hi10v, hw1, List.take_left]
    have hopc1v : ops_c1.val = s0.ops_c.val := by
      rw [hopc1, resize_take' _ _ _ (by rw [hi10v, hc1, ← hF.opsl]; simp), hi10v, hc1, ← hF.opsl,
        List.take_left]
    rw [hparts]
    simp only [bind_ok]
    apply spec_bind (pushes_spec hk.1 hn V'.occ.ann o.a hk.2.1)
    rintro ph rfl
    apply spec_bind (kids_loop2_spec P A N rp ra hin w.rows d w.low w.row w.arg o.W o.C hW hC
      ops_w1 ops_c1 (by rw [hopw1v]; exact hF.opw) (by rw [hopc1v]; exact hF.opc)
      (by rw [hopw1v]; omega) (by rw [hopc1v]; omega) vals_w vals_c V'.count V'.vals hn hk.1 hF.has
      V'.occ.ann o.a hk.2.1 parts hpartsv (pushesL o.e o.a) pushesL_bodyOp
      (kidV P A N reg o false) (kidV P A N reg o true) hLH.1 hLH.2.1 hLH.2.2)
    rintro ⟨kw, kc⟩ hKI
    obtain ⟨hKw, hKc, hQw, hQc, hcl⟩ := kidsInv_rep P A N hKI
    step with node_count_spec rp ra P A N hin _ o.W hW (alloc.vec.Vec.deref ops_w1)
      (by rw [deref_val, hopw1v]; exact hF.opw) hn hk.1 V'.occ.ann o.a hk.2.1
      (alloc.vec.Vec.deref kw) 0#usize _ (by rw [deref_val]; exact hKw) false (fun h => by cases h)
      as ⟨vw, hvw⟩
    rw [counts_body_spec hk.1 hn]
    simp only [bind_ok]
    apply spec_bind (vc_spec rp ra P A N hin w.rows d w.low w.row w.arg o.C hC ops_c1 (by rw [hopc1v]; exact hF.opc)
      (by rw [hopc1v]; omega) hn hk.1 hF.has V'.occ.ann o.a hk.2.1 parts hpartsv kc hKc
      (by have := hKI.2.1; omega))
    rintro vc hvc
    have hvw' := hcntB kw.val vw false o.W hvw
    have hvc' := hcntB kc.val vc true o.C hvc
    step with abs_sum_spec abs2 o.abs (by rw [habs2v]; exact hsa) as ⟨sa, hsa'⟩
    have hsite : SiteRep rp ra P A N V'.occ.expr.val
        ⟨node, V'.occ.ann, V'.occ.frames, sa, alloc.vec.Vec.deref abs2, alloc.vec.Vec.deref ops_w1,
          alloc.vec.Vec.deref kw, alloc.vec.Vec.deref kc, vw, vc, V'.count, V'.prod⟩ o := by
      refine ⟨hn, hk.1, hF.has, hk.2.1, hk.2.2, hsa', ?_, ?_, ?_, ?_, ?_, hvw', hvc', ?_, ?_⟩
      · rw [deref_val, habs2v]; exact hsa
      · rw [deref_val, hopw1v]; exact hF.opw
      · rw [deref_val]; exact hQw
      · rw [deref_val]; exact hQc
      · rw [deref_val]; exact hcl
      · intro g nl args he
        obtain ⟨l, b, al, ab, hb, -, -⟩ := pushesL_body hp
        rw [he] at hb; cases hb
      · rw [hprod, hF.prod]
    apply spec_bind (fold_spec rp ra P A N hin reg M e1 mm w hw _ o hW hC V'.occ.expr.val _ hsite
      out n (stepL P A N reg n M e1 mm X ((kidOccs P A N reg o).flatMap (occO P A N reg)))
      (by have h := hM.folds; rwa [hF.count, List.take_length] at h))
    rintro ⟨rr_fa, out1⟩ ⟨hrr, hX1, hroot1⟩
    step with cnt_resize_spec vals_w V'.vals as ⟨vals_w1, hvw1⟩
    step with cnt_resize_spec vals_c V'.vals as ⟨vals_c1, hvc1⟩
    step with alloc.vec.Vec.resize_spec plan.occurrences.Occurrence.Insts.CoreCloneClone kids
      V'.kids V'.occ (occ_clone _) as ⟨kids1, hkids1⟩
    have hPO' := hPO ops_w1 ops_c1 abs2 saved1 hopw1v hopc1v habs2v hsaved1v vw vc hvw' hvc' rr_fa
      hrr out1 hX1 hroot1 i8 (by omega) vals_w1 vals_c1 kids1 hvw1 hvc1 hkids1
    have hvw1l : vals_w1.val.length < Usize.max := by
      have hVv' : V'.vals.val = s0.vals_w.val.length := by rw [hvals, hF.vals]
      have hl := hM.valsl
      dsimp only at hl
      rw [hvw1, resize_take' _ _ _ (by rw [hVv']; omega), List.length_take]
      omega
    have hvc1l : vals_c1.val.length < Usize.max := by
      have hVv' : V'.vals.val = s0.vals_w.val.length := by rw [hvals, hF.vals]
      have hl := hM.valcl
      dsimp only at hl
      rw [hvc1, resize_take' _ _ _ (by rw [hVv']; omega), List.length_take]
      omega
    split
    · rename_i hz
      exact (spec_ok _).mpr ⟨_, rfl, _, rfl, hPO'.1 hz⟩
    · rename_i hz
      step with alloc.vec.Vec.push_spec vals_w1 vw hvw1l as ⟨vals_w2, hvw2⟩
      step with alloc.vec.Vec.push_spec vals_c1 vc hvc1l as ⟨vals_c2, hvc2⟩
      exact ⟨_, rfl, _, rfl, hPO'.2 vals_w2 vals_c2 hvw2 hvc2 hz⟩

end Lemma.Link.RoomQ
