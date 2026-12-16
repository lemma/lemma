module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.Q12Occ
import all Aeneas.Data.List.List

/-! `plan::room` (`query_room`), `walk_root`: the loop that makes the counts of the parts of an
occurrence when its children are done (`kw`, `kc`): the count of a child where it is the same as
the count of the part (`Room.kidCnt`, the body of a `map` with its operand pushed), counted again
where it is not and the count or the quantities of the occurrence read it, zero otherwise. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

variable (P : Program) (A : Annotations) (N : Nat)

/-! ## Which parts are read, by expression -/

theorem bodyOp_needs1 {e : Expr} (hb : e.bodyOp?.isSome = true) (hm : bodyE e = false) :
    needsL e 1 = false := by
  cases e <;> simp_all [Expr.bodyOp?, bodyE, needsL]

theorem bodyOp_qneeds1 {e : Expr} (hb : e.bodyOp?.isSome = true) : qneedsL e 1 = false := by
  cases e <;> simp_all [Expr.bodyOp?, qneedsL]

theorem map_qneeds {e : Expr} (hm : bodyE e = true) (i : Nat) : qneedsL e i = false := by
  cases e <;> simp_all [bodyE, qneedsL]

theorem map_needs {e : Expr} (hm : bodyE e = true) (i : Nat) : needsL e i = true := by
  cases e <;> simp_all [bodyE, needsL]

theorem kidB_kidCnt (conc : Bool) (E : Env) (e : Expr) (a : Ann) (i : Nat)
    (h : ¬ (bodyE e = true ∧ i = 1)) (hi : i < e.parts.length) :
    kidB P A N conc E e a i = kidCnt P A N conc E e a i := by
  have h' : ¬ (bodyE e = true ∧ (i = 1 ∨ i = 2)) := by
    rintro ⟨hm, h1 | h2⟩
    · exact h ⟨hm, h1⟩
    · cases e <;> simp [bodyE] at hm <;> (simp [Expr.parts] at hi; omega)
  rw [kidB_eq_partB P A N conc E e a i h', partB_eq_kidCnt]

theorem kidCnt_part (conc : Bool) (E : Env) (e : Expr) (a : Ann) {i : Nat} {p : Expr}
    (h : e.parts[i]? = some p) :
    kidCnt P A N conc E e a i = cntB P A N conc E p (a.parts.getD i default) := by
  unfold kidCnt; rw [h]

theorem kidB_map1 (conc : Bool) (E : Env) (e : Expr) (a : Ann) (hm : bodyE e = true) {p : Expr}
    (h : e.parts[1]? = some p) :
    kidB P A N conc E e a 1 =
      cntB P A N conc (E.push (kidCnt P A N conc E e a 0)) p (a.parts.getD 1 default) := by
  cases e <;> simp only [bodyE, Bool.false_eq_true] at hm
  all_goals
    simp only [Expr.parts, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at h
    subst h
    simp only [kidB, ↓reduceIte]
    rfl

/-! ## The invariant of the loop -/

/-- What the counts of the parts hold at the part `j`: some count; where the count of the
expression reads it, `kidB`; where its quantities read it, `Room.kidCnt`; and below `count`,
outside the body of a pushed operand and of a `map`, `Room.kidCnt` (the arguments of an
application). -/
structure KidOk (W C : Env) (e : Expr) (a : Ann) (pushes : Bool) (count : Nat) (j : Nat)
    (kw kc : plan.room.Cnt) : Prop where
  clw : ∃ K, CntRep kw K
  clc : ∃ K, CntRep kc K
  needs : needsL e j = true →
    CntRep kw (kidB P A N false W e a j) ∧ CntRep kc (kidB P A N true C e a j)
  qneeds : qneedsL e j = true →
    CntRep kw (kidCnt P A N false W e a j) ∧ CntRep kc (kidCnt P A N true C e a j)
  app : j < count → ¬ (pushes = true ∧ j = 1) → bodyE e = false →
    CntRep kw (kidCnt P A N false W e a j)

/-- The loop has made the counts of the first `i` parts. -/
def KidsInv (W C : Env) (e : Expr) (a : Ann) (pushes : Bool) (count : Nat) (i : Nat)
    (kw kc : List plan.room.Cnt) : Prop :=
  kw.length = i ∧ kc.length = i ∧
    ∀ j (h1 : j < kw.length) (h2 : j < kc.length), KidOk P A N W C e a pushes count j kw[j] kc[j]

theorem kidsInv_push (W C : Env) (e : Expr) (a : Ann) (pushes : Bool) (count : Nat) (i : Nat)
    (kw kc : List plan.room.Cnt) (h : KidsInv P A N W C e a pushes count i kw kc)
    (x y : plan.room.Cnt) (hxy : KidOk P A N W C e a pushes count i x y) :
    KidsInv P A N W C e a pushes count (i + 1) (kw ++ [x]) (kc ++ [y]) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1], by simp [h2], fun j hj1 hj2 => ?_⟩
  by_cases hj : j < i
  · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    exact h3 j (by omega) (by omega)
  · have hji : j = i := by simp at hj1; omega
    subst hji
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simp only [h1, h2, Nat.sub_self, List.getElem_cons_zero]
    exact hxy

/-- The zero count where neither the count nor the quantities read the part, and the part is not
an argument below `count`. -/
theorem kidOk_zero (W C : Env) (e : Expr) (a : Ann) (pushes : Bool) (count : Nat) (j : Nat)
    (hn : needsL e j = false) (hq : qneedsL e j = false)
    (happ : j < count → ¬ (pushes = true ∧ j = 1) → bodyE e = false → False) :
    KidOk P A N W C e a pushes count j zeroC zeroC := by
  refine ⟨⟨_, zeroC_rep⟩, ⟨_, zeroC_rep⟩, fun h => ?_, fun h => ?_, fun h1 h2 h3 => (happ h1 h2 h3).elim⟩
  · rw [hn] at h; cases h
  · rw [hq] at h; cases h

/-- A count made again: of the part in the environment, the body of a `map` with the operand
pushed. -/
theorem kidOk_recount (W C : Env) (e : Expr) (a : Ann) (pushes : Bool) (count : Nat) (j : Nat)
    (hj : j < e.parts.length) (x y : plan.room.Cnt)
    (hx : CntRep x (if bodyE e = true ∧ j = 1 then kidB P A N false W e a j
      else kidCnt P A N false W e a j))
    (hy : CntRep y (if bodyE e = true ∧ j = 1 then kidB P A N true C e a j
      else kidCnt P A N true C e a j)) :
    KidOk P A N W C e a pushes count j x y := by
  refine ⟨⟨_, hx⟩, ⟨_, hy⟩, fun _ => ?_, fun hq => ?_, fun _ _ hm => ?_⟩
  · by_cases hm : bodyE e = true ∧ j = 1
    · obtain ⟨hm1, rfl⟩ := hm
      simp only [hm1, and_self, ↓reduceIte] at hx hy
      exact ⟨hx, hy⟩
    · simp only [hm, ↓reduceIte] at hx hy
      rw [kidB_kidCnt P A N false W e a j hm hj, kidB_kidCnt P A N true C e a j hm hj]
      exact ⟨hx, hy⟩
  · have hm : ¬ (bodyE e = true ∧ j = 1) := by
      rintro ⟨hm, -⟩; rw [map_qneeds hm] at hq; cases hq
    simp only [hm, ↓reduceIte] at hx hy
    exact ⟨hx, hy⟩
  · have hm' : ¬ (bodyE e = true ∧ j = 1) := by simp [hm]
    simp only [hm', ↓reduceIte] at hx
    exact hx

theorem vec_index_at {T : Type} (v : alloc.vec.Vec T) (i : Usize) {x : T} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok x := by
  rw [alloc.vec.Vec.index_slice_index]
  exact vec_idx i h

theorem envRep_ops {rp : ir.program.Program} {ra : ir.annotations.Annotations} {env : plan.room.Env}
    {E : Env} (h : EnvRep rp ra P N env E) (ops : List Cnt) : EnvRep rp ra P N env { E with ops } :=
  ⟨h.prog, h.ann, h.rows, h.d, h.dlt, h.low, h.row, h.arg, h.proj⟩

theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref, Slice.from_val]

theorem cnt_vec_push_spec (v : alloc.vec.Vec plan.room.Cnt) (x : plan.room.Cnt)
    (h : v.val.length < Usize.max) : alloc.vec.Vec.push v x ⦃ r => r.val = v.val ++ [x] ⦄ := by
  step as ⟨r, hr⟩
  exact hr

/-- The part `i` of an expression of the table: its id in the parts of the node. -/
theorem part_id {nodes : List ir.program.Node} {id : Nat} {node : ir.program.Node} {e : Expr}
    (he : ExprRep nodes id e) (hn : nodes[id]? = some node) (parts : alloc.vec.Vec Usize)
    (hp : ids parts = nodeParts node) (i : Nat) (hi : i < e.parts.length) :
    ∃ (u : Usize) (p : Expr), parts.val[i]? = some u ∧ e.parts[i]? = some p ∧ ExprRep nodes u.val p := by
  have hPR := ExprRep.parts_rep he hn
  have hrel := forall₂_ids_parts hp hPR
  have hl := hrel.length_eq
  refine ⟨parts.val[i]'(by omega), e.parts[i], List.getElem?_eq_getElem _, List.getElem?_eq_getElem _,
    ?_⟩
  exact List.forall₂_iff_get.mp hrel |>.2 i (by omega) hi

/-- The count made again of the part `i5`: of the part in the environment, the body of a `map`
with the operand pushed (the first count, at `0`). -/
theorem recount_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hin : BudgetInputs rp ra P A) (rows : U128) (d : Usize)
    (low row arg : Slice (alloc.vec.Vec (Usize × plan.room.Cnt))) (W C : Env)
    (hW : EnvRep rp ra P N ⟨rp, ra, rows, d, low, row, arg⟩ W)
    (hC : EnvRep rp ra P N ⟨rp, ra, rows, d, low, row, arg⟩ C)
    (ops_w ops_c : alloc.vec.Vec plan.room.Cnt) (hopw : OpsRep ops_w.val W.ops)
    (hopc : OpsRep ops_c.val C.ops) (hlw : ops_w.val.length < 2 ^ 29)
    (hlc : ops_c.val.length < 2 ^ 29) {id : Nat} {node : ir.program.Node}
    (hn : rp.exprs.nodes.val[id]? = some node) {e : Expr} (he : ExprRep rp.exprs.nodes.val id e)
    (hhas : P.HasExpr e) (a1 : plan.AnnRef) (x : Ann) (hx : AnnRefRep ra a1 x)
    (parts : alloc.vec.Vec Usize) (hparts : ids parts = nodeParts node) (pushed : Bool)
    (count : Nat) (hpl : e.parts.length ≤ 2 ^ 28)
    (kw kc : alloc.vec.Vec plan.room.Cnt) (i5 : Usize) (hie : i5.val < e.parts.length)
    (hI : KidsInv P A N W C e x pushed count i5.val kw.val kc.val) (map_body : Bool)
    (hmb : map_body = (bodyE e && decide (i5.val = 1))) :
    (do
      let s3 := alloc.vec.Vec.deref ops_w
      let inner_w ← alloc.vec.Vec.extend_from_slice plan.room.Cnt.Insts.CoreCloneClone
        (alloc.vec.Vec.new plan.room.Cnt) s3
      let s4 := alloc.vec.Vec.deref ops_c
      let inner_c ← alloc.vec.Vec.extend_from_slice plan.room.Cnt.Insts.CoreCloneClone
        (alloc.vec.Vec.new plan.room.Cnt) s4
      let (inner_w1, inner_c1) ←
        if map_body
        then
          do
          let c1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice plan.room.Cnt) kw 0#usize
          let inner_w2 ← alloc.vec.Vec.push inner_w c1
          let c2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice plan.room.Cnt) kc 0#usize
          let inner_c2 ← alloc.vec.Vec.push inner_c c2
          ok (inner_w2, inner_c2)
        else ok (inner_w, inner_c)
      let pa ← plan.room.part_or_default ra a1 i5
      let s5 := alloc.vec.Vec.deref inner_w1
      let i7 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) parts i5
      let c1 ← plan.room.count_of ⟨rp, ra, rows, d, low, row, arg⟩ s5 i7 pa false
      let kw2 ← alloc.vec.Vec.push kw c1
      let s6 := alloc.vec.Vec.deref inner_c1
      let c2 ← plan.room.count_of ⟨rp, ra, rows, d, low, row, arg⟩ s6 i7 pa true
      let kc2 ← alloc.vec.Vec.push kc c2
      ok (kw2, kc2) : Result (alloc.vec.Vec plan.room.Cnt × alloc.vec.Vec plan.room.Cnt)) ⦃ r =>
      KidsInv P A N W C e x pushed count (i5.val + 1) r.1.val r.2.val ⦄ := by
  have hwa : WfAnnotations ra := hin.2.2.2.1
  have hword : 4294967295 ≤ Usize.max := by scalar_tac
  step with extend_cnt_spec (alloc.vec.Vec.new plan.room.Cnt) ops_w.deref (by simp)
    as ⟨inner_w, hiw⟩
  step with extend_cnt_spec (alloc.vec.Vec.new plan.room.Cnt) ops_c.deref (by simp)
    as ⟨inner_c, hic⟩
  have hnew : (alloc.vec.Vec.new plan.room.Cnt).val = [] := by simp [alloc.vec.Vec.new]
  have hdw : (alloc.vec.Vec.deref ops_w).val = ops_w.val := by
    simp [alloc.vec.Vec.deref, Slice.from_val]
  have hdc : (alloc.vec.Vec.deref ops_c).val = ops_c.val := by
    simp [alloc.vec.Vec.deref, Slice.from_val]
  rw [hnew, hdw, List.nil_append] at hiw
  rw [hnew, hdc, List.nil_append] at hic
  apply spec_bind (Pₘ := fun (q : alloc.vec.Vec plan.room.Cnt × alloc.vec.Vec plan.room.Cnt) =>
    OpsRep q.1.val (if bodyE e = true ∧ i5.val = 1 then
      (W.push (kidCnt P A N false W e x 0)).ops else W.ops) ∧
    OpsRep q.2.val (if bodyE e = true ∧ i5.val = 1 then
      (C.push (kidCnt P A N true C e x 0)).ops else C.ops) ∧
    q.1.val.length < 2 ^ 29 + 1 ∧ q.2.val.length < 2 ^ 29 + 1)
  · split
    · rename_i hmb'
      have hm1 : bodyE e = true ∧ i5.val = 1 := by
        rw [hmb'] at hmb
        simp only [Bool.true_eq, Bool.and_eq_true, decide_eq_true_eq] at hmb
        exact ⟨hmb.1.symm ▸ rfl, hmb.2⟩
      obtain ⟨hl1, hl2, hk⟩ := hI
      have hk0 : 0 < kw.val.length := by rw [hl1]; omega
      have hc0 : 0 < kc.val.length := by rw [hl2]; omega
      obtain ⟨-, -, hn0, -, -⟩ := hk 0 hk0 hc0
      obtain ⟨hn0w, hn0c⟩ := hn0 (map_needs hm1.1 0)
      have hpl0 : 0 < e.parts.length := by
        cases e <;> simp [bodyE] at hm1 <;> simp [Expr.parts]
      rw [kidB_kidCnt P A N false W e x 0 (by omega) hpl0] at hn0w
      rw [kidB_kidCnt P A N true C e x 0 (by omega) hpl0] at hn0c
      rw [vec_idx 0#usize (List.getElem?_eq_getElem hk0)]
      simp only [bind_ok]
      step with cnt_vec_push_spec inner_w _ (by rw [hiw]; scalar_tac) as ⟨iw2, hiw2⟩
      rw [vec_idx 0#usize (List.getElem?_eq_getElem hc0)]
      simp only [bind_ok]
      step with cnt_vec_push_spec inner_c _ (by rw [hic]; scalar_tac) as ⟨ic2, hic2⟩
      refine ⟨?_, ?_, by rw [hiw2, hiw]; simp; omega, by rw [hic2, hic]; simp; omega⟩
      · simp only [hm1, and_self, ↓reduceIte]
        rw [hiw2, hiw]
        exact opsRep_push _ _ _ _ hopw hn0w
      · simp only [hm1, and_self, ↓reduceIte]
        rw [hic2, hic]
        exact opsRep_push _ _ _ _ hopc hn0c
    · rename_i hmb'
      have hm1 : ¬ (bodyE e = true ∧ i5.val = 1) := by
        rintro ⟨h1, h2⟩
        apply hmb'
        rw [hmb, h1, h2]
        rfl
      refine (spec_ok _).mpr ⟨?_, ?_, by rw [hiw]; omega, by rw [hic]; omega⟩
      · simp only [hm1, ↓reduceIte]; rw [hiw]; exact hopw
      · simp only [hm1, ↓reduceIte]; rw [hic]; exact hopc
  rintro ⟨inner_w1, inner_c1⟩ ⟨hq1, hq2, hq3, hq4⟩
  dsimp only at hq1 hq2 hq3 hq4
  step with part_or_default_spec ra hwa a1 x hx i5 as ⟨pa, hpa⟩
  obtain ⟨u, p, hu, hp, hpu⟩ := part_id he hn parts hparts i5.val hie
  rw [vec_idx i5 hu]
  simp only [bind_ok]
  have hpm : p ∈ e.parts := List.mem_of_getElem? hp
  have hEw := envRep_ops P N hW
    (if bodyE e = true ∧ i5.val = 1 then (W.push (kidCnt P A N false W e x 0)).ops else W.ops)
  have hEc := envRep_ops P N hC
    (if bodyE e = true ∧ i5.val = 1 then (C.push (kidCnt P A N true C e x 0)).ops else C.ops)
  step with count_of_spec rp ra P A N hin rows d low row arg _ hEw inner_w1.deref (by rw [deref_val]; exact hq1)
    (by rw [deref_val]; omega) u p hpu (hasExpr_partQ hhas hpm) pa _ hpa false
    as ⟨cw, hcw⟩
  step with cnt_vec_push_spec kw cw (by rw [hI.1]; scalar_tac) as ⟨kw2, hkw2⟩
  step with count_of_spec rp ra P A N hin rows d low row arg _ hEc inner_c1.deref (by rw [deref_val]; exact hq2)
    (by rw [deref_val]; omega) u p hpu (hasExpr_partQ hhas hpm) pa _ hpa true
    as ⟨cc, hcc⟩
  step with cnt_vec_push_spec kc cc (by rw [hI.2.1]; scalar_tac) as ⟨kc2, hkc2⟩
  rw [hkw2, hkc2]
  refine kidsInv_push P A N W C e x pushed count i5.val _ _ hI cw cc
    (kidOk_recount P A N W C e x pushed count i5.val hie cw cc ?_ ?_)
  · by_cases hm1 : bodyE e = true ∧ i5.val = 1
    · simp only [hm1, and_self, ↓reduceIte] at hcw ⊢
      have hp1 : e.parts[1]? = some p := hm1.2 ▸ hp
      rw [kidB_map1 P A N false W e x hm1.1 hp1]
      exact hcw
    · simp only [hm1, ↓reduceIte] at hcw ⊢
      rw [kidCnt_part P A N false W e x hp]
      exact hcw
  · by_cases hm1 : bodyE e = true ∧ i5.val = 1
    · simp only [hm1, and_self, ↓reduceIte] at hcc ⊢
      have hp1 : e.parts[1]? = some p := hm1.2 ▸ hp
      rw [kidB_map1 P A N true C e x hm1.1 hp1]
      exact hcc
    · simp only [hm1, ↓reduceIte] at hcc ⊢
      rw [kidCnt_part P A N true C e x hp]
      exact hcc

/-- A count of a child where it is the count of the part. -/
theorem kidOk_child (W C : Env) (e : Expr) (a : Ann) (pushed : Bool) (count : Nat) (VW VC : Nat → Cnt)
    (hpb : pushed = true → e.bodyOp?.isSome = true)
    (hVk : ∀ j < count, (pushed = true ∨ ¬ (bodyE e = true ∧ j = 1)) → ¬ (pushed = true ∧ j = 1) →
      VW j = kidCnt P A N false W e a j ∧ VC j = kidCnt P A N true C e a j)
    (hVm : pushed = true → bodyE e = true →
      VW 1 = kidB P A N false W e a 1 ∧ VC 1 = kidB P A N true C e a 1)
    (j : Nat) (hj : j < count) (hje : j < e.parts.length)
    (hcond : pushed = true ∨ ¬ (bodyE e = true ∧ j = 1))
    (x y : plan.room.Cnt) (hx : CntRep x (VW j)) (hy : CntRep y (VC j)) :
    KidOk P A N W C e a pushed count j x y := by
  refine ⟨⟨_, hx⟩, ⟨_, hy⟩, fun hn => ?_, fun hq => ?_, fun _ hp _ => (hVk j hj hcond hp).1 ▸ hx⟩
  · by_cases hm : bodyE e = true ∧ j = 1
    · obtain ⟨hm1, rfl⟩ := hm
      have hp : pushed = true := by
        rcases hcond with h | h
        · exact h
        · exact absurd ⟨hm1, rfl⟩ h
      obtain ⟨h1, h2⟩ := hVm hp hm1
      exact ⟨h1 ▸ hx, h2 ▸ hy⟩
    · rw [kidB_kidCnt P A N false W e a j hm hje, kidB_kidCnt P A N true C e a j hm hje]
      have hp : ¬ (pushed = true ∧ j = 1) := by
        rintro ⟨hp, rfl⟩
        have hm1 : bodyE e = false := by
          cases h : bodyE e
          · rfl
          · exact absurd ⟨h, rfl⟩ hm
        rw [bodyOp_needs1 (hpb hp) hm1] at hn
        cases hn
      obtain ⟨h1, h2⟩ := hVk j hj hcond hp
      exact ⟨h1 ▸ hx, h2 ▸ hy⟩
  · have hp : ¬ (pushed = true ∧ j = 1) := by
      rintro ⟨hp, rfl⟩
      rw [bodyOp_qneeds1 (hpb hp)] at hq
      cases hq
    obtain ⟨h1, h2⟩ := hVk j hj hcond hp
    exact ⟨h1 ▸ hx, h2 ▸ hy⟩

theorem body_bool' (e : Expr) (i5 : Usize) :
    (if bodyE e = true then ok (decide (i5 = 1#usize)) else ok false : Result Bool) ⦃ r =>
      r = (bodyE e && decide (i5.val = 1)) ⦄ := by
  cases bodyE e
  · simp
  · simp only [↓reduceIte, Bool.true_and, spec_ok]
    by_cases h : i5 = 1#usize
    · subst h; simp
    · have : i5.val ≠ 1 := by intro h'; apply h; scalar_tac
      simp [h, this]

theorem body_bool {nodes : List ir.program.Node} {id : Nat} {e : Expr} (he : ExprRep nodes id e)
    {n : ir.program.Node} (hn : nodes[id]? = some n) (i5 : Usize) :
    (do
      let b ← plan.room.counts_body n
      if b then ok (i5 = 1#usize) else ok false : Result Bool) ⦃ r =>
      r = (bodyE e && decide (i5.val = 1)) ⦄ := by
  rw [counts_body_spec he hn]
  simp only [bind_ok]
  cases bodyE e
  · simp
  · simp only [↓reduceIte, Bool.true_and, spec_ok]
    by_cases h : i5 = 1#usize
    · subst h; simp
    · have : i5.val ≠ 1 := by intro h'; apply h; scalar_tac
      simp [h, this]

/-- The loop of the counts of the parts (`loop2` of `walk_root`, with the operand of a body
pushed). -/
theorem kids_loop2_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hin : BudgetInputs rp ra P A) (rows : U128) (d : Usize)
    (low row arg : Slice (alloc.vec.Vec (Usize × plan.room.Cnt))) (W C : Env)
    (hW : EnvRep rp ra P N ⟨rp, ra, rows, d, low, row, arg⟩ W)
    (hC : EnvRep rp ra P N ⟨rp, ra, rows, d, low, row, arg⟩ C)
    (ops_w ops_c : alloc.vec.Vec plan.room.Cnt) (hopw : OpsRep ops_w.val W.ops)
    (hopc : OpsRep ops_c.val C.ops) (hlw : ops_w.val.length < 2 ^ 29)
    (hlc : ops_c.val.length < 2 ^ 29) (vals_w vals_c : alloc.vec.Vec plan.room.Cnt)
    (count vals : Usize) {id : Nat} {node : ir.program.Node}
    (hn : rp.exprs.nodes.val[id]? = some node) {e : Expr} (he : ExprRep rp.exprs.nodes.val id e)
    (hhas : P.HasExpr e) (a1 : plan.AnnRef) (x : Ann) (hx : AnnRefRep ra a1 x)
    (parts : alloc.vec.Vec Usize) (hparts : ids parts = nodeParts node) (pushed : Bool)
    (hpb : pushed = true → e.bodyOp?.isSome = true)
    (VW VC : Nat → Cnt)
    (hV : ∀ j < count.val, (pushed = true ∨ ¬ (bodyE e = true ∧ j = 1)) →
      ∃ (h1 : vals.val + j < vals_w.val.length) (h2 : vals.val + j < vals_c.val.length),
        CntRep vals_w.val[vals.val + j] (VW j) ∧ CntRep vals_c.val[vals.val + j] (VC j))
    (hVk : ∀ j < count.val, (pushed = true ∨ ¬ (bodyE e = true ∧ j = 1)) →
      ¬ (pushed = true ∧ j = 1) →
      VW j = kidCnt P A N false W e x j ∧ VC j = kidCnt P A N true C e x j)
    (hVm : pushed = true → bodyE e = true →
      VW 1 = kidB P A N false W e x 1 ∧ VC 1 = kidB P A N true C e x 1) :
    plan.room.walk_root_loop0_loop2 zeroC ra rp.exprs.nodes rp.exprs.slots rp.definitions
      rp.measures rp.root ra rows d low row arg ops_w ops_c vals_w vals_c count vals node a1 parts
      pushed (alloc.vec.Vec.new plan.room.Cnt) (alloc.vec.Vec.new plan.room.Cnt) 0#usize ⦃ r =>
      KidsInv P A N W C e x pushed count.val e.parts.length r.1.val r.2.val ⦄ := by
  have hrep : Walkable P := hin.2.2.2.2.1
  have hword : 4294967295 ≤ Usize.max := by scalar_tac
  have hpl : e.parts.length ≤ 2 ^ 28 := hasExpr_parts_28 hrep hhas
  have hPR := ExprRep.parts_rep he hn
  have hpartsl : parts.val.length = e.parts.length := by
    rw [← hPR.length_eq, ← hparts]; simp [Lemma.Link.ids]
  unfold plan.room.walk_root_loop0_loop2
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.room.Cnt × alloc.vec.Vec plan.room.Cnt × Usize) =>
      e.parts.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ e.parts.length ∧
      KidsInv P A N W C e x pushed count.val q.2.2.val q.1.val q.2.1.val)
  · rintro ⟨kw, kc, i5⟩ ⟨hi5, hI⟩
    dsimp only at hi5 hI ⊢
    unfold plan.room.walk_root_loop0_loop2.body
    by_cases hlt : i5 < alloc.vec.Vec.len parts
    · have hie : i5.val < e.parts.length := by
        have := (vec_len_lt parts i5).mp hlt; omega
      simp only [hlt, ↓reduceIte]
      rw [counts_body_spec he hn]
      simp only [bind_ok]
      apply spec_bind (body_bool' e i5)
      intro map_body hmb
      apply spec_bind (Pₘ := fun (q : alloc.vec.Vec plan.room.Cnt × alloc.vec.Vec plan.room.Cnt) =>
        KidsInv P A N W C e x pushed count.val (i5.val + 1) q.1.val q.2.val)
      · have hrec := recount_spec P A N rp ra hin rows d low row arg W C hW hC ops_w ops_c hopw hopc
          hlw hlc hn he hhas a1 x hx parts hparts pushed count.val hpl kw kc i5 hie hI map_body hmb
        have hzero : (needsL e i5.val = false) → (qneedsL e i5.val = false) →
            (i5.val < count.val → ¬ (pushed = true ∧ i5.val = 1) → bodyE e = false → False) →
            (do
              let kw2 ← alloc.vec.Vec.push kw zeroC
              let kc2 ← alloc.vec.Vec.push kc zeroC
              ok (kw2, kc2) : Result (alloc.vec.Vec plan.room.Cnt × alloc.vec.Vec plan.room.Cnt))
              ⦃ q => KidsInv P A N W C e x pushed count.val (i5.val + 1) q.1.val q.2.val ⦄ := by
          intro hn0 hq0 happ
          step with cnt_vec_push_spec kw zeroC (by rw [hI.1]; scalar_tac) as ⟨kw2, hkw2⟩
          step with cnt_vec_push_spec kc zeroC (by rw [hI.2.1]; scalar_tac) as ⟨kc2, hkc2⟩
          rw [hkw2, hkc2]
          exact kidsInv_push P A N W C e x pushed count.val i5.val _ _ hI _ _
            (kidOk_zero P A N W C e x pushed count.val i5.val hn0 hq0 happ)
        have hchild : i5.val < count.val → (pushed = true ∨ ¬ (bodyE e = true ∧ i5.val = 1)) →
            (do
              let i7 ← vals + i5
              let c1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice plan.room.Cnt)
                vals_w i7
              let kw2 ← alloc.vec.Vec.push kw c1
              let c2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice plan.room.Cnt)
                vals_c i7
              let kc2 ← alloc.vec.Vec.push kc c2
              ok (kw2, kc2) : Result (alloc.vec.Vec plan.room.Cnt × alloc.vec.Vec plan.room.Cnt))
              ⦃ q => KidsInv P A N W C e x pushed count.val (i5.val + 1) q.1.val q.2.val ⦄ := by
          intro hc hcond
          obtain ⟨h1, h2, hw, hc'⟩ := hV i5.val hc hcond
          step as ⟨i7, hi7⟩
          rw [vec_idx i7 (by rw [hi7]; exact List.getElem?_eq_getElem h1)]
          simp only [bind_ok]
          step with cnt_vec_push_spec kw _ (by rw [hI.1]; scalar_tac) as ⟨kw2, hkw2⟩
          rw [vec_idx i7 (by rw [hi7]; exact List.getElem?_eq_getElem h2)]
          simp only [bind_ok]
          step with cnt_vec_push_spec kc _ (by rw [hI.2.1]; scalar_tac) as ⟨kc2, hkc2⟩
          rw [hkw2, hkc2]
          exact kidsInv_push P A N W C e x pushed count.val i5.val _ _ hI _ _
            (kidOk_child P A N W C e x pushed count.val VW VC hpb hVk hVm i5.val hc hie hcond _ _ hw hc')
        have hneed : (i5.val < count.val → ¬ (pushed = true ∧ i5.val = 1) → bodyE e = false →
            False) →
            (do
              let b1 ← plan.room.needs_part node i5
              if b1 then
                (do
                  let s3 := alloc.vec.Vec.deref ops_w
                  let inner_w ← alloc.vec.Vec.extend_from_slice plan.room.Cnt.Insts.CoreCloneClone
                    (alloc.vec.Vec.new plan.room.Cnt) s3
                  let s4 := alloc.vec.Vec.deref ops_c
                  let inner_c ← alloc.vec.Vec.extend_from_slice plan.room.Cnt.Insts.CoreCloneClone
                    (alloc.vec.Vec.new plan.room.Cnt) s4
                  let (inner_w1, inner_c1) ←
                    if map_body
                    then
                      do
                      let c1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice plan.room.Cnt) kw 0#usize
                      let inner_w2 ← alloc.vec.Vec.push inner_w c1
                      let c2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice plan.room.Cnt) kc 0#usize
                      let inner_c2 ← alloc.vec.Vec.push inner_c c2
                      ok (inner_w2, inner_c2)
                    else ok (inner_w, inner_c)
                  let pa ← plan.room.part_or_default ra a1 i5
                  let s5 := alloc.vec.Vec.deref inner_w1
                  let i7 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) parts i5
                  let c1 ← plan.room.count_of ⟨rp, ra, rows, d, low, row, arg⟩ s5 i7 pa false
                  let kw2 ← alloc.vec.Vec.push kw c1
                  let s6 := alloc.vec.Vec.deref inner_c1
                  let c2 ← plan.room.count_of ⟨rp, ra, rows, d, low, row, arg⟩ s6 i7 pa true
                  let kc2 ← alloc.vec.Vec.push kc c2
                  ok (kw2, kc2))
              else
                (do
                  let b2 ← plan.room.quantities_need_part node i5
                  if b2 then
                    (do
                      let s3 := alloc.vec.Vec.deref ops_w
                      let inner_w ← alloc.vec.Vec.extend_from_slice plan.room.Cnt.Insts.CoreCloneClone
                        (alloc.vec.Vec.new plan.room.Cnt) s3
                      let s4 := alloc.vec.Vec.deref ops_c
                      let inner_c ← alloc.vec.Vec.extend_from_slice plan.room.Cnt.Insts.CoreCloneClone
                        (alloc.vec.Vec.new plan.room.Cnt) s4
                      let (inner_w1, inner_c1) ←
                        if map_body
                        then
                          do
                          let c1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice plan.room.Cnt) kw 0#usize
                          let inner_w2 ← alloc.vec.Vec.push inner_w c1
                          let c2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice plan.room.Cnt) kc 0#usize
                          let inner_c2 ← alloc.vec.Vec.push inner_c c2
                          ok (inner_w2, inner_c2)
                        else ok (inner_w, inner_c)
                      let pa ← plan.room.part_or_default ra a1 i5
                      let s5 := alloc.vec.Vec.deref inner_w1
                      let i7 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) parts i5
                      let c1 ← plan.room.count_of ⟨rp, ra, rows, d, low, row, arg⟩ s5 i7 pa false
                      let kw2 ← alloc.vec.Vec.push kw c1
                      let s6 := alloc.vec.Vec.deref inner_c1
                      let c2 ← plan.room.count_of ⟨rp, ra, rows, d, low, row, arg⟩ s6 i7 pa true
                      let kc2 ← alloc.vec.Vec.push kc c2
                      ok (kw2, kc2))
                  else
                    (do
                      let kw2 ← alloc.vec.Vec.push kw zeroC
                      let kc2 ← alloc.vec.Vec.push kc zeroC
                      ok (kw2, kc2))) : Result (alloc.vec.Vec plan.room.Cnt × alloc.vec.Vec plan.room.Cnt))
              ⦃ q => KidsInv P A N W C e x pushed count.val (i5.val + 1) q.1.val q.2.val ⦄ := by
          intro happ
          apply spec_bind (needs_part_spec he hn i5)
          intro b1 hb1
          subst hb1
          by_cases h1 : needsL e i5.val = true
          · simp only [h1, ↓reduceIte]
            exact hrec
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            apply spec_bind (quantities_need_part_spec he hn i5)
            intro b2 hb2
            subst hb2
            by_cases h2 : qneedsL e i5.val = true
            · simp only [h2, ↓reduceIte]
              exact hrec
            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
              exact hzero (by simpa using h1) (by simpa using h2) happ
        by_cases hc : i5 < count
        · have hc' : i5.val < count.val := by scalar_tac
          simp only [hc, ↓reduceIte]
          cases pushed
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hm : map_body = true
            · rw [ite_eq_left hm]
              refine hneed ?_
              intro _ _ hm2
              rw [hmb] at hm
              simp [hm2] at hm
            · rw [ite_eq_right hm]
              refine hchild hc' (Or.inr ?_)
              rintro ⟨h1, h2⟩
              apply hm
              rw [hmb, h1, h2]
              rfl
          · simp only [↓reduceIte]
            exact hchild hc' (Or.inl rfl)
        · have hc' : ¬ i5.val < count.val := by scalar_tac
          simp only [hc, ↓reduceIte]
          exact hneed (fun h => absurd h hc')
      · rintro ⟨q1, q2⟩ hq
        dsimp only at hq ⊢
        have : i5.val + 1 ≤ Usize.max := by omega
        step as ⟨i6, hi6⟩
        refine ⟨by omega, by rw [hi6]; exact hq, by omega⟩
    · have hge : ¬ i5.val < e.parts.length := by
        intro h
        exact hlt ((vec_len_lt parts i5).mpr (by omega))
      simp only [hlt, ↓reduceIte, spec_ok]
      have : i5.val = e.parts.length := by omega
      rw [← this]
      exact hI
  · refine ⟨by simp, ?_⟩
    refine ⟨by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new], fun j h1 _ => ?_⟩
    simp [alloc.vec.Vec.new] at h1

end Lemma.Link.RoomQ
