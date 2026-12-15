module
public import Specification.Link.Plan
public import Proofs.Reasons.LengthsWalkInner

/-! The outer loop of `lengths_reasons::walk`: the worklist is `LEnum`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open Classical

theorem annSizes_zip_snd {α : Type} (l : List α) (xs : List Ann) :
    annSizes ((l.zip xs).map Prod.snd) ≤ annSizes xs := by
  induction l generalizing xs with
  | nil => simp [annSizes]
  | cons a l ih =>
    cases xs with
    | nil => simp [annSizes]
    | cons x xs =>
      simp only [List.zip_cons_cons, List.map_cons, annSizes]
      have := ih xs
      omega

/-- The evidence of the positions of the parts of a position is a part of its evidence. -/
theorem kidsOf_ann (nx : Nat) (q : LPos) :
    annSizes ((lenKidsOf nx q).map fun p => p.item.ann) ≤ annSizes q.item.ann.parts := by
  have h : (lenKidsOf nx q).map (fun p => p.item.ann) =
      (q.item.expr.parts.zip q.item.ann.parts).map Prod.snd := by
    apply List.ext_getElem?
    intro i
    simp only [lenKidsOf, childrenOf, List.getElem?_map, List.getElem?_zipIdx]
    cases (q.item.expr.parts.zip q.item.ann.parts)[i]? <;> simp [LItem.ann]
  rw [h]
  exact annSizes_zip_snd _ _

/-- The invariant of the outer loop of the walk. -/
structure WInv (e0 : Expr) (S : Nat) (L0 : LItem) (T : List LPos) (nx : Nat) : Prop where
  root : T[0]? = some ⟨L0, [], 0, 0⟩
  sound : ∀ j p, T[j]? = some p → 0 < j → ∃ q, T[p.parent]? = some q ∧ p.parent < j ∧
    (childrenOf q.item.1 q.item.2.1 q.item.2.2.1 q.item.expr q.item.ann)[p.idx]? = some p.item ∧
      p.path = q.path ++ [p.idx]
  complete : ∀ j q, T[j]? = some q → j < nx → ∀ i ch,
    (childrenOf q.item.1 q.item.2.1 q.item.2.2.1 q.item.expr q.item.ann)[i]? = some ch →
      ∃ c p, T[c]? = some p ∧ 0 < c ∧ p.parent = j ∧ p.idx = i ∧ p.item = ch
  le : nx ≤ T.length
  sub : ∀ p ∈ T, p.item.expr.Sub e0
  bnd : ∀ p ∈ T, p.item.2.2.1.length + annSize p.item.ann ≤ S ∧ p.path.length + annSize p.item.ann ≤ S
  meas : nx + annSizes ((T.drop nx).map fun p => p.item.ann) ≤ S

theorem WInv.step {e0 : Expr} {S : Nat} {L0 : LItem} {T : List LPos} {nx : Nat}
    (h : WInv e0 S L0 T nx) (q : LPos) (hq : T[nx]? = some q) :
    WInv e0 S L0 (T ++ lenKidsOf nx q) (nx + 1) := by
  have hnx : nx < T.length := (List.getElem?_eq_some_iff.mp hq).1
  have hget : ∀ j, j < T.length → (T ++ lenKidsOf nx q)[j]? = T[j]? := fun j hj =>
    List.getElem?_append_left hj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 := h.root
    have : 0 < T.length := (List.getElem?_eq_some_iff.mp h0).1
    rw [hget 0 this]; exact h0
  · intro j p hp hj
    by_cases hjT : j < T.length
    · rw [hget j hjT] at hp
      obtain ⟨q', hq', hlt, hch, hpath⟩ := h.sound j p hp hj
      exact ⟨q', by rw [hget _ (by omega)]; exact hq', hlt, hch, hpath⟩
    · have hjge : T.length ≤ j := by omega
      rw [List.getElem?_append_right hjge] at hp
      obtain ⟨ch, hch, rfl⟩ := kidsOf_get_inv nx q (j - T.length) p hp
      refine ⟨q, by rw [hget nx hnx]; exact hq, by simp; omega, ?_, ?_⟩
      · simpa using hch
      · simp
  · intro j q' hq' hj i ch hch
    by_cases hjT : j < T.length
    · rw [hget j hjT] at hq'
      by_cases hjn : j < nx
      · obtain ⟨c, p, hp, hc, hpar, hidx, hit⟩ := h.complete j q' hq' hjn i ch hch
        exact ⟨c, p, by rw [hget c (List.getElem?_eq_some_iff.mp hp).1]; exact hp, hc, hpar, hidx, hit⟩
      · have hjn' : j = nx := by omega
        subst hjn'
        rw [hq] at hq'
        cases hq'
        refine ⟨T.length + i, ⟨ch, q.path ++ [i], j, i⟩, ?_, by omega, rfl, rfl, rfl⟩
        rw [List.getElem?_append_right (by omega)]
        simpa using kidsOf_get j q i ch hch
    · exfalso
      omega
  · simp; omega
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact h.sub p hp
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
      have hc1 : c.1 ∈ childrenOf q.item.1 q.item.2.1 q.item.2.2.1 q.item.expr q.item.ann :=
        List.fst_mem_of_mem_zipIdx hc
      exact Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single (children_mem_expr _ _ _ _ _ c.1 hc1))
        (h.sub q (List.mem_of_getElem? hq))
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact h.bnd p hp
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
      have hc1 : c.1 ∈ childrenOf q.item.1 q.item.2.1 q.item.2.2.1 q.item.expr q.item.ann :=
        List.fst_mem_of_mem_zipIdx hc
      have h1 := children_bl_length _ _ _ _ _ c.1 hc1
      have h2 := annSize_child (children_mem_ann _ _ _ _ _ c.1 hc1)
      have h3 := h.bnd q (List.mem_of_getElem? hq)
      simp only [List.length_append, List.length_singleton]
      constructor <;> omega
  · have hdrop := drop_eq_cons T nx q hq
    have hd2 : (T ++ lenKidsOf nx q).drop (nx + 1) = T.drop (nx + 1) ++ lenKidsOf nx q :=
      List.drop_append_of_le_length (by omega)
    have hm := h.meas
    rw [hdrop] at hm
    simp only [List.map_cons, annSizes] at hm
    have hk := kidsOf_ann nx q
    have hq2 : annSize q.item.ann = 1 + annSizes q.item.ann.parts := by
      rw [annSize_eq, annSizes_eq]
    rw [hd2, List.map_append, annSizes_append]
    omega


/-- The outer loop of `walk`. -/
theorem walk_outer_spec (s : Slice plan.occurrences.Application) (rows : Usize)
    (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program) (A : Annotations)
    (N : Nat) (hw : WfAnnotations ra) (hP : ProgramRep rp P) (hAll : AnnRepAll ra A)
    (hl : LengthsRep ⟨rp, ra, s, rows⟩ rp ra P A N)
    (d : Usize) (dl : Nat) (hd : NatRep d dl) (e0 : Expr) (S : Nat) (hS : S ≤ 4294967295)
    (L0 : LItem) (hcnt : ∀ u : Expr, u.Sub e0 → u.parts.length < nameLimit)
    (T : List LPos) (nodes : alloc.vec.Vec plan.lengths_reasons.Walked)
    (hT : List.Forall₂ (WalkedRep rp ra P A N dl) nodes.val T) (nx : Nat) (next : Usize)
    (hnext : next.val = nx) (hinv : WInv e0 S L0 T nx) :
    plan.lengths_reasons.walk_loop0 rp ra s rows d rp ra nodes next ⦃ r =>
      ∃ T' : List LPos, List.Forall₂ (WalkedRep rp ra P A N dl) r.val T' ∧ LEnum T' L0 ∧
        T'.length ≤ S ⦄ := by
  have hl0 := hl
  unfold plan.lengths_reasons.walk_loop0 plan.lengths_reasons.walk_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (qq : alloc.vec.Vec plan.lengths_reasons.Walked × Usize) => S - qq.2.val)
    (inv := fun qq => ∃ T : List LPos, List.Forall₂ (WalkedRep rp ra P A N dl) qq.1.val T ∧
      WInv e0 S L0 T qq.2.val)
  · rintro ⟨cur, nxt⟩ ⟨T, hT, hinv⟩
    simp only at hT hinv ⊢
    have hlen := hT.length_eq
    by_cases hlt : nxt < alloc.vec.Vec.len cur
    · simp only [hlt, ↓reduceIte, alloc.vec.Vec.index_slice_index]
      have hlt' : nxt.val < T.length := by have := (vec_len_lt cur nxt).mp hlt; omega
      obtain ⟨q, hq⟩ : ∃ q, T[nxt.val]? = some q := ⟨T[nxt.val], by simp [hlt']⟩
      obtain ⟨w, hwc, hwrep⟩ := forall₂_getElem?' hT hq
      rw [vec_idx nxt hwc]
      simp only [bind_ok]
      have hqmem : q ∈ T := List.mem_of_getElem? hq
      have hsubq := hinv.sub q hqmem
      have hcq := hcnt _ hsubq
      obtain ⟨n, hn⟩ := PremNode_of_rep hwrep.expr
      rw [vec_idx w.expr hn]
      simp only [bind_ok]
      have hfit := nodeParts_fit_of_counted hwrep.expr hn hcq
      obtain ⟨parts, hparts, hids⟩ := node_parts_ids n hfit
      rw [hparts]
      simp only [bind_ok]
      obtain ⟨count, hcount, hcountv⟩ := AnnRefRep.parts_len hwrep.ann
      rw [hcount]
      simp only [bind_ok]
      obtain ⟨o, ho, hmatch⟩ := ExprRep.body_op_rep hwrep.expr hn
      rw [ho]
      simp only [bind_ok]
      have hbody : o.isSome = q.item.expr.bodyOp?.isSome := by
        revert hmatch
        rcases o with _ | ⟨a, b⟩ <;> rcases hbo : q.item.expr.bodyOp? with _ | ⟨x, y⟩ <;> simp
      have hpr := ExprRep.parts_rep hwrep.expr hn
      have hparts_rep : List.Forall₂ (ExprRep rp.exprs.nodes.val) (ids parts) q.item.expr.parts := by
        rw [hids]; exact hpr
      have hnew := hinv.step q hq
      have hmeas := hnew.meas
      have hT'len : (T ++ lenKidsOf nxt.val q).length ≤ S := by
        have h1 := annSizes_ge_length (((T ++ lenKidsOf nxt.val q).drop (nxt.val + 1)).map fun p => p.item.ann)
        simp only [List.length_map, List.length_drop] at h1
        omega
      have hkids : ∀ ch ∈ childrenOf q.item.1 q.item.2.1 q.item.2.2.1 q.item.expr q.item.ann,
          ch.expr.parts.length < nameLimit := by
        intro ch hch
        exact hcnt _ (Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single (children_mem_expr _ _ _ _ _ ch hch)) hsubq)
      have hb := hinv.bnd q hqmem
      have hSle := usize_max_ge_32
      have hpos := annSize_pos q.item.ann
      simp only [List.length_append] at hT'len
      step with walk_inner_spec s rows rp ra P A N hw hP hAll hl0 d dl hd T cur hT nxt.val q hq nxt rfl
        parts hparts_rep count (by rw [hcountv]) o.isSome hbody hkids hcq (by omega) (by omega)
        (by omega) as ⟨cur1, hcur1⟩
      step as ⟨n1, hn1⟩
      refine ⟨⟨T ++ lenKidsOf nxt.val q, hcur1, ?_⟩, ?_⟩
      · rw [hn1]; exact hnew
      · rw [hn1]
        have := hnew.le
        omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : T.length ≤ nxt.val := by
        have : ¬ nxt.val < cur.val.length := fun h => hlt ((vec_len_lt cur nxt).mpr h)
        omega
      have hnx : nxt.val = T.length := le_antisymm hinv.le hge
      refine ⟨T, hT, ⟨hinv.root, hinv.sound, ?_⟩, ?_⟩
      · intro j q hq i ch hch
        exact hinv.complete j q hq (by have := (List.getElem?_eq_some_iff.mp hq).1; omega) i ch hch
      · have := hinv.meas
        rw [hnx, List.drop_length] at this
        simp [annSizes] at this
        omega
  · exact ⟨T, hT, by rw [hnext]; exact hinv⟩


/-- `walk`: the worklist of the walk of an expression and its evidence is `LEnum`. -/
theorem walk_spec (lens : plan.lengths.Lengths) (rp : ir.program.Program)
    (ra : ir.annotations.Annotations) (P : Program) (A : Annotations) (N : Nat)
    (hw : WfAnnotations ra) (hP : ProgramRep rp P) (hAll : AnnRepAll ra A)
    (hl : LengthsRep lens rp ra P A N) (d : Usize) (dl : Nat) (hd : NatRep d dl)
    (frames : U128) (F : Nat) (hF : frames.val = min F planCap) (expr : Usize) (e : Expr)
    (hexpr : ExprRep rp.exprs.nodes.val expr.val e) (a : plan.AnnRef) (x : Ann)
    (hann : AnnRefRep ra a x) (hS : annSize x ≤ 4294967295)
    (hcnt : ∀ u : Expr, u.Sub e → u.parts.length < nameLimit) :
    plan.lengths_reasons.walk lens d frames expr a ⦃ r =>
      ∃ T : List LPos, List.Forall₂ (WalkedRep rp ra P A N dl) r.val T ∧
        LEnum T (F, false, [], e, x) ∧ T.length ≤ annSize x ⦄ := by
  obtain ⟨p, an, s, rows⟩ := lens
  have hl0 := hl
  obtain ⟨rfl, rfl, hxs, hrows⟩ := hl
  unfold plan.lengths_reasons.walk
  have hjud := judged_spec ⟨p, an, s, rows⟩ p an P A N hw hP hAll hl0 d dl hd
    { expr, ann := a, frames, in_body := false, bl := alloc.vec.Vec.new Usize,
      path := alloc.vec.Vec.new Usize, parent := 0#usize, index := 0#usize, failing := false,
      mismatch := false } (F, false, [], e, x) hexpr hann hF rfl
    (by simp [alloc.vec.Vec.new]) (hcnt e (Relation.ReflTransGen.refl))
  step with hjud as ⟨w, hwe, hwa, hwf, hwb, hwl, hwp, hwpar, hwind, hwfail, hwmis⟩
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new plan.lengths_reasons.Walked) w
    (by simp; scalar_tac) as ⟨nodes, hnodes⟩
  have hT : List.Forall₂ (WalkedRep p an P A N dl) nodes.val
      [⟨(F, false, [], e, x), [], 0, 0⟩] := by
    rw [hnodes]
    simp only [alloc.vec.Vec.new]
    refine List.Forall₂.cons ?_ List.Forall₂.nil
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hwfail, hwmis⟩
    · simp only [hwe]; exact hexpr
    · simp only [hwa]; exact hann
    · simp only [hwf]; exact hF
    · simp only [hwb]
    · simp only [hwl]; exact List.Forall₂.nil
    · simp only [hwp]; exact List.Forall₂.nil
    · simp only [hwpar]; rfl
    · simp only [hwind]; rfl
  have hinv : WInv e (annSize x) (F, false, [], e, x) [⟨(F, false, [], e, x), [], 0, 0⟩] 0 := by
    refine ⟨rfl, ?_, ?_, by simp, ?_, ?_, ?_⟩
    · intro j p hp hj
      have : j = 0 := by
        by_contra hne
        have : ([⟨(F, false, [], e, x), [], 0, 0⟩] : List LPos)[j]? = none := by
          apply List.getElem?_eq_none; simp; omega
        rw [this] at hp; cases hp
      omega
    · intro j q hq hj; omega
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact Relation.ReflTransGen.refl
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      simp
    · simp [annSizes]
  have hS' : annSize x ≤ 4294967295 := hS
  exact walk_outer_spec s rows p an P A N hw hP hAll hl0 d dl hd e (annSize x) hS'
    (F, false, [], e, x) hcnt [⟨(F, false, [], e, x), [], 0, 0⟩] nodes hT 0 0#usize rfl hinv

end Lemma.Link
