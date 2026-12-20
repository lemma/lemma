module
public import Proofs.Reasons.RankingKidInv
public import Proofs.Reasons.RankingLeast
public import Proofs.CommonRust

/-! `children` of `engine/src/core/plan/ranking_reasons.rs`: the nodes of the walk below a node are the
children of its position (`rkKids`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Ir.Typing Lemma.Proofs

/-- The facts of a node of the walk that stands for a position. -/
theorem WRep.fits {P rp ra w p} (hw : WRep P rp ra w p) : Ann.Fits p.t p.e := hw.1.2.2.2.2.2.1

theorem WRep.scopeWF {P rp ra w p} (hw : WRep P rp ra w p) : Scope.WF P p.Γ := hw.1.2.2.2.2.1

/-- A node of the walk for a child of the position, from the pieces that `children` makes. -/
theorem rr_kid_rep {P : Program} {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {w : plan.ranking_reasons.Walked} {p q : RPos} {i : Nat} (hw : WRep P rp ra w p)
    (hk : rkKid P p i = some q) (S : Nat) (hS : p.Within S) (hSN : S < nodeLimit)
    (x : Usize) (ann : plan.AnnRef) (s' : plan.typing.Scope) (v5 : alloc.vec.Vec (Usize × Usize))
    (path1 : alloc.vec.Vec Usize) (b : Bool) (hE : ExprRep rp.exprs.nodes.val x.val q.e)
    (hA : AnnRefRep ra ann q.a) (hs' : ScopeRep s' q.Γ)
    (hv5 : v5.val.map (fun r => (r.1.val, r.2.val)) = q.ops)
    (hp : path1.val.map (·.val) = q.path) (hb : b = q.named) :
    WRep P rp ra (plan.ranking_reasons.Walked.mk (plan.ranking.Item.mk x ann s' v5) path1 b) q := by
  obtain ⟨hpath, hfit, hwf, hsz, hwithin⟩ := rkKid_inv hw.scopeWF hw.fits hk
  have hpS := hS.2.2
  have hps : p.t.size ≤ S := by have := hS.1; omega
  refine ⟨⟨hE, hs', hv5, hA, hwf, hfit, (show q.t.size < nodeLimit by omega)⟩, hp, hb⟩


/-- The children of the position that the loop of `children` has made at the parts below `i`. -/
def KidsRep (P : Program) (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (out : alloc.vec.Vec plan.ranking_reasons.Walked) (L : List (Nat × RPos)) : Prop :=
  List.Forall₂ (fun (k : plan.ranking_reasons.Walked) (iq : Nat × RPos) => WRep P rp ra k iq.2)
    out.val L

theorem rkKids_succ (P : Program) (p : RPos) (i : Nat) :
    rkKids P p (i + 1) = rkKids P p i ++ ((rkKid P p i).map (i, ·)).toList := by
  unfold rkKids
  rw [List.range_succ, List.filterMap_append]
  cases h : (rkKid P p i).map (i, ·) <;> simp [h]


theorem rkKids_stop {P : Program} {p : RPos} {m n : Nat} (h : ∀ j, m ≤ j → rkKid P p j = none)
    (hmn : m ≤ n) : rkKids P p n = rkKids P p m := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [rkKids_succ, ih, h n hn]; simp

theorem rr_children_loop (hL : Decide.leastType) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) {w : plan.ranking_reasons.Walked} {p : RPos}
    (hw : WRep P rp ra w p) (S : Nat) (hS : p.Within S) (hSN : S < nodeLimit)
    (node : ir.program.Node) (parts : alloc.vec.Vec Usize)
    (view : ids parts = nodeParts node) (count : Usize) (body : Option (Usize × Usize))
    (hparts : List.Forall₂ (fun (u : Usize) (e : Expr) => ExprRep rp.exprs.nodes.val u.val e)
      parts.val p.e.parts)
    (hcount : count.val = p.a.parts.length)
    (hbody : match body, p.e.bodyOp? with
      | none, none => True
      | some (x, y), some (l, b) => parts.val = [x, y] ∧ ExprRep rp.exprs.nodes.val x.val l ∧
          ExprRep rp.exprs.nodes.val y.val b
      | _, _ => False)
    (out : alloc.vec.Vec plan.ranking_reasons.Walked) (i1 : Usize)
    (hi1 : i1.val ≤ p.e.parts.length) (hout : KidsRep P rp ra out (rkKids P p i1.val)) :
    plan.ranking_reasons.children_loop rp.exprs.nodes rp.exprs.slots rp.definitions rp.measures rp.root ra
      w.item.ann w.item.scope w.item.ops w.path w.named node parts.len count body out i1 ⦃ r =>
      KidsRep P rp ra r (rkKids P p p.e.parts.length) ⦄ := by
  have hfitlen := (Lemma.Ir.fits_parts hw.fits).1
  have hplen := hparts.length_eq
  have hbig := nodeLimit_room.1
  have hps : p.t.size ≤ S := by have := hS.1; omega
  unfold plan.ranking_reasons.children_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Option (Usize × Usize) × alloc.vec.Vec plan.ranking_reasons.Walked × Usize) =>
      p.e.parts.length - q.2.2.val)
    (inv := fun q => q.1 = body ∧ q.2.2.val ≤ p.e.parts.length ∧
      KidsRep P rp ra q.2.1 (rkKids P p q.2.2.val))
  · rintro ⟨body1, out1, i2⟩ ⟨hb1, hi2, hk⟩
    simp only at hb1 hi2 hk ⊢
    subst hb1
    unfold plan.ranking_reasons.children_loop.body
    by_cases hlt0 : i2.val < p.e.parts.length ∧ i2.val < p.a.parts.length
    · have hlt : i2.val < p.e.parts.length := hlt0.1
      have hlta : i2.val < p.a.parts.length := hlt0.2
      have hlt1 : i2 < alloc.vec.Vec.len parts := (vec_len_lt parts i2).mpr (by omega)
      have hlt2 : i2 < count := by scalar_tac
      simp only [hlt1, hlt2, ↓reduceIte]
      obtain ⟨e', hpe⟩ : ∃ e', p.e.parts[i2.val]? = some e' := ⟨_, List.getElem?_eq_getElem hlt⟩
      obtain ⟨a', hpa⟩ : ∃ a', p.a.parts[i2.val]? = some a' := ⟨_, List.getElem?_eq_getElem hlta⟩
      obtain ⟨ann, hann, hannrep⟩ := AnnRefRep.part hin.2.2.2.1 hw.1.2.2.2.1 i2 hlta
      have hga : p.a.parts[i2.val] = a' := by
        have := List.getElem?_eq_getElem hlta
        rw [hpa] at this
        exact (Option.some.inj this).symm
      rw [hga] at hannrep
      rw [hann]
      simp only [bind_ok]
      step with rr_copy_path (alloc.vec.Vec.deref w.path) as ⟨pc, hpc⟩
      have hpl : w.path.val.length = p.path.length := by
        have := congrArg List.length hw.2.1
        simpa using this
      have hcapp : pc.val.length < Usize.max := by
        rw [hpc, Lemma.Proofs.deref_val, hpl]
        have := hS.2.2
        have := Lemma.Ir.Typing.Ann.size_pos p.t
        omega
      step as ⟨path1, hpath1⟩
      rcases hbo : body1 with _ | ⟨x, y⟩
      · rw [hbo] at hbody
        have hbe : p.e.bodyOp? = none := by
          cases h : p.e.bodyOp? with
          | none => rfl
          | some q => rw [h] at hbody; exact hbody.elim
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨xi, hxi, hExi⟩ := forall₂_getElem?' hparts hpe
        rw [operand_read view i2 hxi]
        simp only [bind_ok]
        rw [rkB_copy_scope TypesCloneTy_proof w.item.scope]
        simp only [bind_ok]
        have hc := rk_copy_ops (alloc.vec.Vec.deref w.item.ops)
        step with hc as ⟨v5, hv5⟩
        have hv5' : v5 = w.item.ops := alloc.vec.Vec.ext _ _ (by simpa [Lemma.Proofs.deref_val] using hv5)
        subst hv5'
        have hpl2 : p.e.parts.length < nodeLimit := by
          have h3 := rk_length_le_sum p.t.parts (fun u _ => Lemma.Ir.Typing.Ann.size_pos u)
          have h4 := rk_parts_size_le p.t
          omega
        have hcapo : out1.val.length < Usize.max := by
          have := List.Forall₂.length_eq hk
          have h2 : (rkKids P p i2.val).length ≤ i2.val := by
            unfold rkKids
            exact (List.length_filterMap_le _ _).trans (by simp)
          omega
        step as ⟨out2, hout2⟩
        step as ⟨i3, hi3⟩
        have hkid : rkKid P p i2.val = some ⟨p.Γ, p.ops, e', a', p.t.parts.getD i2.val default, p.path ++ [i2.val], p.named⟩ := by
          simp [rkKid, hpe, hpa, hbe]
        have hrep := rr_kid_rep hw hkid S hS hSN xi ann w.item.scope w.item.ops
          path1 w.named hExi hannrep hw.1.2.1 hw.1.2.2.1
          (by rw [hpath1, hpc, List.map_append, Lemma.Proofs.deref_val, hw.2.1]; simp) hw.2.2
        refine ⟨by omega, ?_, by omega⟩
        rw [hi3, rkKids_succ, hkid]
        unfold KidsRep
        rw [hout2]
        exact List.rel_append hk (.cons hrep .nil)
      · rw [hbo] at hbody
        obtain ⟨l, bb, hbe, hxy, hxl, hyb⟩ : ∃ l bb, p.e.bodyOp? = some (l, bb) ∧
            parts.val = [x, y] ∧ ExprRep rp.exprs.nodes.val x.val l ∧
            ExprRep rp.exprs.nodes.val y.val bb := by
          cases h : p.e.bodyOp? with
          | none => rw [h] at hbody; exact hbody.elim
          | some q =>
            obtain ⟨l, bb⟩ := q
            rw [h] at hbody
            exact ⟨l, bb, rfl, hbody⟩
        by_cases hi : i2 = 1#usize
        · subst hi
          simp only [bind_ok, uncurry_apply_pair, eq_self, ↓reduceIte]
          have hel : p.e.parts = [l, bb] := Lemma.Ir.Expr.parts_of_bodyOp hbe
          have hlen0 : (0#usize).val < p.a.parts.length := by simp at hlta ⊢; omega
          obtain ⟨a0, hpa0⟩ : ∃ a0, p.a.parts[0]? = some a0 :=
            ⟨_, List.getElem?_eq_getElem hlen0⟩
          have hpe0 : p.e.parts[0]? = some l := by rw [hel]; rfl
          obtain ⟨al, hal, halrep⟩ := AnnRefRep.part hin.2.2.2.1 hw.1.2.2.2.1 0#usize hlen0
          have hga0 : p.a.parts[(0#usize).val] = a0 := by
            have h0 : (0#usize).val = 0 := rfl
            simp only [h0] at hlen0 ⊢
            have := List.getElem?_eq_getElem hlen0
            rw [hpa0] at this
            exact (Option.some.inj this).symm
          rw [hga0] at halrep
          obtain ⟨t0, hpt0, hft0⟩ := fits_idx hw.fits hpe0
          rw [hal]
          simp only [bind_ok]
          have hfl : ∃ t : Ann, Ann.Fits t l ∧ t.size < nodeLimit :=
            ⟨t0, hft0, by
              have := rk_child_size_le (List.mem_of_getElem? hpt0)
              omega⟩
          have hbl : p.Γ.binders.length < nodeLimit := by
            have := hS.1
            have := Lemma.Ir.Typing.Ann.size_pos p.t
            omega
          obtain ⟨o, ho, hmatch⟩ := hL rp ra P A w.item.scope x p.Γ l hin hw.scopeWF hw.1.2.1 hxl
            hfl hbl
          have ho' : plan.typing.least_type ⟨⟨rp.exprs.nodes, rp.exprs.slots⟩, rp.definitions, rp.measures, rp.root⟩
              w.item.scope x = ok o := ho
          rw [ho']
          simp only [bind_ok]
          have hpe1 : p.e.parts[1]? = some e' := by simpa using hpe
          have hpa1 : p.a.parts[1]? = some a' := by simpa using hpa
          have hu1 : (1#usize).val = 1 := rfl
          have hle := rk_list_element_least hw.scopeWF o hmatch
          step with hle as ⟨o1, ho1⟩
          cases o1 with
          | none =>
            have hke : leastElemOf P p.Γ l = none := leastElemOf_none fun ⟨E, hE⟩ => ho1 E hE
            have hkid : rkKid P p 1 = none := by simp [rkKid, hpe1, hpa1, hbe, hke]
            simp only [bind_ok]
            step as ⟨i3, hi3⟩
            refine ⟨by omega, ?_, by omega⟩
            have : (1 + 1 : Nat) = i3.val := by simp [hi3]
            rw [← this, rkKids_succ, hkid]
            simpa using hk
          | some e1 =>
                obtain ⟨E0, hEe, hLE⟩ := ho1
                have hke : leastElemOf P p.Γ l = some E0 := leastElemOf_some hLE
                have hyid : parts.val[(1#usize).val]? = some y := by rw [hxy]; rfl
                rw [operand_read view 1#usize hyid]
                simp only [bind_ok]
                rw [TypesCloneElem_proof e1]
                simp only [bind_ok]
                have hbl' : w.item.scope.binders.val.length + 1 ≤ Usize.max := by
                  have h1 : w.item.scope.binders.val.length = p.Γ.binders.length :=
                    hw.1.2.1.2.length_eq
                  omega
                obtain ⟨s1, hps1, hs1d, hs1b⟩ := rkB_push_scope TypesCloneTy_proof w.item.scope
                  (ir.syntax.Ty.Elem e1) hbl'
                rw [hps1]
                simp only [bind_ok]
                have hopl : w.item.ops.val.length = p.ops.length := by
                  have := congrArg List.length hw.1.2.2.1
                  simpa using this
                have hcapO : (alloc.vec.Vec.deref w.item.ops).val.length + 1 ≤ Usize.max := by
                  rw [Lemma.Proofs.deref_val, hopl]
                  have := hS.2.1
                  omega
                step with rk_cons_op halrep (alloc.vec.Vec.deref w.item.ops) hcapO as ⟨v, hv⟩
                have hpl2 : p.e.parts.length < nodeLimit := by
                  have h3 := rk_length_le_sum p.t.parts (fun u _ => Lemma.Ir.Typing.Ann.size_pos u)
                  have h4 := rk_parts_size_le p.t
                  omega
                have hcapo : out1.val.length < Usize.max := by
                  have := List.Forall₂.length_eq hk
                  have h2 : (rkKids P p 1).length ≤ 1 := by
                    unfold rkKids
                    exact (List.length_filterMap_le _ _).trans (by simp)
                  simp at this
                  omega
                step as ⟨out2, hout2⟩
                step as ⟨i3, hi3⟩
                have hkid : rkKid P p 1 = some ⟨p.Γ.push (.elem E0), (a0.rank, a0.layer) :: p.ops,
                    e', a', p.t.parts.getD 1 default, p.path ++ [1], p.named⟩ := by
                  simp [rkKid, hpe1, hpa1, hbe, hke, hpa0]
                have hs1 : ScopeRep s1 (p.Γ.push (.elem E0)) :=
                  ⟨by rw [hs1d]; exact hw.1.2.1.1, by rw [hs1b]; exact .cons hEe hw.1.2.1.2⟩
                refine ⟨by omega, ?_, by omega⟩
                have : (1 + 1 : Nat) = i3.val := by simp [hi3]
                rw [← this, rkKids_succ, hkid]
                unfold KidsRep
                rw [hout2]
                refine List.rel_append hk (.cons ?_ .nil)
                exact rr_kid_rep hw hkid S hS hSN y ann s1 v path1 _ (by
                    have h : bb = e' := by
                      have h0 := hpe1
                      rw [hel] at h0
                      simpa using h0
                    rw [← h]; exact hyb)
                  hannrep hs1 (by rw [hv, Lemma.Proofs.deref_val, hw.1.2.2.1])
                  (by simp [hpath1, hpc, hw.2.1]) (by simp [← hw.2.2])
        · simp only [hi, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
          have hi' : i2.val ≠ 1 := fun h => hi (UScalar.eq_of_val_eq (by simpa using h))
          obtain ⟨xi, hxi, hExi⟩ := forall₂_getElem?' hparts hpe
          rw [operand_read view i2 hxi]
          simp only [bind_ok]
          rw [rkB_copy_scope TypesCloneTy_proof w.item.scope]
          simp only [bind_ok]
          have hc := rk_copy_ops (alloc.vec.Vec.deref w.item.ops)
          step with hc as ⟨v5, hv5⟩
          have hv5' : v5 = w.item.ops := alloc.vec.Vec.ext _ _ (by simpa [Lemma.Proofs.deref_val] using hv5)
          subst hv5'
          have hpl2 : p.e.parts.length < nodeLimit := by
            have h3 := rk_length_le_sum p.t.parts (fun u _ => Lemma.Ir.Typing.Ann.size_pos u)
            have h4 := rk_parts_size_le p.t
            omega
          have hcapo : out1.val.length < Usize.max := by
            have := List.Forall₂.length_eq hk
            have h2 : (rkKids P p i2.val).length ≤ i2.val := by
              unfold rkKids
              exact (List.length_filterMap_le _ _).trans (by simp)
            omega
          step as ⟨out2, hout2⟩
          step as ⟨i3, hi3⟩
          have hkid : rkKid P p i2.val = some ⟨p.Γ, p.ops, e', a', p.t.parts.getD i2.val default, p.path ++ [i2.val], p.named⟩ := by
            simp [rkKid, hpe, hpa, hbe, hi']
          have hrep := rr_kid_rep hw hkid S hS hSN xi ann w.item.scope w.item.ops
            path1 w.named hExi hannrep hw.1.2.1 hw.1.2.2.1
            (by rw [hpath1, hpc, List.map_append, Lemma.Proofs.deref_val, hw.2.1]; simp) hw.2.2
          refine ⟨by omega, ?_, by omega⟩
          rw [hi3, rkKids_succ, hkid]
          unfold KidsRep
          rw [hout2]
          exact List.rel_append hk (.cons hrep .nil)
    · by_cases hlt : i2.val < p.e.parts.length
      · have hlt1 : i2 < alloc.vec.Vec.len parts := (vec_len_lt parts i2).mpr (by omega)
        have hlt2 : ¬ i2 < count := by
          intro h
          have := (show i2.val < count.val from h)
          omega
        simp only [hlt1, hlt2, ↓reduceIte, spec_ok]
        have hnone : ∀ j, i2.val ≤ j → rkKid P p j = none := by
          intro j hj
          unfold rkKid
          have : p.a.parts[j]? = none := List.getElem?_eq_none (by omega)
          rw [this]
          cases p.e.parts[j]? <;> rfl
        rw [rkKids_stop hnone hlt.le]
        exact hk
      · have hlt1 : ¬ i2 < alloc.vec.Vec.len parts := fun h => hlt (by have := (vec_len_lt parts i2).mp h; omega)
        simp only [hlt1, ↓reduceIte, spec_ok]
        have : i2.val = p.e.parts.length := by omega
        rw [this] at hk
        exact hk
  · exact ⟨rfl, hi1, hout⟩


/-- `children` gives the nodes of the children of the position. -/
theorem rr_children (hL : Decide.leastType) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) {w : plan.ranking_reasons.Walked} {p : RPos}
    (hw : WRep P rp ra w p) (S : Nat) (hS : p.Within S) (hSN : S < nodeLimit) :
    plan.ranking_reasons.children rp ra w ⦃ kids =>
      KidsRep P rp ra kids (rkKids P p p.e.parts.length) ⦄ := by
  have hbig := nodeLimit_room.1
  unfold plan.ranking_reasons.children
  obtain ⟨node, hn⟩ := Lemma.Link.ExprRep.node hw.1.1
  rw [alloc.vec.Vec.index_slice_index, vec_idx w.item.expr hn]
  simp only [bind_ok]
  have hPR := ExprRep.parts_rep hw.1.1 hn
  have hpl : (nodeParts node).length < nodeLimit := by
    rw [hPR.length_eq]
    have h3 := rk_length_le_sum p.t.parts (fun u _ => Lemma.Ir.Typing.Ann.size_pos u)
    have h4 := rk_parts_size_le p.t
    have h5 := (Lemma.Ir.fits_parts hw.fits).1
    have h6 := hS.1
    show p.e.parts.length < nodeLimit
    omega
  obtain ⟨v, hv, hids⟩ := operand_view node (by omega)
  rw [hv]
  simp only [bind_ok]
  obtain ⟨cnt, hcnt, hcntv⟩ := hw.1.2.2.2.1.parts_len
  rw [hcnt]
  simp only [bind_ok]
  obtain ⟨o, ho, hm⟩ := ExprRep.body_op_rep hw.1.1 hn
  rw [ho]
  simp only [bind_ok]
  have hparts : List.Forall₂ (fun (u : Usize) (e : Expr) => ExprRep rp.exprs.nodes.val u.val e)
      v.val p.e.parts := by
    have hPR' := hPR
    rw [← hids] at hPR'
    simpa [ids, List.forall₂_map_left_iff] using hPR'
  refine rr_children_loop hL hin hw S hS hSN node v hids cnt o hparts hcntv ?_ (alloc.vec.Vec.new _) 0#usize
    (by simp) (by simp [KidsRep, rkKids, alloc.vec.Vec.new])
  cases o with
  | none =>
    cases h : p.e.bodyOp? with
    | none => trivial
    | some q => rw [h] at hm; exact hm.elim
  | some q =>
    obtain ⟨a, b⟩ := q
    cases h : p.e.bodyOp? with
    | none => rw [h] at hm; exact hm.elim
    | some q' =>
      obtain ⟨x, y⟩ := q'
      rw [h] at hm
      obtain ⟨h1, h2, h3⟩ := hm
      have h4 : v.val = [a, b] := by
        apply rr_ids_inj
        rw [show v.val.map (·.val) = nodeParts node from hids, h1]
        rfl
      exact ⟨h4, h2, h3⟩

end Lemma.Link
