module
public import Proofs.Plan.ScopeFits2
public import Proofs.Plan.OccWalk

/-! `fits` of `engine/src/core/plan/scope.rs` is `Ann.Fits`, for an expression of the program. The queue
holds a pair for every node of the evidence that was reached, and the evidence has fewer than `2^32`
nodes (`WfAnnotations`), whatever the tree of the expression is. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

/-- The item of the queue stands for an expression and its evidence. -/
def scopeA_ItemB (nodes : List ir.program.Node) (ra : ir.annotations.Annotations)
    (r : Usize × plan.AnnRef) (p : Expr × Ann) : Prop :=
  ExprRep nodes r.1.val p.1 ∧ AnnRefRep ra r.2 p.2

theorem scopeA_itemsB {nodes : List ir.program.Node} {ra : ir.annotations.Annotations} :
    ∀ (vs : List Usize) (ps : List plan.AnnRef) (es : List Expr) (xs : List Ann),
      List.Forall₂ (fun (v : Usize) (e : Expr) => ExprRep nodes v.val e) vs es →
      List.Forall₂ (AnnRefRep ra) ps xs →
      List.Forall₂ (scopeA_ItemB nodes ra) (List.zip vs ps) (List.zip es xs)
  | _, _, _, _, .nil, _ => by simp
  | _, _, _, _, .cons hv hvs, hp => by
    cases hp with
    | nil => simp
    | cons hp hps => exact .cons ⟨hv, hp⟩ (scopeA_itemsB _ _ _ _ hvs hps)

theorem Ann.size_pos (X : Ann) : 1 ≤ X.size := by
  obtain ⟨r, l, len, t, ps⟩ := X
  rw [Ann.size_node]; omega

theorem Ann.size_eq (X : Ann) : X.size = 1 + (X.parts.map Ann.size).sum := by
  obtain ⟨r, l, len, t, ps⟩ := X
  exact Ann.size_node r l len t ps

theorem length_le_sizeSum (l : List Ann) : l.length ≤ (l.map Ann.size).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => have := Ann.size_pos a; simp; omega

theorem scopeA_itemsB_len {nodes : List ir.program.Node} {ra : ir.annotations.Annotations}
    {l : List (Usize × plan.AnnRef)} {L : List (Expr × Ann)}
    (h : List.Forall₂ (scopeA_ItemB nodes ra) l L) : L.length ≤ (L.map (·.2.size)).sum := by
  induction h with
  | nil => simp
  | @cons _ b _ _ _ _ ih => have := Ann.size_pos b.2; simp; omega

theorem zip_snd_sizeSum : ∀ {es : List Expr} {xs : List Ann}, es.length = xs.length →
    ((es.zip xs).map (·.2.size)).sum = (xs.map Ann.size).sum
  | [], [], _ => by simp
  | e :: es, x :: xs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [zip_snd_sizeSum h]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem scopeA_fitsB_loop {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hin : PlanInputs rp ra P A) (x : Ann) (e : Expr) (N : Nat)
    (hN : N < Usize.max) (stack0 : alloc.vec.Vec (Usize × plan.AnnRef)) (next0 : Usize)
    (L0 : List (Expr × Ann)) (hnext0 : next0.val ≤ stack0.val.length)
    (hL0 : List.Forall₂ (scopeA_ItemB rp.exprs.nodes.val ra) (stack0.val.drop next0.val) L0)
    (hfit0 : Ann.Fits x e ↔ ∀ p ∈ L0, Ann.Fits p.2 p.1)
    (hcnt0 : next0.val + (L0.map (·.2.size)).sum ≤ N)
    (hH0 : ∀ p ∈ L0, P.HasExpr p.1) :
    plan.scope.fits_loop0 rp ra stack0 next0 ⦃ r => r = true ↔ Ann.Fits x e ⦄ := by
  have hwf := hin.2.1.1
  have hwa := hin.2.2.2.1
  have hrep := hin.2.2.2.2.1
  unfold plan.scope.fits_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × plan.AnnRef) × Usize) =>
      scopeA_msr q.1.val q.2.val)
    (inv := fun q => ∃ L : List (Expr × Ann), q.2.val ≤ q.1.val.length ∧
      List.Forall₂ (scopeA_ItemB rp.exprs.nodes.val ra) (q.1.val.drop q.2.val) L ∧
      (Ann.Fits x e ↔ ∀ p ∈ L, Ann.Fits p.2 p.1) ∧
      q.2.val + (L.map (·.2.size)).sum ≤ N ∧ ∀ p ∈ L, P.HasExpr p.1)
  · rintro ⟨stack, next⟩ ⟨L, hnext, hL, hfit, hcnt, hH⟩
    simp only at hnext hL hfit hcnt hH ⊢
    unfold plan.scope.fits_loop0.body
    simp only []
    by_cases hlt : next.val < stack.val.length
    · have hlt' : next < alloc.vec.Vec.len stack := by simpa [UScalar.lt_equiv] using hlt
      simp only [hlt', ite_true]
      rw [List.drop_eq_getElem_cons hlt] at hL
      have hLlen := hL.length_eq
      cases hL with
      | cons hhead htail =>
        rename_i p L'
        obtain ⟨E, X⟩ := p
        obtain ⟨hE, hX⟩ := hhead
        have hHE : P.HasExpr E := hH (E, X) (by simp)
        have hpl := hasExpr_parts_le hrep hHE
        have hnx : next.val + 1 ≤ Usize.max := by have := stack.property; omega
        step as ⟨it, hit, hit_eq⟩
        obtain ⟨hit1, hit2⟩ := Prod.mk.inj hit_eq
        have hE' : ExprRep rp.exprs.nodes.val it.val E := by rw [hit1]; exact hE
        have hX' : AnnRefRep ra hit X := by rw [hit2]; exact hX
        obtain ⟨n0, hn0⟩ := scopeA_exprrep_node hE'
        have hlt0 : it.val < rp.exprs.nodes.val.length := (List.getElem?_eq_some_iff.mp hn0).1
        step as ⟨next1, hnext1⟩
        step as ⟨n, hn⟩
        have hn' : rp.exprs.nodes.val[it.val]? = some n := by
          rw [hn]; exact List.getElem?_eq_getElem hlt0
        have hPR := ExprRep.parts_rep hE' hn'
        have hnp : (nodeParts n).length = E.parts.length := hPR.length_eq
        have hsX := Ann.size_eq X
        have hLl : L'.length ≤ (L'.map (·.2.size)).sum := scopeA_itemsB_len htail
        simp only [List.length_cons, List.length_drop] at hLlen
        simp only [List.map_cons, List.sum_cons] at hcnt
        obtain ⟨v, hv, hids⟩ := node_parts_ids n (by omega)
        rw [hv]
        simp only [bind_ok]
        obtain ⟨r, hr, hrv⟩ := AnnRefRep.parts_len hX'
        rw [hr]
        simp only [bind_ok]
        have hvl : v.val.length = E.parts.length := by
          have := congrArg List.length hids
          simp [ids] at this; omega
        have hrel : List.Forall₂ (fun (w : Usize) (e' : Expr) => ExprRep rp.exprs.nodes.val w.val e')
            v.val E.parts := by
          rw [← hids] at hPR
          simpa [ids, List.forall₂_map_left_iff] using hPR
        by_cases hne : E.parts.length = X.parts.length
        · have hvlen : v.len.val = v.val.length := alloc.vec.Vec.len_val v
          have hbne : (v.len != r) = false := by
            have h1 : v.len.val = r.val := by omega
            have : v.len = r := UScalar.eq_of_val_eq h1
            simp [this]
          simp only [hbne, Bool.false_eq_true, ite_false]
          have hXl := length_le_sizeSum X.parts
          have hcap : stack.val.length + v.val.length ≤ Usize.max := by omega
          have hpush := scopeA_fits_push hwa hit X hX' v (by omega) stack 0#usize (by simp) hcap
          step with hpush as ⟨stack1, ps, hps, hs1⟩
          have hpl' : ps.length = X.parts.length := hps.length_eq
          have hnew := scopeA_itemsB v.val ps E.parts X.parts hrel hps
          have hzl : (List.zip v.val ps).length = E.parts.length := by simp; omega
          have hit1' : (stack.val[next.val]).1 = it := by rw [hit1]; rfl
          have hsz := zip_snd_sizeSum hne
          refine ⟨⟨L' ++ List.zip E.parts X.parts, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
          · rw [hs1]; simp only [List.length_append]; omega
          · rw [hs1, hnext1, List.drop_append_of_le_length (by omega)]
            exact List.rel_append htail hnew
          · have hf : Ann.Fits X E ↔ ∀ p ∈ List.zip E.parts X.parts, Ann.Fits p.2 p.1 := by
              rw [scopeA_fits_iff]
              have hsw : X.parts.zip E.parts = (E.parts.zip X.parts).map Prod.swap :=
                (List.zip_swap _ _).symm
              rw [hsw, List.forall_mem_map]
              simp [hne]
            rw [hfit, List.forall_mem_cons, List.forall_mem_append]
            simp only []
            rw [hf]
            tauto
          · rw [hnext1]
            simp only [List.map_append, List.sum_append]
            omega
          · intro q hq
            rcases List.mem_append.mp hq with hq | hq
            · exact hH q (List.mem_cons_of_mem _ hq)
            · exact hasExpr_of_sub hHE
                (Relation.ReflTransGen.single (List.of_mem_zip hq).1)
          · unfold scopeA_msr
            rw [hs1, hnext1, List.drop_append_of_le_length (by omega),
              List.drop_eq_getElem_cons hlt]
            simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
            have hmap : (List.zip v.val ps).map (fun r => wt r.1.val) =
                v.val.map (fun w => wt w.val) := by
              have h1 : (List.zip v.val ps).map Prod.fst = v.val :=
                List.map_fst_zip (by omega)
              calc (List.zip v.val ps).map (fun r => wt r.1.val)
                  = ((List.zip v.val ps).map Prod.fst).map (fun w => wt w.val) := by
                    simp [List.map_map, Function.comp_def]
                _ = _ := by rw [h1]
            have hlt2 := wt_sum_lt it.val (ids v) (fun k hk => by
              rw [hids] at hk
              exact hwf.1 it.val n hn' k hk) (by rw [hids]; omega)
            have hlt3 : (v.val.map (fun w => wt w.val)).sum < wt it.val := by
              simpa [ids, List.map_map, Function.comp_def] using hlt2
            have e : wt (stack.val[next.val]'hlt).1.val = wt it.val := by
              have := congrArg (fun p : Usize × plan.AnnRef => wt p.1.val) hit_eq.symm
              simpa using this
            rw [hmap]
            omega
        · have hvlen : v.len.val = v.val.length := alloc.vec.Vec.len_val v
          have hbne : (v.len != r) = true := by
            have h1 : v.len.val ≠ r.val := by
              omega
            have : v.len ≠ r := fun h => h1 (by rw [h])
            simp [bne, this]
          simp only [hbne, ite_true, spec_ok]
          rw [Bool.false_eq_true, false_iff]
          intro hfx
          have := (hfit.mp hfx) (E, X) (by simp)
          exact hne ((scopeA_fits_iff.mp this).1.symm)
    · have hlt' : ¬ next < alloc.vec.Vec.len stack := by simpa [UScalar.lt_equiv] using hlt
      simp only [hlt', ite_false, spec_ok]
      have hd : stack.val.drop next.val = [] := List.drop_of_length_le (by omega)
      rw [hd] at hL
      cases hL
      simpa using hfit.symm
  · exact ⟨L0, hnext0, hL0, hfit0, hcnt0, hH0⟩

/-- `Decide.fits`, as it is stated. -/
theorem Decide.fits_proof : Decide.fits := by
  intro rp ra P A expr a e x hin hHE hE hX
  have hwa := hin.2.2.2.1
  have hmax := pl2_usize_max_64 hin.2.2.2.2.1.1
  have hsz := AnnRefRep.size_lt hwa hX
  have h : plan.scope.fits rp ra expr a ⦃ r => r = true ↔ Ann.Fits x e ⦄ := by
    unfold plan.scope.fits
    have hcap : (alloc.vec.Vec.new (Usize × plan.AnnRef)).val.length < Usize.max := by
      simp; scalar_tac
    step as ⟨stack, hs⟩
    refine scopeA_fitsB_loop hin x e x.size (by omega) stack 0#usize [(e, x)] (by simp [hs]) ?_
      ?_ ?_ ?_
    · have e1 : stack.val.drop (0#usize).val = [(expr, a)] := by simp [hs]
      rw [e1]
      exact List.Forall₂.cons ⟨hE, hX⟩ List.Forall₂.nil
    · simp
    · simp
    · simpa using hHE
  obtain ⟨b, hb, hiff⟩ := scopeA_spec_ex h
  exact ⟨b, hb, hiff⟩

end Lemma.Link
