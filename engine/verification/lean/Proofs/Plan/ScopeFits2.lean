module
public import Proofs.Plan.ScopeFits

/-! `fits` of `engine/src/core/plan/scope.rs`: the queue of expressions and evidence. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

theorem scopeA_len_le_sum {es : List Expr} {ns : List Nat}
    (h : List.Forall₂ scopeA_Cnt es ns) : ns.length ≤ ns.sum := by
  induction h with
  | nil => simp
  | cons hc _ ih => have := hc.pos; simp; omega

theorem scopeA_items_len {nodes : List ir.program.Node} {ra : ir.annotations.Annotations}
    {l : List (Usize × plan.AnnRef)} {L : List (Expr × Ann × Nat)}
    (h : List.Forall₂ (scopeA_ItemRep nodes ra) l L) : L.length ≤ (L.map (·.2.2)).sum := by
  induction h with
  | nil => simp
  | cons hc _ ih => have := hc.2.2.pos; simp; omega

/-- The weight of the items of the queue that are left. -/
def scopeA_msr (st : List (Usize × plan.AnnRef)) (next : Nat) : Nat :=
  ((st.drop next).map (fun r => wt r.1.val)).sum

theorem scopeA_fits_loop {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hin : PlanInputs rp ra P A) (x : Ann) (e : Expr) (N : Nat)
    (hN : N < Usize.max) (stack0 : alloc.vec.Vec (Usize × plan.AnnRef)) (next0 : Usize)
    (L0 : List (Expr × Ann × Nat)) (hnext0 : next0.val ≤ stack0.val.length)
    (hL0 : List.Forall₂ (scopeA_ItemRep rp.exprs.nodes.val ra) (stack0.val.drop next0.val) L0)
    (hfit0 : Ann.Fits x e ↔ ∀ p ∈ L0, Ann.Fits p.2.1 p.1)
    (hcnt0 : next0.val + (L0.map (·.2.2)).sum ≤ N) :
    plan.scope.fits_loop0 rp ra stack0 next0 ⦃ r => r = true ↔ Ann.Fits x e ⦄ := by
  have hwf := hin.2.1.1
  have hwa := hin.2.2.2.1
  unfold plan.scope.fits_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × plan.AnnRef) × Usize) =>
      scopeA_msr q.1.val q.2.val)
    (inv := fun q => ∃ L : List (Expr × Ann × Nat), q.2.val ≤ q.1.val.length ∧
      List.Forall₂ (scopeA_ItemRep rp.exprs.nodes.val ra) (q.1.val.drop q.2.val) L ∧
      (Ann.Fits x e ↔ ∀ p ∈ L, Ann.Fits p.2.1 p.1) ∧
      q.2.val + (L.map (·.2.2)).sum ≤ N)
  · rintro ⟨stack, next⟩ ⟨L, hnext, hL, hfit, hcnt⟩
    simp only at hnext hL hfit hcnt ⊢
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
        obtain ⟨E, X, c⟩ := p
        obtain ⟨hE, hX, hC⟩ := hhead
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
        have hC' : scopeA_Cnt E c := hC
        obtain ⟨ns, hcns, hns⟩ := hC'.inv
        have hlenE : E.parts.length = ns.length := hns.length_eq
        have hsum := scopeA_len_le_sum hns
        have hnp : (nodeParts n).length = E.parts.length := hPR.length_eq
        have hbig : E.parts.length < Usize.max := by
          simp only [List.map_cons, List.sum_cons] at hcnt
          omega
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
          have hcap : stack.val.length + v.val.length ≤ Usize.max := by
            simp only [List.map_cons, List.sum_cons] at hcnt
            have h2 := scopeA_items_len htail
            simp only [List.length_cons, List.length_drop] at hLlen
            omega
          have hpush := scopeA_fits_push hwa hit X hX' v (by omega) stack 0#usize (by simp) hcap
          step with hpush as ⟨stack1, ps, hps, hs1⟩
          have hpl : ps.length = X.parts.length := hps.length_eq
          have hxl : X.parts.length = E.parts.length := hne.symm
          have hnsl : ns.length = E.parts.length := hlenE.symm
          have hnew := scopeA_items v.val ps E.parts X.parts ns hrel hps hns
          have hzl : (List.zip v.val ps).length = E.parts.length := by simp; omega
          have hit1' : (stack.val[next.val]).1 = it := by rw [hit1]; rfl
          refine ⟨⟨L' ++ List.zip E.parts (List.zip X.parts ns), ?_, ?_, ?_, ?_⟩, ?_⟩
          · rw [hs1]; simp only [List.length_append]; omega
          · rw [hs1, hnext1, List.drop_append_of_le_length (by omega)]
            exact List.rel_append htail hnew
          · have hz := scopeA_zip_map (es := E.parts) (xs := X.parts) (ns := ns) hxl hnsl
            have hf : Ann.Fits X E ↔ ∀ p ∈ List.zip E.parts (List.zip X.parts ns),
                Ann.Fits p.2.1 p.1 := by
              rw [scopeA_fits_iff, hz, List.forall_mem_map]
              simp [hne]
            rw [hfit, List.forall_mem_cons, List.forall_mem_append]
            simp only []
            rw [hf]
            tauto
          · rw [hnext1]
            simp only [List.map_cons, List.sum_cons] at hcnt
            simp only [List.map_append, List.sum_append]
            rw [scopeA_zip_sum hxl hnsl]
            omega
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
          have := (hfit.mp hfx) (E, X, c) (by simp)
          exact hne ((scopeA_fits_iff.mp this).1.symm)
    · have hlt' : ¬ next < alloc.vec.Vec.len stack := by simpa [UScalar.lt_equiv] using hlt
      simp only [hlt', ite_false, spec_ok]
      have hd : stack.val.drop next.val = [] := List.drop_of_length_le (by omega)
      rw [hd] at hL
      cases hL
      simpa using hfit.symm
  · exact ⟨L0, hnext0, hL0, hfit0, hcnt0⟩

/-- `fits` is `Ann.Fits`, for an expression whose tree has fewer nodes than a `Vec` of the Rust
holds. -/
theorem scopeA_fits {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hin : PlanInputs rp ra P A) (expr : Usize)
    (a : plan.AnnRef) (e : Expr) (x : Ann) (N : Nat) (hE : ExprRep rp.exprs.nodes.val expr.val e)
    (hX : AnnRefRep ra a x) (hC : scopeA_Cnt e N) (hN : N < Usize.max) :
    Decides (plan.scope.fits rp ra expr a) (Ann.Fits x e) := by
  have h : plan.scope.fits rp ra expr a ⦃ r => r = true ↔ Ann.Fits x e ⦄ := by
    unfold plan.scope.fits
    have hcap : (alloc.vec.Vec.new (Usize × plan.AnnRef)).val.length < Usize.max := by
      simp; scalar_tac
    step as ⟨stack, hs⟩
    refine scopeA_fits_loop hin x e N hN stack 0#usize [(e, x, N)] (by simp [hs]) ?_ ?_ ?_
    · have e1 : stack.val.drop (0#usize).val = [(expr, a)] := by simp [hs]
      rw [e1]
      exact List.Forall₂.cons ⟨hE, hX, hC⟩ List.Forall₂.nil
    · simp
    · simp
  obtain ⟨b, hb, hiff⟩ := scopeA_spec_ex h
  exact ⟨b, hb, hiff⟩

end Lemma.Link
