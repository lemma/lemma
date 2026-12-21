module
public import Proofs.Plan.WalkRead
public import Proofs.Plan.ScopeSlices

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

theorem occurrences_fit_spec {rp ra P A} {e : Expr} {x : Ann} (hin : PlanInputs rp ra P A)
    (has : P.HasExpr e) (occs : Slice plan.occurrences.Occurrence)
    (rep : List.Forall₂ (OccurrenceRep rp ra) occs.val (Expr.occ x e)) :
    Decides (plan.scope.occurrences_fit rp ra occs) (Ann.Fits x e) := by
  let os := Expr.occ x e
  have length : occs.val.length = os.length := rep.length_eq
  rw [fits_occurrences (SizeOf.sizeOf e + 1) e false x (by omega)]
  apply spec_imp_exists
  unfold plan.scope.occurrences_fit plan.scope.occurrences_fit_loop
  apply loop.spec_decr_nat
    (measure := fun i : Usize => occs.val.length - i.val)
    (inv := fun i => i.val ≤ occs.val.length ∧
      ∀ o ∈ os.take i.val, o.2.2.parts.length = o.1.parts.length)
  · intro i prior
    obtain ⟨le,fit⟩ := prior
    unfold plan.scope.occurrences_fit_loop.body
    by_cases h : i < Slice.len occs
    · have lt : i.val < occs.val.length := by scalar_tac
      have inside : i.val < os.length := by omega
      simp only [h,↓reduceIte]
      step as ⟨o,ho⟩
      have row : OccurrenceRep rp ra o os[i.val] := by
        rw [ho]; exact forall₂_getElem rep lt inside
      obtain ⟨node,get⟩ := Lemma.Link.ExprRep.node row.1
      have parts := (ExprRep.parts_rep row.1 get).length_eq
      have mem : os[i.val] ∈ os := List.getElem_mem inside
      have size := hasExpr_parts_le hin.2.2.2.2.1 (hasExpr_of_sub has (occ_sub x e _ mem))
      obtain ⟨v,count,view⟩ := operand_view node (by omega)
      have nv : v.len.val = os[i.val].1.parts.length := by
        rw [← parts,← view,ids,List.length_map,alloc.vec.Vec.len_val]
      obtain ⟨n,ann,na⟩ := AnnRefRep.parts_len row.2.2
      have indexed : rp.exprs.nodes[o.expr.val]? = some node := get
      simp only [alloc.vec.Vec.index_usize,indexed,bind_ok,count,ann]
      by_cases eq : v.len = n
      · have room := occs.property
        simp only [eq,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
        step as ⟨j,hj⟩
        refine ⟨by omega,?_,by omega⟩
        rw [hj,List.take_add_one,List.getElem?_eq_getElem inside]
        simp only [Option.toList_some,List.forall_mem_append,List.forall_mem_singleton]
        exact ⟨fit,na.symm.trans ((congrArg UScalar.val eq.symm).trans nv)⟩
      · have bad : ¬ ∀ o ∈ os, o.2.2.parts.length = o.1.parts.length := by
          intro all
          exact eq (UScalar.eq_of_val_eq (nv.trans ((all _ mem).symm.trans na.symm)))
        change ¬ ∀ o ∈ occB false x e, o.2.2.parts.length = o.1.parts.length at bad
        have diff : (v.len != n) = true := by simp; exact fun h => eq (UScalar.eq_of_val_eq h)
        simp only [diff,↓reduceIte,spec_ok,Bool.false_eq_true,false_iff]; exact bad
    · have done : i.val = os.length := by scalar_tac
      rw [done,List.take_length] at fit
      simp only [h,↓reduceIte,spec_ok,true_iff]
      exact fit
  · simp

theorem member_fits_spec {rp ra P A sh} {d mi : Usize} {dl : Nat} {D : Definition}
    {m : MemberDecl} (hin : PlanInputs rp ra P A) (indexes : ReportIndexes rp ra P A sh)
    (hd : NatRep d dl) (hD : P.definitions[dl]? = some D) (hm : D.members[mi.val]? = some m) :
    Decides (plan.scope.member_fits rp ra sh d mi) (Ann.Fits (A.member dl m.label) m.expr) := by
  have has : P.HasExpr m.expr :=
    ⟨D,List.mem_of_getElem? hD,.inl ⟨m,List.mem_of_getElem? hm,Relation.ReflTransGen.refl⟩⟩
  obtain ⟨walk,get,rep⟩ := definitionWalk_at indexes.walks hd hD
  obtain ⟨occs,read,rows⟩ := rep.member mi hm
  simp only [plan.scope.member_fits,HeapSpec.vec_index_ok get,bind_ok,read]
  exact occurrences_fit_spec hin has occs rows

end Lemma.Link
