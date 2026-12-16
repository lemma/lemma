module
public import Proofs.Plan.OccDef

/-! `applications` of `engine/src/core/plan/occurrences.rs` is `Program.applications`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

/-- The applications among some occurrences of the definition `dl`. -/
def appsOf (dl : Nat) (os : List (Expr × Nat × Bool × Ann)) :
    List (Nat × Nat × List (Nat × Expr) × Bool × Ann) :=
  os.filterMap fun o =>
    match o.1 with
    | .apply f _ args => some (dl, f, args, o.2.2.1, o.2.2.2)
    | _ => none

theorem applications_eq (P : Program) (A : Annotations) :
    P.applications A = P.definitions.zipIdx.flatMap fun p => appsOf p.2 (p.1.occs A p.2 0) := rfl

/-- The definition that an expression applies is given by its node. -/
theorem applied_definition_spec (rp : ir.program.Program) (u : Usize) {e : Expr}
    (h : ExprRep rp.exprs.nodes.val u.val e) :
    ∃ r, plan.occurrences.applied_definition rp u = ok r ∧
      match e with
      | .apply f _ _ => ∃ w, r = some w ∧ NatRep w f
      | _ => r = none := by
  cases h with
  | apply h' hd hn' ha =>
    exact ⟨some _, by simp [plan.occurrences.applied_definition, alloc.vec.Vec.index_slice_index,
      alloc.vec.Vec.index_usize, h'], _, rfl, hd⟩
  | _ =>
    refine ⟨none, ?_, ?_⟩ <;>
    simp [plan.occurrences.applied_definition, alloc.vec.Vec.index_slice_index,
      alloc.vec.Vec.index_usize, *]


/-- The loop over the occurrences of one definition. -/
theorem apps_inner_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hin : BudgetInputs rp ra P A) (d : Usize) (dl : Nat) (hd : NatRep d dl)
    (occ : alloc.vec.Vec plan.occurrences.Occurrence) (O : List (Expr × Nat × Bool × Ann))
    (hO : List.Forall₂ (OccurrenceRep rp ra) occ.val O) (hH : ∀ o ∈ O, P.HasExpr o.1)
    (pre : List (Nat × Nat × List (Nat × Expr) × Bool × Ann))
    (hB : (pre ++ appsOf dl O).length ≤ Usize.max)
    (out : alloc.vec.Vec plan.occurrences.Application) (i : Usize)
    (hi : i.val ≤ occ.val.length)
    (hout : List.Forall₂ (ApplicationRep rp ra) out.val (pre ++ appsOf dl (O.take i.val))) :
    plan.occurrences.applications_loop0_loop0 rp.exprs rp.definitions rp.measures rp.root out d
        occ i ⦃ r => List.Forall₂ (ApplicationRep rp ra) r.val (pre ++ appsOf dl O) ⦄ := by
  have hOl : occ.val.length = O.length := hO.length_eq
  obtain ⟨-, -, -, -, hrep, -⟩ := hin
  unfold plan.occurrences.applications_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.occurrences.Application × Usize) =>
      occ.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ occ.val.length ∧
      List.Forall₂ (ApplicationRep rp ra) q.1.val (pre ++ appsOf dl (O.take q.2.val)))
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    simp only at hj ho ⊢
    unfold plan.occurrences.applications_loop0_loop0.body
    simp only []
    split
    · rename_i hc
      have hj' : j.val < occ.val.length := by simpa [alloc.vec.Vec.len] using hc
      have hjO : j.val < O.length := by omega
      have hg : occ[j.val]? = some occ.val[j.val] := List.getElem?_eq_getElem hj'
      simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hg, bind_ok]
      have hrel := forall₂_getElem hO hj' hjO
      have hHx : P.HasExpr O[j.val].1 := hH _ (List.getElem_mem hjO)
      have hxtake : O.take (j.val + 1) = O.take j.val ++ [O[j.val]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hjO]; simp
      have hmono : (appsOf dl (O.take (j.val + 1))).length ≤ (appsOf dl O).length := by
        have h2 := congrArg (fun l => (appsOf dl l).length) (List.take_append_drop (j.val + 1) O)
        simp only [appsOf, List.filterMap_append, List.length_append] at h2 ⊢
        omega
      obtain ⟨⟨e', F', b', a'⟩, hxe⟩ : ∃ x, O[j.val] = x := ⟨_, rfl⟩
      rw [hxe] at hrel hHx hxtake
      obtain ⟨r, hr, hrm⟩ := applied_definition_spec
        ({ exprs := rp.exprs, definitions := rp.definitions, measures := rp.measures,
           root := rp.root } : ir.program.Program) occ.val[j.val].expr hrel.1
      rw [hr]
      simp only [bind_ok]
      obtain ⟨hE, hF, hb, hX⟩ := hrel
      have hol := ho.length_eq
      cases e' with
      | apply f n args =>
        obtain ⟨w, hrw, hwf⟩ := hrm
        subst hrw
        have happ : appsOf dl (O.take (j.val + 1)) =
            appsOf dl (O.take j.val) ++ [(dl, f, args, b', a')] := by
          rw [hxtake]; simp [appsOf, List.filterMap_append]
        have hlen := congrArg List.length happ
        simp only [List.length_append, List.length_singleton] at hlen hB hol hmono
        have hol' : o.val.length < Usize.max := by omega
        step as ⟨out1, hout1⟩
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hj1, happ, hout1, ← List.append_assoc]
        refine List.rel_append ho (List.Forall₂.cons ?_ List.Forall₂.nil)
        have hNamed := (hrep.2.1).2.2.2 _ hHx
        simp only [Expr.Named] at hNamed
        exact ⟨hd, ⟨hwf.1, hNamed.1⟩, ⟨n, hE⟩, hb, hX⟩
      | _ =>
        rw [hrm]
        simp only [bind_ok]
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hj1]
        have happ : appsOf dl (O.take (j.val + 1)) = appsOf dl (O.take j.val) := by
          rw [hxtake]; simp [appsOf, List.filterMap_append]
        rw [happ]
        exact ho
    · rename_i hc
      have h1 : occ.val.length ≤ j.val := by simpa [alloc.vec.Vec.len] using hc
      have hjn : j.val = O.length := by omega
      simp only [spec_ok]
      rw [hjn, List.take_length] at ho
      exact ho
  · exact ⟨hi, hout⟩


/-- The applications of the occurrences of a definition are no more than its occurrences. -/
theorem appsOf_length_le (dl : Nat) (O : List (Expr × Nat × Bool × Ann)) :
    (appsOf dl O).length ≤ O.length := by
  unfold appsOf
  exact List.length_filterMap_le _ _

theorem defOccs_length_le (A : Annotations) (dl : Nat) (D : Definition) (F : Nat) :
    (D.occs A dl F).length ≤ ((D.rootsOf A dl).map fun x => x.2.2.size).sum := by
  unfold Definition.occs Definition.roots
  rw [List.flatMap_map]
  exact rootsOcc_length_le _ F

theorem apps_total_le (P : Program) (A : Annotations) :
    (P.applications A).length ≤ Annotations.spotNodes P A := by
  rw [applications_eq, List.length_flatMap]
  unfold Annotations.spotNodes
  apply List.sum_le_sum
  rintro ⟨D, dl⟩ hmem
  have hD : P.definitions[dl]? = some D := List.mem_zipIdx_iff_getElem?.mp hmem
  refine le_trans (appsOf_length_le _ _) (le_trans (defOccs_length_le A dl D 0) ?_)
  refine le_trans (le_of_eq ?_) (le_refl _)
  simp only [Definition.rootsOf, List.map_append, List.sum_append, List.map_map]
  rw [sum_flatMap_nat]
  simp [List.map_map, Function.comp_def]


/-- The loop over the definitions of a program. -/
theorem apps_outer_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hin : BudgetInputs rp ra P A) (hfit : Annotations.spotNodes P A < nameLimit)
    (out : alloc.vec.Vec plan.occurrences.Application) (d : Usize)
    (hd : d.val ≤ P.definitions.length)
    (hout : List.Forall₂ (ApplicationRep rp ra) out.val
      ((P.definitions.zipIdx.take d.val).flatMap fun p => appsOf p.2 (p.1.occs A p.2 0))) :
    plan.occurrences.applications_loop0 rp ra out d ⦃ r =>
      List.Forall₂ (ApplicationRep rp ra) r.val (P.applications A) ⦄ := by
  have hin' := hin
  obtain ⟨hprog, -, -, -, hrep, -⟩ := hin
  have hlenD : rp.definitions.val.length = P.definitions.length := hprog.1.length_eq
  have hmax : 4294967295 ≤ Usize.max := by scalar_tac
  have hzl : P.definitions.zipIdx.length = P.definitions.length := by simp
  unfold plan.occurrences.applications_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.occurrences.Application × Usize) =>
      P.definitions.length - q.2.val)
    (inv := fun q => q.2.val ≤ P.definitions.length ∧
      List.Forall₂ (ApplicationRep rp ra) q.1.val
        ((P.definitions.zipIdx.take q.2.val).flatMap fun p => appsOf p.2 (p.1.occs A p.2 0)))
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    simp only at hj ho ⊢
    unfold plan.occurrences.applications_loop0.body
    simp only []
    split
    · rename_i hc
      have hj' : j.val < rp.definitions.val.length := by simpa [alloc.vec.Vec.len] using hc
      have hjP : j.val < P.definitions.length := by omega
      obtain ⟨D, hD⟩ : ∃ D, P.definitions[j.val]? = some D :=
        ⟨_, List.getElem?_eq_getElem hjP⟩
      have hnat : NatRep j j.val := ⟨rfl, lt_trans hjP hrep.2.2.1.1⟩
      obtain ⟨occ, hocc, hOrel⟩ :=
        Produce.definitionOccurrences_budget rp ra P A j 0#u128 0 j.val D hin' hnat hD (by simp)
      rw [hocc]
      simp only [bind_ok]
      have hOrel' : List.Forall₂ (OccurrenceRep rp ra) occ.val (D.occs A j.val 0) := hOrel
      have hH := occs_hasExpr P A j.val D 0 hD
      have hxz : P.definitions.zipIdx.take (j.val + 1) =
          P.definitions.zipIdx.take j.val ++ [(D, j.val)] := by
        rw [List.take_add_one]
        have : P.definitions.zipIdx[j.val]? = some (D, j.val) := by
          rw [List.getElem?_zipIdx, hD]; simp
        rw [this]; simp
      have hflat : ((P.definitions.zipIdx.take (j.val + 1)).flatMap fun p =>
            appsOf p.2 (p.1.occs A p.2 0)) =
          ((P.definitions.zipIdx.take j.val).flatMap fun p => appsOf p.2 (p.1.occs A p.2 0)) ++
            appsOf j.val (D.occs A j.val 0) := by
        rw [hxz, List.flatMap_append, List.flatMap_singleton]
      have hlenfull : ((P.definitions.zipIdx.take (j.val + 1)).flatMap fun p =>
            appsOf p.2 (p.1.occs A p.2 0)).length ≤ (P.applications A).length := by
        have h2 := congrArg (fun l => (l.flatMap fun p => appsOf p.2 (p.1.occs A p.2 0)).length)
          (List.take_append_drop (j.val + 1) P.definitions.zipIdx)
        simp only [List.flatMap_append, List.length_append] at h2
        rw [applications_eq]
        omega
      have hB : (((P.definitions.zipIdx.take j.val).flatMap fun p =>
            appsOf p.2 (p.1.occs A p.2 0)) ++ appsOf j.val (D.occs A j.val 0)).length ≤
          Usize.max := by
        rw [← hflat]
        have := apps_total_le P A
        unfold nameLimit at hfit
        omega
      have hinner := apps_inner_spec hin' j j.val hnat occ (D.occs A j.val 0) hOrel' hH _ hB o
        0#usize (Nat.zero_le _) (by simpa [appsOf] using ho)
      step with hinner as ⟨out1, hout1⟩
      step as ⟨d1, hd1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hd1, hflat]
      exact hout1
    · rename_i hc
      have h1 : rp.definitions.val.length ≤ j.val := by simpa [alloc.vec.Vec.len] using hc
      have hjn : j.val = P.definitions.length := by omega
      simp only [spec_ok]
      rw [hjn, List.take_of_length_le (by simp)] at ho
      rw [applications_eq]
      exact ho
  · exact ⟨hd, hout⟩


/-- `Produce.applications`, as it is stated. -/
theorem Produce.applications_budget : Produce.applications BudgetInputs := by
  intro rp ra P A hin
  have hfit := hin.2.2.2.2.2.1.2.1
  have key : plan.occurrences.applications rp ra ⦃ r =>
      List.Forall₂ (ApplicationRep rp ra) r.val (P.applications A) ⦄ := by
    unfold plan.occurrences.applications
    exact apps_outer_spec hin hfit (alloc.vec.Vec.new plan.occurrences.Application) 0#usize
      (Nat.zero_le _) (by simp)
  exact spec_ex key

theorem Produce.applications_proof : Produce.applications :=
  fun rp ra P A hin =>
    Produce.applications_budget rp ra P A hin.budget

end Lemma.Link
