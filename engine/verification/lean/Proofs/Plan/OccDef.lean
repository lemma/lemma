module
public import Proofs.Plan.OccWalk
public import Proofs.Plan.Pl2Roots
public import Proofs.Plan.RootSpans

/-! `definition_occurrences` and `applications` of `engine/src/core/plan/occurrences.rs`: the occurrences
of the roots of a definition, one root after the other, and the applications among the occurrences
of the definitions. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs Lemma.Ir.Execution

/-- The occurrences of the roots are no more than the nodes of the evidence of the roots. -/
theorem rootsOcc_length_le (Rs : List (Option Nat × Expr × Ann)) :
    (Rs.flatMap fun x => Expr.occ x.2.2 x.2.1).length ≤ (Rs.map fun x => x.2.2.size).sum := by
  rw [List.length_flatMap]
  apply List.sum_le_sum
  intro x _
  exact occ_length_le x.2.2 x.2.1

theorem rootsOcc_take_length_le (Rs : List (Option Nat × Expr × Ann)) (j : Nat) :
    ((Rs.take j).flatMap fun x => Expr.occ x.2.2 x.2.1).length ≤
      (Rs.flatMap fun x => Expr.occ x.2.2 x.2.1).length := by
  have split := congrArg (fun l : List (Option Nat × Expr × Ann) =>
    (l.flatMap fun x => Expr.occ x.2.2 x.2.1).length) (List.take_append_drop j Rs)
  simp only [List.flatMap_append, List.length_append] at split
  omega

abbrev RootState := plan.occurrences.Direct × alloc.vec.Vec plan.occurrences.Root × alloc.vec.Vec plan.occurrences.Occurrence × Usize
abbrev RootResult := core.result.Result plan.occurrences.DefinitionWalk
  eval.storage.Stop × plan.occurrences.Direct

/-- Each root appends its occurrences directly to the preceding root's output.
The result keeps the full traversal history, including inactive stack slots. -/
def RootWalk (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (limit : Nat) (q : RootState)
    (r : ControlFlow RootState RootResult) : Prop :=
  match r with
  | .done result => ∃ v, result.1 = .Ok v ∧ v.entries.val.length ≤ limit
  | .cont next =>
    ∃ root stack T, q.2.1.val[q.2.2.2.val]? = some root ∧
      plan.occurrences.walk directRoots rp ra root.expr root.ann q.2.2.1 () = ok (.Ok (),next.2.2.1,()) ∧
      (alloc.vec.Vec.new plan.occurrences.Occurrence).push
        ⟨root.expr,false,root.ann⟩ = ok stack ∧
      Lemma.Machine.History (occBody rp ra) (fun state _ => OccPending rp ra T state)
        (q.2.2.1,(),stack,1#usize) (.Ok (),next.2.2.1,()) ∧
      next.2.2.1.val.length = T.length ∧ next.2.2.1.val.length ≤ limit

/-- The loop over the roots of a definition. -/
theorem def_occ_loop_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hin : WalkInputs rp ra P A) (roots : alloc.vec.Vec plan.occurrences.Root)
    (Rs : List (Option Nat × Expr × Ann))
    (hR : List.Forall₂ (RootEntryRep rp ra) roots.val Rs) (hH : ∀ x ∈ Rs, P.HasExpr x.2.1)
    (hB : (Rs.map fun x => x.2.2.size).sum ≤ Usize.max)
    (out : alloc.vec.Vec plan.occurrences.Occurrence) (i : Usize)
    (hi : i.val ≤ roots.val.length)
    (ends : ∀ k, k < i.val → (roots.val.map fun root => root.«end».val)[k]? =
      some (rootOffset Rs (k+1)))
    (hout : List.Forall₂ (OccurrenceRep rp ra) out.val
      ((Rs.take i.val).flatMap fun x => Expr.occ x.2.2 x.2.1)) :
    plan.occurrences.indexed_occurrences_loop directRoots rp ra () roots out i ⦃ r =>
      Lemma.Machine.History
        (fun q : RootState => plan.occurrences.indexed_occurrences_loop.body directRoots rp ra q.1 q.2.1 q.2.2.1 q.2.2.2)
        (RootWalk rp ra (Rs.flatMap fun x => Expr.occ x.2.2 x.2.1).length) ((),roots,out,i) r ∧
      ∃ v, r = (.Ok v,()) ∧ List.Forall₂ (OccurrenceRep rp ra) v.entries.val (Rs.flatMap fun x => Expr.occ x.2.2 x.2.1) ∧
      RootEnds Rs (v.roots.val.map fun root => root.«end».val) ⦄ := by
  have hRl : roots.val.length = Rs.length := hR.length_eq
  unfold plan.occurrences.indexed_occurrences_loop
  apply Lemma.Machine.history
    (measure := fun (q : RootState) => roots.val.length - q.2.2.2.val)
    (inv := fun q => q.2.2.2.val ≤ q.2.1.val.length ∧
      List.Forall₂ (RootEntryRep rp ra) q.2.1.val Rs ∧
      (∀ k, k < q.2.2.2.val → (q.2.1.val.map fun root => root.«end».val)[k]? =
        some (rootOffset Rs (k+1))) ∧
      List.Forall₂ (OccurrenceRep rp ra) q.2.2.1.val
        ((Rs.take q.2.2.2.val).flatMap fun x => Expr.occ x.2.2 x.2.1))
    (post := fun r : RootResult => ∃ v, r = (.Ok v,()) ∧
      List.Forall₂ (OccurrenceRep rp ra) v.entries.val (Rs.flatMap fun x => Expr.occ x.2.2 x.2.1) ∧
      RootEnds Rs (v.roots.val.map fun root => root.«end».val))
  · rintro ⟨_, active, o, j⟩ ⟨hj, hactive, prior, ho⟩
    simp only at hj hactive prior ho ⊢
    have same := hactive.length_eq
    unfold plan.occurrences.indexed_occurrences_loop.body
    simp only []
    split
    · rename_i hc
      have hj' : j.val < active.val.length := by simpa [alloc.vec.Vec.len] using hc
      have hg : active.val[j.val]? = some active.val[j.val] := List.getElem?_eq_getElem hj'
      simp only [HeapSpec.vec_index_ok hg, bind_ok]
      have hjR : j.val < Rs.length := by omega
      have hrep := forall₂_getElem hactive hj' hjR
      have hxm : Rs[j.val] ∈ Rs := List.getElem_mem hjR
      have total := rootsOcc_length_le Rs
      have hsum := rootsOcc_take_length_le Rs (j.val + 1)
      have hxtake : Rs.take (j.val + 1) = Rs.take j.val ++ [Rs[j.val]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hjR]; simp
      have hflat : ((Rs.take (j.val + 1)).flatMap fun x => Expr.occ x.2.2 x.2.1) =
          ((Rs.take j.val).flatMap fun x => Expr.occ x.2.2 x.2.1) ++
            Expr.occ Rs[j.val].2.2 Rs[j.val].2.1 := by
        rw [hxtake, List.flatMap_append, List.flatMap_singleton]
      rw [hflat] at hsum
      obtain ⟨v,hv,hvrel,stack,init,walk⟩ :=
        walk_history hin (hH _ hxm) hrep.1 hrep.2 o _ ho (by
          intro it mem
          obtain ⟨z,hz,hmem⟩ := List.mem_flatMap.mp mem
          exact hasExpr_of_sub (hH z (List.mem_of_mem_take hz)) (occ_sub _ _ it hmem))
          (hsum.trans (total.trans hB))
      simp only [hv,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      simp only [HeapSpec.vec_index_mut_ok hg,bind_ok,uncurry]
      step as ⟨j1, hj1⟩
      refine ⟨⟨_,stack,_,hg,hv,init,walk,hvrel.length_eq,hvrel.length_eq.le.trans hsum⟩,
        ?_, ?_, ?_, ?_, by omega⟩
      · rw [alloc.vec.Vec.set_val_eq,List.length_set]
        omega
      · rw [alloc.vec.Vec.set_val_eq,List.forall₂_iff_get]
        refine ⟨by simpa using same, fun k hk hk' => ?_⟩
        simp only [List.get_eq_getElem]
        by_cases hit : j.val = k
        · subst k
          rw [List.getElem_set_self]
          exact hrep
        · rw [List.getElem_set_ne hit]
          exact forall₂_getElem hactive (by omega) hk'
      · intro k hk
        rw [alloc.vec.Vec.set_val_eq,List.map_set]
        by_cases hit : j.val = k
        · subst k
          rw [List.getElem?_set_self (by simpa using hj')]
          change some v.val.length = _
          rw [hvrel.length_eq,← hflat]
          rfl
        · rw [List.getElem?_set_ne hit]
          exact prior k (by omega)
      · rw [hj1, hflat]
        exact hvrel
    · rename_i hc
      have h1 : active.val.length ≤ j.val := by simpa [alloc.vec.Vec.len] using hc
      have hjn : j.val = active.val.length := by omega
      simp only [spec_ok]
      rw [hjn, same, List.take_length] at ho
      exact ⟨⟨_,rfl,ho.length_eq.le⟩,_,rfl,ho,by simpa using same,fun k hk => prior k (by omega)⟩
  · exact ⟨hi, hR, ends, hout⟩


theorem rootsOf_hasExpr {P : Program} {A : Annotations} {dl : Nat} {D : Definition}
    (hD : P.definitions[dl]? = some D) : ∀ x ∈ D.rootsOf A dl, P.HasExpr x.2.1 := by
  intro x hx
  have hDm : D ∈ P.definitions := List.mem_of_getElem? hD
  unfold Definition.rootsOf at hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
    exact ⟨D, hDm, Or.inl ⟨m, hm, Relation.ReflTransGen.refl⟩⟩
  · obtain ⟨t, ht, h⟩ := List.mem_flatMap.mp h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    exact ⟨D, hDm, Or.inr ⟨t, ht, r, hr, Or.inl Relation.ReflTransGen.refl⟩⟩

/-- The output limit is the exact length returned by the Rust walk, including
when the annotation tree stops before all the expression's operands. -/
theorem definition_occurrences_history {rp ra P A d dl D} (hin : PlanInputs rp ra P A)
    (hd : NatRep d dl) (hD : P.definitions[dl]? = some D) :
    ∃ v : plan.occurrences.DefinitionWalk,
      plan.occurrences.definition_occurrences rp ra d = ok v.entries ∧
      DefinitionWalkRep rp ra A v (D,dl) ∧
      (∀ idx, eval.context.member_ann_table ra = ok idx →
        plan.occurrences.indexed_occurrences directRoots rp ra d idx
          (alloc.vec.Vec.new _) () = ok (.Ok v,())) ∧
      v.entries.val.length < nodeLimit ∧
      ∃ roots, plan.occurrences.roots_of rp ra d = ok roots ∧
        Lemma.Machine.History
          (fun q : RootState => plan.occurrences.indexed_occurrences_loop.body directRoots rp ra
            q.1 q.2.1 q.2.2.1 q.2.2.2)
          (RootWalk rp ra v.entries.val.length) ((),roots,alloc.vec.Vec.new _,0#usize) (.Ok v,()) := by
  have hspot := rootsOf_size_le_spot (A := A) hD
  have hsn := hin.2.2.2.2.2.1.2.1
  have hroom := nodeLimit_room.1
  have hB : ((D.rootsOf A dl).map fun x => x.2.2.size).sum ≤ Usize.max := by
    omega
  obtain ⟨roots,call,rep⟩ := spec_imp_exists (roots_spec rp ra P A hin d dl D hd hD)
  obtain ⟨r,run,history,v,rfl,rows,directory⟩ := spec_imp_exists
    (def_occ_loop_spec hin.walk roots (D.rootsOf A dl) rep (rootsOf_hasExpr hD) hB
      (alloc.vec.Vec.new _) 0#usize (Nat.zero_le _) (by simp) (by simp))
  refine ⟨v,?_,⟨?_,directory⟩,?_,?_,roots,call,?_⟩
  · unfold plan.occurrences.definition_occurrences
    unfold plan.occurrences.roots_of at call
    obtain ⟨index,built,get⟩ := (HeapSpec.bind_eq_ok ..).mp call
    rw [built,bind_ok]
    unfold plan.occurrences.indexed_occurrences
    simp only [get,bind_ok,directRoots,run,uncurry] at run ⊢
  · change List.Forall₂ _ _ (D.occs A dl)
    unfold Definition.occs Definition.roots
    rw [List.flatMap_map]
    exact rows
  · intro idx built
    unfold plan.occurrences.roots_of at call
    rw [built,bind_ok] at call
    unfold plan.occurrences.indexed_occurrences
    rw [call,bind_ok]
    exact run
  · rw [rows.length_eq]
    have bound := rootsOcc_length_le (D.rootsOf A dl)
    omega
  · rw [rows.length_eq]
    exact history

theorem Produce.definitionOccurrences_proof : Produce.definitionOccurrences := by
  intro rp ra P A d dl D hin hd hD
  obtain ⟨v,run,rows,indexed,_⟩ := definition_occurrences_history hin hd hD
  exact ⟨v,run,rows,indexed⟩

end Lemma.Link
