module
public import Proofs.Reasons.RankingFound
public import Proofs.Reasons.RankingSecondary

/-! The loops of `rank_paths` of `engine/src/core/plan/ranking_reasons.rs` against the queue of positions. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Ir.Typing Lemma.Proofs

open Classical

/-- `ranked_from` of the item of a node of the walk is the ranking at its position. -/
theorem rr_ranked_walked (hL : Decide.leastType) (hTy : Decide.typedAs) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A) {w : plan.ranking_reasons.Walked}
    {p : RPos} (hw : WRep P rp ra w p) (S : Nat) (hS : p.Within S) (hSN : S < nameLimit) :
    plan.ranking_reasons.ranked_from rp ra w.item ⦃ r => r = true ↔ RkR P A p ⦄ :=
  rr_ranked_from hL hTy hin hAll hw.1 (by have := hS.1; simp only; omega)
    (by have := hS.2.1; simp only; omega)

/-- `copy_walked` copies a node of the walk. -/
theorem rr_copy_walked (w : plan.ranking_reasons.Walked) :
    plan.ranking_reasons.copy_walked w = ok w := by
  unfold plan.ranking_reasons.copy_walked
  rw [rk_copy_item]
  simp only [bind_ok]
  obtain ⟨v, hv0, hv⟩ := spec_imp_exists (rr_copy_path (alloc.vec.Vec.deref w.path))
  rw [hv0]
  simp only [bind_ok]
  have hv' : v = w.path := alloc.vec.Vec.ext _ _ (by simpa [Lemma.Proofs.deref_val] using hv)
  subst hv'
  rfl

/-- The loop of `rank_paths` that asks whether the children are all ranked. -/
theorem rr_all_loop (hL : Decide.leastType) (hTy : Decide.typedAs) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A) (kids : alloc.vec.Vec plan.ranking_reasons.Walked)
    {Ks : List RPos} (hK : List.Forall₂ (WRep P rp ra) kids.val Ks) (S : Nat)
    (hS : ∀ q ∈ Ks, q.Within S) (hSN : S < nameLimit) (all : Bool) (k : Usize)
    (hk : k.val ≤ kids.val.length) :
    plan.ranking_reasons.rank_paths_loop0_loop0 rp ra kids all k ⦃ r =>
      r = true ↔ (all = true ∧ ∀ q ∈ Ks.drop k.val, RkR P A q) ⦄ := by
  have hlen := hK.length_eq
  unfold plan.ranking_reasons.rank_paths_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => kids.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ kids.val.length ∧
      ((all = true ∧ ∀ q' ∈ Ks.drop k.val, RkR P A q') ↔
        (q.1 = true ∧ ∀ q' ∈ Ks.drop q.2.val, RkR P A q')))
  · rintro ⟨a1, j⟩ ⟨hj, hiff⟩
    simp only at hj hiff ⊢
    unfold plan.ranking_reasons.rank_paths_loop0_loop0.body
    by_cases ha : a1 = true
    · subst ha
      simp only [↓reduceIte]
      by_cases hlt : j.val < kids.val.length
      · have hlt' : j < alloc.vec.Vec.len kids := (vec_len_lt kids j).mpr hlt
        simp only [hlt', ↓reduceIte]
        obtain ⟨wk, hwk⟩ : ∃ wk, kids.val[j.val]? = some wk := ⟨_, List.getElem?_eq_getElem hlt⟩
        rw [alloc.vec.Vec.index_slice_index, vec_idx j hwk]
        simp only [bind_ok]
        rw [rk_copy_item]
        simp only [bind_ok]
        obtain ⟨q, hq, hwq⟩ := Lemma.Ir.forall₂_getElem? hK hwk
        have hqS : q ∈ Ks := List.mem_of_getElem? hq
        have hr := rr_ranked_walked hL hTy hin hAll hwq S (hS q hqS) hSN
        step with hr as ⟨b, hb⟩
        step as ⟨j1, hj1⟩
        have hdrop : Ks.drop j.val = q :: Ks.drop (j.val + 1) := by
          rw [List.drop_eq_getElem_cons (by omega)]
          have := List.getElem?_eq_getElem (l := Ks) (i := j.val) (by omega)
          rw [hq] at this
          exact congrArg (· :: _) (Option.some.inj this).symm
        refine ⟨by omega, ?_, by omega⟩
        rw [hj1, hb]
        rw [hdrop] at hiff
        simp only [List.mem_cons, forall_eq_or_imp, true_and] at hiff
        exact hiff
      · have hlt' : ¬ j < alloc.vec.Vec.len kids := fun h => hlt ((vec_len_lt kids j).mp h)
        simp only [hlt', ↓reduceIte, spec_ok]
        have hd : Ks.drop j.val = [] := List.drop_of_length_le (by omega)
        rw [hd] at hiff
        simpa using hiff.symm
    · have hf : a1 = false := by simpa using ha
      subst hf
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      simpa using hiff.symm
  · exact ⟨hk, Iff.rfl⟩

/-- The loop of `rank_paths` that pushes the children on the stack. -/
theorem rr_push_loop (kids : alloc.vec.Vec plan.ranking_reasons.Walked)
    (stack : alloc.vec.Vec plan.ranking_reasons.Walked) (k : Usize)
    (hk : k.val ≤ kids.val.length)
    (hcap : stack.val.length + (kids.val.length - k.val) < Usize.max) :
    plan.ranking_reasons.rank_paths_loop0_loop1 stack kids k ⦃ r =>
      r.val = stack.val ++ kids.val.drop k.val ⦄ := by
  unfold plan.ranking_reasons.rank_paths_loop0_loop1
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.ranking_reasons.Walked × Usize) => kids.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ kids.val.length ∧
      stack.val ++ kids.val.drop k.val = q.1.val ++ kids.val.drop q.2.val ∧
      q.1.val.length + (kids.val.length - q.2.val) < Usize.max)
  · rintro ⟨st, j⟩ ⟨hj, hst, hc⟩
    simp only at hj hst hc ⊢
    unfold plan.ranking_reasons.rank_paths_loop0_loop1.body
    by_cases hlt : j.val < kids.val.length
    · have hlt' : j < alloc.vec.Vec.len kids := (vec_len_lt kids j).mpr hlt
      simp only [hlt', ↓reduceIte]
      obtain ⟨wk, hwk⟩ : ∃ wk, kids.val[j.val]? = some wk := ⟨_, List.getElem?_eq_getElem hlt⟩
      rw [alloc.vec.Vec.index_slice_index, vec_idx j hwk]
      simp only [bind_ok]
      rw [rr_copy_walked]
      simp only [bind_ok]
      have hcap' : st.val.length < Usize.max := by omega
      step with alloc.vec.Vec.push_spec st wk hcap' as ⟨st1, hst1⟩
      step as ⟨j1, hj1⟩
      have hdrop : kids.val.drop j.val = wk :: kids.val.drop (j.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt]
        have := List.getElem?_eq_getElem (l := kids.val) (i := j.val) hlt
        rw [hwk] at this
        exact congrArg (· :: _) (Option.some.inj this).symm
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [hst1, hj1, hst, hdrop]; simp
      · rw [hst1, hj1]; simp; omega
    · have hlt' : ¬ j < alloc.vec.Vec.len kids := fun h => hlt ((vec_len_lt kids j).mp h)
      simp only [hlt', ↓reduceIte, spec_ok]
      have hd : kids.val.drop j.val = [] := List.drop_of_length_le (by omega)
      rw [hd] at hst
      simpa using hst.symm
  · exact ⟨hk, rfl, hcap⟩

/-- The failures that the walk has found stand for the list of paths and flags. -/
def FoundRep (fl : List plan.ranking_reasons.Found) (fs : List (List Nat × Bool)) : Prop :=
  fl.map (fun f => (f.path.val.map (·.val), f.secondary)) = fs

theorem kidsRep_list {P : Program} {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {kids : alloc.vec.Vec plan.ranking_reasons.Walked} {x : RPos}
    (h : KidsRep P rp ra kids (rkKids P x x.e.parts.length)) :
    List.Forall₂ (WRep P rp ra) kids.val (rkKidList P x) := by
  unfold KidsRep at h
  unfold rkKidList
  rw [List.forall₂_map_right_iff]
  exact h

theorem rkFound_none {P : Program} {A : Annotations} {x : RPos}
    (h : ¬ RkInner P A x) : rkFound P A x = none := by
  unfold rkFound; simp [h]

theorem rkFound_some {P : Program} {A : Annotations} {x : RPos}
    (h : RkInner P A x) : rkFound P A x = some (x.path, decide (rkSec P A x)) := by
  unfold rkFound; simp [h]

/-- The failure that a node of the walk adds to those found. -/
theorem rr_found_step (hL : Decide.leastType) (hTy : Decide.typedAs) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A) {w : plan.ranking_reasons.Walked}
    {x : RPos} (hw : WRep P rp ra w x) (S : Nat) (hS : x.Within S) (hSN : S < nameLimit)
    (found : alloc.vec.Vec plan.ranking_reasons.Found) (all : Bool)
    (hall : all = true ↔ ∀ q ∈ rkKidList P x, RkR P A q) (hcap : found.val.length < Usize.max)
    (fs : List (List Nat × Bool)) (hf : FoundRep found.val fs) :
    (if all = true then do
            let i1 ← plan.ranking.copy_item w.item
            let b ← plan.ranking_reasons.ranked_from rp ra i1
            if b = true then ok found
              else do
                let v ← plan.ranking_reasons.copy_path w.path.deref
                let b1 ← plan.ranking_reasons.secondary rp ra w
                found.push { path := v, secondary := b1 }
          else ok found : Result (alloc.vec.Vec plan.ranking_reasons.Found)) ⦃ f1 =>
      FoundRep f1.val (fs ++ (rkFound P A x).toList) ⦄ := by
  by_cases hallb : all = true
  · simp only [hallb, ↓reduceIte]
    rw [rk_copy_item]
    simp only [bind_ok]
    step with rr_ranked_walked hL hTy hin hAll hw S hS hSN as ⟨b, hb⟩
    by_cases hbb : b = true
    · simp only [hbb, ↓reduceIte, spec_ok]
      have : ¬ RkInner P A x := fun h => h.1 (hb.mp hbb)
      rw [rkFound_none this]
      simpa using hf
    · have hbf : b = false := by simpa using hbb
      subst hbf
      simp only [Bool.false_eq_true, ↓reduceIte]
      step with rr_copy_path w.path.deref as ⟨v, hv⟩
      step with rr_secondary hL hin hAll hw S hS hSN as ⟨b1, hb1⟩
      step with alloc.vec.Vec.push_spec found _ hcap as ⟨f1, hf1⟩
      have hin' : RkInner P A x := ⟨fun h => hbb (hb.mpr h), hall.mp hallb⟩
      rw [rkFound_some hin']
      unfold FoundRep at hf ⊢
      rw [hf1, List.map_append, hf]
      have hpv : v.val.map (·.val) = x.path := by
        rw [hv, Lemma.Proofs.deref_val]; exact hw.2.1
      have hb1' : b1 = decide (rkSec P A x) := by
        cases b1 <;> simp_all
      simp [hpv, hb1']
  · simp only [hallb]
    have : ¬ RkInner P A x := fun h => hallb (hall.mpr h.2)
    rw [rkFound_none this]
    simpa using hf

/-- The loop of `rank_paths` over the queue. -/
theorem rr_rank_loop (hL : Decide.leastType) (hTy : Decide.typedAs) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A) {root : RPos} (hr : RItemOk P root)
    {S : Nat} (hSr : root.Within S) (hSN : S < nameLimit)
    (found0 : alloc.vec.Vec plan.ranking_reasons.Found)
    (stack0 : alloc.vec.Vec plan.ranking_reasons.Walked) (next0 : Usize) (L0 : List RPos)
    (hinv0 : RBInv P root L0 next0.val) (hst0 : List.Forall₂ (WRep P rp ra) stack0.val L0)
    (hf0 : FoundRep found0.val ((L0.take next0.val).filterMap (rkFound P A))) :
    plan.ranking_reasons.rank_paths_loop0 rp ra found0 stack0 next0 ⦃ r =>
      ∃ L, RBInv P root L L.length ∧ FoundRep r.val (L.filterMap (rkFound P A)) ⦄ := by
  have hbig := rk_nameLimit_lt hin
  have hTN : root.t.size < nameLimit := by have := hSr.1; omega
  unfold plan.ranking_reasons.rank_paths_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.ranking_reasons.Found ×
        alloc.vec.Vec plan.ranking_reasons.Walked × Usize) => root.t.size - q.2.2.val)
    (inv := fun q => ∃ L, RBInv P root L q.2.2.val ∧ List.Forall₂ (WRep P rp ra) q.2.1.val L ∧
      FoundRep q.1.val ((L.take q.2.2.val).filterMap (rkFound P A)))
  · rintro ⟨found, stack, next⟩ ⟨L, hinv, hst, hfd⟩
    simp only at hinv hst hfd ⊢
    unfold plan.ranking_reasons.rank_paths_loop0.body
    have hlen := hst.length_eq
    by_cases hlt : next.val < stack.val.length
    · have hlt' : next < alloc.vec.Vec.len stack := (vec_len_lt stack next).mpr hlt
      simp only [hlt', ↓reduceIte]
      obtain ⟨wk, hwk⟩ : ∃ wk, stack.val[next.val]? = some wk := ⟨_, List.getElem?_eq_getElem hlt⟩
      rw [alloc.vec.Vec.index_slice_index, vec_idx next hwk]
      simp only [bind_ok]
      rw [rr_copy_walked]
      simp only [bind_ok]
      obtain ⟨x, hx, hwx⟩ := Lemma.Ir.forall₂_getElem? hst hwk
      have hxL : x ∈ L := List.mem_of_getElem? hx
      have hxS : x.Within S := RReach.within hr hSr (rbinv_sound hinv x hxL)
      have hxok := hinv.ok x hxL
      have hroom := rbinv_room hinv hx
      have hnext1 : next.val + 1 ≤ Usize.max := by omega
      step as ⟨next1, hnext1v⟩
      step with rr_children hL hin hwx S hxS hSN as ⟨kids, hkids⟩
      have hK := kidsRep_list hkids
      have hKS : ∀ q ∈ rkKidList P x, q.Within S := by
        intro q hq
        obtain ⟨i, hi⟩ := mem_rkKidList.mp hq
        exact (rkKid_inv hxok.1 hxok.2 hi).2.2.2.2 S hxS
      step with rr_all_loop hL hTy hin hAll kids hK S hKS hSN true 0#usize (by simp) as ⟨all, hall⟩
      have hfl : found.val.length ≤ next.val := by
        have := congrArg List.length hfd
        simp only [List.length_map] at this
        rw [this]
        exact (List.length_filterMap_le _ _).trans (by simp)
      have hcap : found.val.length < Usize.max := by
        have := rbinv_room hinv hx
        have h2 : next.val < L.length := (List.getElem?_eq_some_iff.mp hx).1
        omega
      step with rr_found_step hL hTy hin hAll hwx S hxS hSN found all (by simpa using hall) hcap _ hfd
        as ⟨found1, hf1⟩
      have hcap2 : stack.val.length + (kids.val.length - (0#usize).val) < Usize.max := by
        have := hK.length_eq
        have h3 := rbinv_room hinv hx
        have h4 : ((0#usize : Usize)).val = 0 := rfl
        rw [h4]
        omega
      step with rr_push_loop kids stack 0#usize (by simp) hcap2 as ⟨stack1, hs1⟩
      have hnT : next.val < root.t.size := by
        have := rbinv_room hinv hx
        have h2 : next.val < L.length := (List.getElem?_eq_some_iff.mp hx).1
        omega
      refine ⟨⟨L ++ rkKidList P x, ?_, ?_, ?_⟩, by omega⟩
      · rw [hnext1v]; exact rbinv_step hinv hx
      · rw [hs1]
        simpa using List.rel_append hst hK
      · rw [hnext1v]
        have htake : (L ++ rkKidList P x).take (next.val + 1) = L.take next.val ++ [x] := by
          rw [List.take_append_of_le_length (by have := (List.getElem?_eq_some_iff.mp hx).1; omega),
            List.take_add_one, hx]; rfl
        have hsing : List.filterMap (rkFound P A) [x] = (rkFound P A x).toList := by
          rcases h : rkFound P A x with _ | y <;> simp [h]
        rw [htake, List.filterMap_append, hsing]
        exact hf1
    · have hnl : next.val = L.length := by
        have := hinv.le
        have : ¬ next.val < stack.val.length := fun h => hlt h
        omega
      have hlt' : ¬ next < alloc.vec.Vec.len stack := fun h => hlt ((vec_len_lt stack next).mp h)
      simp only [hlt', ↓reduceIte, spec_ok]
      rw [hnl] at hinv hfd
      refine ⟨L, hinv, ?_⟩
      rw [List.take_length] at hfd
      exact hfd
  · exact ⟨L0, hinv0, hst0, hf0⟩

/-- The indices of the path of a position that is reached are below the size of the tree of the root. -/
theorem RReach.path_lt {P : Program} {root q : RPos} (hr : RItemOk P root) (h : RReach P root q)
    (hp : root.path = []) : (∀ i ∈ q.path, i < root.t.size) ∧ q.t.size ≤ root.t.size := by
  induction h with
  | root => exact ⟨by simp [hp], le_refl _⟩
  | @kid p q hp' hk ih =>
    obtain ⟨hok, -⟩ := RReach.ok hr hp'
    obtain ⟨i, hi⟩ := mem_rkKidList.mp hk
    have hinv := rkKid_inv hok.1 hok.2 hi
    have hlt : i < p.e.parts.length := by
      unfold rkKid at hi
      rcases hpe : p.e.parts[i]? with _ | e'
      · rw [hpe] at hi; simp at hi
      · exact (List.getElem?_eq_some_iff.mp hpe).1
    have hl := (Lemma.Ir.fits_parts hok.2).1
    have h3 := rk_length_le_sum p.t.parts (fun u _ => Lemma.Ir.Typing.Ann.size_pos u)
    have h4 := rk_parts_size_le p.t
    refine ⟨fun j hj => ?_, by omega⟩
    rw [hinv.1] at hj
    rcases List.mem_append.mp hj with hj | hj
    · exact ih.1 j hj
    · simp only [List.mem_singleton] at hj
      subst hj
      omega

/-- `rank_paths` for the expression of a spot. -/
theorem rr_rank_paths (hL : Decide.leastType) (hTy : Decide.typedAs) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A) {d expr : Usize} {a : plan.AnnRef}
    {dl : Nat} {e : Expr} {x t : Ann} (hd : NatRep d dl) (hE : ExprRep rp.exprs.nodes.val expr.val e)
    (hA : AnnRefRep ra a x) (hHE : P.HasExpr e) (ht : Ann.Fits t e) (hts : t.size < nameLimit) :
    plan.ranking_reasons.rank_paths rp ra d expr a ⦃ r => ∃ fs, FoundRep r.val fs ∧
      RankOut P A dl e x fs ∧ (∀ f ∈ fs, ∀ i ∈ f.1, i < nameLimit) ∧ r.val.length < nameLimit ⦄ := by
  have hbig := rk_nameLimit_lt hin
  unfold plan.ranking_reasons.rank_paths
  obtain ⟨fit, hfitc, hfiti⟩ := Decide.fits_proof rp ra P A expr a e x hin hHE hE hA
  rw [hfitc]
  simp only [bind_ok]
  rw [rk_copy_item]
  simp only [bind_ok]
  have hwf : Scope.WF P ⟨dl, []⟩ := fun T hT => nomatch hT
  have hroot : RItemOk P (rkRoot dl e x t) := ⟨hwf, ht⟩
  have hrep : RkItemRep P rp ra ⟨expr, a, ⟨d, alloc.vec.Vec.new ir.syntax.Ty⟩,
      alloc.vec.Vec.new (Usize × Usize)⟩ ⟨e, ⟨dl, []⟩, [], x, t⟩ :=
    ⟨hE, ⟨hd, by simp [alloc.vec.Vec.new]⟩, by simp [alloc.vec.Vec.new], hA, hwf, ht, hts⟩
  have hrf := rr_ranked_from hL hTy hin hAll hrep (by simp; omega) (by simp; omega)
  step with hrf as ⟨b1, hb1⟩
  have hb1' : b1 = true ↔ Ranked P A ⟨dl, []⟩ [] e x := hb1
  by_cases hb : b1 = true
  · simp only [hb, ↓reduceIte, spec_ok]
    have hR := hb1'.mp hb
    refine ⟨[], by simp [FoundRep, alloc.vec.Vec.new], ⟨List.Pairwise.nil, by simp, ?_⟩, by simp, by simp [alloc.vec.Vec.new]; omega⟩
    intro ns hns
    exact absurd hR hns.1
  · have hbf : b1 = false := by simpa using hb
    subst hbf
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hnR : ¬ Ranked P A ⟨dl, []⟩ [] e x := fun h => hb (hb1'.mpr h)
    have hcap : (alloc.vec.Vec.new plan.ranking_reasons.Walked).val.length < Usize.max := by
      simp [alloc.vec.Vec.new]; omega
    step with alloc.vec.Vec.push_spec _ _ hcap as ⟨stack, hstack⟩
    have hnamed : fit = decide (Ann.Fits x e) := by
      cases fit <;> simp_all
    have hwrep : WRep P rp ra ⟨⟨expr, a, ⟨d, alloc.vec.Vec.new ir.syntax.Ty⟩,
        alloc.vec.Vec.new (Usize × Usize)⟩, alloc.vec.Vec.new Usize, fit⟩ (rkRoot dl e x t) :=
      ⟨hrep, by simp [alloc.vec.Vec.new, rkRoot], by simp [rkRoot, hnamed]⟩
    have hSr : (rkRoot dl e x t).Within t.size := by
      simp [RPos.Within, rkRoot]
    have hloop := rr_rank_loop hL hTy hin hAll hroot hSr (by have := hSr.1; simp only [rkRoot] at this; omega) (alloc.vec.Vec.new plan.ranking_reasons.Found) stack 0#usize [rkRoot dl e x t]
      (by simpa using rbinv_init P _ hroot (by simp [rkRoot]))
      (by rw [hstack]; simp [alloc.vec.Vec.new]; exact hwrep)
      (by simp [FoundRep, alloc.vec.Vec.new])
    step with hloop as ⟨found, L, hinv, hfr⟩
    refine ⟨_, hfr, rankOut_of_queue hroot hnR hinv, ?_, ?_⟩
    swap
    · have h1 := congrArg List.length hfr
      simp only [List.length_map] at h1
      rw [h1]
      have h2 := rbinv_length hinv
      have h3 := (List.length_filterMap_le (rkFound P A) L)
      simp only [rkRoot] at h2
      omega
    intro f hf i hi
    obtain ⟨q, hq, hqf⟩ := List.mem_filterMap.mp hf
    unfold rkFound at hqf
    split at hqf
    · simp only [Option.some.injEq] at hqf
      subst hqf
      have := (RReach.path_lt hroot (rbinv_sound hinv q hq) (by simp [rkRoot])).1 i hi
      simp only [rkRoot] at this
      omega
    · simp at hqf

end Lemma.Link
