module
public import Proofs.F1.UnitOut
public import Proofs.F1.Units

/-! Size places are needed only for operands that denote instances.
Both unit expressions and supplied amounts use this walk. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.F1

open Lemma.Ir

theorem size_places_loop_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (names : Slice (Usize × Usize)) (os : Slice eval.outcome.Outcome) (nl : List (Nat × Nat))
    (os' : List Outcome)
    (hn : List.Forall₂ (fun (p : Usize × Usize) (q : Nat × Nat) => NatRep p.1 q.1 ∧ NatRep p.2 q.2)
      names.val nl)
    (hos : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap) os.val os')
    (hex : ∀ (j : Nat) (q : Nat × Nat) (o : Outcome), nl[j]? = some q → os'[j]? = some o →
      (∃ I, o = .val (.inst I)) → ∃ i, ExprRep ctx.program.exprs.nodes.val i (.sizeOf q.1 q.2))
    (hroom : heap.cells.val.length + names.val.length + 1 ≤ Usize.max) :
    eval.units.try_size_places_loop plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer
      ctx.program ctx.annotations ctx.tables ctx.request heap names os ()
      (alloc.vec.Vec.new eval.outcome.Place) 0#usize ⦃ r =>
      ∃ pl, r.1 = .Ok pl ∧ Lists.Grew ctx.program.exprs.nodes.val heap r.2.1 (nl.zip os').length ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) pl.val (sizePlaces nl os') ⦄ := by
  have hnl := hn.length_eq
  have hosl := hos.length_eq
  have hzl : (nl.zip os').length = min nl.length os'.length := List.length_zip
  unfold eval.units.try_size_places_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × Unit × alloc.vec.Vec eval.outcome.Place × Usize) =>
      (nl.zip os').length - q.2.2.2.val)
    (inv := fun q => q.2.2.2.val ≤ (nl.zip os').length ∧
      Lists.Grew ctx.program.exprs.nodes.val heap q.1 q.2.2.2.val ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val q.1) q.2.2.1.val
        (((nl.zip os').take q.2.2.2.val).filterMap fun p => sizePlaceOf p.1 p.2))
  · rintro ⟨h, host, pl, j⟩ ⟨hj, hg, hpl⟩
    simp only at hj hg hpl ⊢
    unfold eval.units.try_size_places_loop.body
    have hl1 := Slice.len_val names
    have hl2 := Slice.len_val os
    by_cases hlt : j.val < (nl.zip os').length
    · have hjn : j < Slice.len names := by scalar_tac
      have hjo : j < Slice.len os := by scalar_tac
      simp only [hjn, hjo, ↓reduceIte]
      have hjnl : j.val < names.val.length := by omega
      have hjol : j.val < os.val.length := by omega
      obtain ⟨nj, hnj⟩ : ∃ x, names.val[j.val]? = some x := ⟨_, List.getElem?_eq_getElem hjnl⟩
      obtain ⟨oj, hoj⟩ : ∃ x, os.val[j.val]? = some x := ⟨_, List.getElem?_eq_getElem hjol⟩
      obtain ⟨nlj, hnlj⟩ : ∃ x, nl[j.val]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨osj, hosj⟩ : ∃ x, os'[j.val]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hrn := forall₂_getElem?' hn hnj hnlj
      have hro := forall₂_getElem?' hos hoj hosj
      have ixn : Slice.index_usize names j = ok nj := by simp [Slice.index_usize, hnj]
      have ixo : Slice.index_usize os j = ok oj := by simp [Slice.index_usize, hoj]
      simp only [ixn, ixo, bind_ok]
      have hroomj : h.cells.val.length + 2 ≤ Usize.max := by
        have := hg.2.2.1; omega
      have hro' := Lemma.Link.HeapSpec.heapExtends_outcome hg.1 hro
      have hexj := hex j.val nlj osj hnlj hosj
      obtain ⟨o1,h1,call,hg1,hrep1⟩ := size_place_spec hg.2.1 hT hroomj hrn hro' hexj
      simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      have hzj : (nl.zip os')[j.val]? = some (nlj, osj) := by simp [List.getElem?_zip_eq_some, hnlj, hosj]
      have hpre := sizePlaces_prefix nl os' j.val hlt
      have hz : (nl.zip os')[j.val] = (nlj, osj) := by
        have := List.getElem?_eq_getElem hlt
        rw [hzj] at this; exact (Option.some.inj this).symm
      rw [hz] at hpre
      simp only at hpre
      cases hso : sizePlaceOf nlj osj with
      | none =>
        cases o1 with
        | some _ => simp [hso, OptPlaceRep] at hrep1
        | none =>
          simp only
          step as ⟨j1, hj1⟩
          have hj1v : j1.val = j.val + 1 := by scalar_tac
          refine ⟨by omega, ?_, ?_, by omega⟩
          · rw [hj1v]; exact hg.trans hg1
          · rw [hj1v, hpre, hso]
            simpa using Lists.placesMono hg1.1 hpl
      | some p2 =>
        cases o1 with
        | none => simp [hso, OptPlaceRep] at hrep1
        | some p1 =>
          simp only [hso, OptPlaceRep] at hrep1
          simp only
          have hplen : pl.val.length < Usize.max := by
            have := hpl.length_eq
            have h3 : (List.filterMap (fun p => sizePlaceOf p.1 p.2) (List.take j.val (nl.zip os'))).length
              ≤ (List.take j.val (nl.zip os')).length := List.length_filterMap_le _ _
            have h4 : (List.take j.val (nl.zip os')).length ≤ j.val := by simp
            omega
          step as ⟨pl1, hpl1⟩
          step as ⟨j1, hj1⟩
          have hj1v : j1.val = j.val + 1 := by scalar_tac
          refine ⟨by omega, ?_, ?_, by omega⟩
          · rw [hj1v]; exact hg.trans hg1
          · rw [hj1v, hpre, hso, hpl1]
            simp only [Option.toList_some]
            exact Lemma.Ir.AbsStep.f2_append_one (Lists.placesMono hg1.1 hpl) hrep1
    · have hjv : j.val = (nl.zip os').length := by omega
      by_cases hjn : j < Slice.len names
      · have hjo : ¬ j < Slice.len os := by scalar_tac
        simp only [hjn, hjo, ↓reduceIte, spec_ok]
        rw [hjv, List.take_length] at hpl
        rw [hjv] at hg
        exact ⟨_, rfl, hg, hpl⟩
      · simp only [hjn, ↓reduceIte, spec_ok]
        rw [hjv, List.take_length] at hpl
        rw [hjv] at hg
        exact ⟨_, rfl, hg, hpl⟩
  · refine ⟨by simp, (Lists.Grew.refl hwf).mono (by simp), ?_⟩
    simp [alloc.vec.Vec.new]

theorem size_places_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (names : Slice (Usize × Usize)) (os : Slice eval.outcome.Outcome) (nl : List (Nat × Nat))
    (os' : List Outcome)
    (hn : List.Forall₂ (fun (p : Usize × Usize) (q : Nat × Nat) => NatRep p.1 q.1 ∧ NatRep p.2 q.2)
      names.val nl)
    (hos : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap) os.val os')
    (hex : ∀ (j : Nat) (q : Nat × Nat) (o : Outcome), nl[j]? = some q → os'[j]? = some o →
      (∃ I, o = .val (.inst I)) → ∃ i, ExprRep ctx.program.exprs.nodes.val i (.sizeOf q.1 q.2))
    (hroom : heap.cells.val.length + names.val.length + 1 ≤ Usize.max) :
    eval.units.size_places ctx heap names os ⦃ r =>
      Lists.Grew ctx.program.exprs.nodes.val heap r.2 (nl.zip os').length ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2) r.1.val (sizePlaces nl os') ⦄ := by
  obtain ⟨⟨decision,dst,⟨⟩⟩,call,pl,success,grew,places⟩ := s1_spec_exists
    (size_places_loop_spec hwf hT names os nl os' hn hos hex hroom)
  change decision = .Ok pl at success
  subst decision
  simp only [eval.units.size_places,eval.units.try_size_places,

    plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,bind_ok,uncurry,
    core.result.Result.Insts.CoreOpsTry.branch,call,spec_ok]
  exact ⟨grew,places⟩

end Lemma.Link.F1
