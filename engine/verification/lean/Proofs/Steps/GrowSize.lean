module
public import Proofs.F1.Units
public import Proofs.Steps.GrowWalk
public import Proofs.Steps.GrowPrim
public import Proofs.Apply.UnitCells

/-! The cells `size_places` (units.rs) adds, relative to the objects it interns: the size
frame of each instance among the outcomes (`make_frame(j, None)`, `Instance.sizeFrame`), and nothing
else. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Link.F1
open Lemma.Link.RoomLedger (SObj ObjRep)

/-- `size_place` interns the size frame of the instance of its outcome, if it is one. -/
theorem size_place_grow {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) {nm : Usize × Usize} {nl : Nat × Nat}
    (hn : NatRep nm.1 nl.1 ∧ NatRep nm.2 nl.2)
    {o : eval.outcome.Outcome} {o' : Outcome}
    (ho : OutcomeRep ctx.program.exprs.nodes.val heap o o')
    (hex : (∃ I, o' = .val (.inst I)) →
      ∃ i, ExprRep ctx.program.exprs.nodes.val i (.sizeOf nl.1 nl.2)) :
    eval.units.size_place ctx heap nm o ⦃ r => ∀ S : List SObj,
      (∀ I, o' = .val (.inst I) → SObj.frame I.sizeFrame ∈ S) →
        Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
  obtain ⟨n1, n2⟩ := nm
  unfold eval.units.size_place
  cases ho with
  | @val v x hv =>
    simp only
    cases x with
    | inst I =>
      cases hv with
      | inst hc hj =>
        rw [given_instance_of_value heap v _ hc]
        simp only [bind_ok]
        obtain ⟨fr, heap1, hfr, hint, hrep⟩ := s1_make_frame hwf hroom _ I hj none none trivial
        rw [hfr]
        simp only [bind_ok]
        have hex' := size_of_expr_spec hT hn.1 hn.2 (hex ⟨I, rfl⟩)
        step with hex' as ⟨e, he⟩
        intro S hS
        have hrep' : ObjRep ctx.program.exprs.nodes.val heap1 fr.val (.frame I.sizeFrame) := hrep
        exact grow_of_interned hint hrep' (hS I rfl)
    | bool _ | num _ | radical _ _ | amt _ _ | text _ | range _ _ | list _ | keyed _ =>
      obtain ⟨cc, hc, hnot⟩ := value_not_inst (by intro I h; cases h) hv
      rw [given_instance_of_value_other heap v cc hc hnot]
      simp only [bind_ok, spec_ok]
      exact fun S _ => grow_refl _ _ _
  | violation hne hss =>
    simp only [spec_ok]
    exact fun S _ => grow_refl _ _ _

/-- **`size_places` adds no cell besides the size frames of the instances among the outcomes.** -/
theorem size_places_grow {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (names : Slice (Usize × Usize)) (os : Slice eval.outcome.Outcome) (nl : List (Nat × Nat))
    (os' : List Outcome)
    (hn : List.Forall₂ (fun (p : Usize × Usize) (q : Nat × Nat) => NatRep p.1 q.1 ∧ NatRep p.2 q.2)
      names.val nl)
    (hos : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap) os.val os')
    (hex : ∀ (j : Nat) (q : Nat × Nat) (o : Outcome), nl[j]? = some q → os'[j]? = some o →
      (∃ I, o = .val (.inst I)) → ∃ i, ExprRep ctx.program.exprs.nodes.val i (.sizeOf q.1 q.2))
    (hroom : heap.cells.val.length + names.val.length + 1 ≤ Usize.max) (S : List SObj)
    (hS : ∀ I, .val (.inst I) ∈ os' → SObj.frame I.sizeFrame ∈ S) :
    eval.units.size_places ctx heap names os ⦃ r =>
      Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
  have hnl := hn.length_eq
  have hosl := hos.length_eq
  have hzl : (nl.zip os').length = min nl.length os'.length := List.length_zip
  unfold eval.units.size_places eval.units.size_places_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × alloc.vec.Vec eval.outcome.Place × Usize) =>
      (nl.zip os').length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ (nl.zip os').length ∧
      Lists.Grew ctx.program.exprs.nodes.val heap q.1 q.2.2.val ∧
      Grow ctx.program.exprs.nodes.val S 0 heap q.1 ∧ q.2.1.val.length ≤ q.2.2.val)
  · rintro ⟨h, pl, j⟩ ⟨hj, hg, hgr, hpll⟩
    simp only at hj hg hgr hpll ⊢
    unfold eval.units.size_places_loop.body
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
      have hrn := F1.forall₂_getElem?' hn hnj hnlj
      have hro := F1.forall₂_getElem?' hos hoj hosj
      have ixn : Slice.index_usize names j = ok nj := by simp [Slice.index_usize, hnj]
      have ixo : Slice.index_usize os j = ok oj := by simp [Slice.index_usize, hoj]
      simp only [ixn, ixo, bind_ok]
      have hroomj : h.cells.val.length + 2 ≤ Usize.max := by
        have := hg.2.2.1; omega
      have hro' := Lists.outcomeMono hg.1 hro
      have hexj := hex j.val nlj osj hnlj hosj
      have hboth := grow_spec_and (size_place_spec' hg.2.1 hT hroomj hrn hro' hexj)
        (size_place_grow hg.2.1 hT hroomj hrn hro' hexj)
      obtain ⟨⟨o1, h1⟩, hrun1, ⟨hg1, -⟩, hgr1⟩ := s1_spec_exists hboth
      rw [hrun1]
      simp only [bind_ok]
      have hgr2 : Grow ctx.program.exprs.nodes.val S 0 heap h1 :=
        grow_trans hgr (hgr1 S (fun I hI => hS I (by rw [← hI]; exact List.mem_of_getElem? hosj)))
      cases o1 with
      | none =>
        step as ⟨j1, hj1⟩
        have hj1v : j1.val = j.val + 1 := by scalar_tac
        refine ⟨by omega, ?_, hgr2, by omega, by omega⟩
        rw [hj1v]; exact hg.trans hg1
      | some p1 =>
        have hplen : pl.val.length < Usize.max := by
          have := hg.2.2.1
          scalar_tac
        step as ⟨pl1, hpl1⟩
        have hl1 : pl1.val.length = pl.val.length + 1 := by simp [hpl1]
        step as ⟨j1, hj1⟩
        have hj1v : j1.val = j.val + 1 := by scalar_tac
        refine ⟨by omega, ?_, hgr2, by omega, by omega⟩
        rw [hj1v]; exact hg.trans hg1
    · by_cases hjn : j < Slice.len names
      · have hjo : ¬ j < Slice.len os := by scalar_tac
        simp only [hjn, hjo, ↓reduceIte, spec_ok]
        exact hgr
      · simp only [hjn, ↓reduceIte, spec_ok]
        exact hgr
  · exact ⟨by simp, (Lists.Grew.refl hwf).mono (by simp), grow_refl _ _ _, by simp [alloc.vec.Vec.new]⟩

end Lemma.Link
