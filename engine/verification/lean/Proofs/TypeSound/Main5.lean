module
public import Proofs.TypeSound.Main4
public import Proofs.TypeSound.Placed
public import Proofs.TypeSound.Assembly
public import Proofs.TypeSound.FR_Trivial
public import Proofs.TypeSound.FR_Given
public import Proofs.TypeSound.FR_UnitPrim
public import Proofs.TypeSound.FR_Logic
public import Proofs.TypeSound.FR_IterSeek
public import Proofs.TypeSound.FR_FoldKeyed

/-! Type soundness (theorem 1): the entries of an answer have the types of their
places. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- The framing lemmas of all the families. -/
theorem framedFamilies : FramedFamilies where
  leaf := framedFam_leaf
  read := framedFam_read (infra)
  apply := framedFam_apply
  given := framedFam_given (infra)
  unit := framedFam_unit
  prim := framedFam_prim
  logic := framedFam_logic
  iter := framedFam_iter (infra)
  seek := framedFam_seek (infra)
  fold := framedFam_fold (infra)
  keyed := framedFam_keyed (infra)

/-- Every entry of an answer each of which is a place of the request reached through entries
(`PlacedIn`) or read by a later one is framed. -/
theorem framed_all_for {c : Ctx} {A : Annotations} (hS : StructuralSetup c A) {es : List Entry}
    (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) :
    ∀ e ∈ es, FramedG c A e.place :=
  (PlacedFramed.ind (infra) (families) (framedFamilies) hS hA).all hA hall

theorem framed_all' {c : Ctx} {A : Annotations} (hS : Setup c A) {es : List Entry}
    (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) :
    ∀ e ∈ es, FramedG c A e.place :=
  framed_all_for hS.structural hA hall

theorem framed_all {c : Ctx} {A : Annotations} (hS : Setup c A) {es : List Entry}
    (hL : SweepLaw c es) :
    ∀ e ∈ es, FramedG c A e.place :=
  framed_all' hS hL.1 hL.placedIn

/-- Type soundness, for an answer each entry of which is of `PlacedIn` or read by a later one. -/
theorem typeSoundnessFor {c : Ctx} {A : Annotations} {es : List Entry} (hS : StructuralSetup c A)
    (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) : ∀ e ∈ es,
    ∃ (d : Nat) (Γ : Scope) (a : Ann),
      Occ c.prog A d Γ e.place.expr a ∧
      FrameTy c.prog A e.place.frame Γ ∧
      (∀ T, Typed c.prog Γ e.place.expr T →
        OutcomeTy c.prog A e.place.frame T e.outcome) ∧
      ((∀ m u, e.place.expr ≠ .sizeOf m u) → ∃ T, Typed c.prog Γ e.place.expr T) := by
  intro e he
  have hsnd : SoundIn c A (Memo.ofEntries es) := by
    have := soundIn_take (infra) (families) hS hA es.length
    rwa [List.take_length] at this
  rcases framed_all_for hS hA hall e he with ⟨d, Γ, a, hF, hocc, hT⟩ | ⟨m, u, j, hp, hj, -⟩
  · exact ⟨d, Γ, a, hocc, hF, fun T ht =>
      hsnd _ _ (Memo.ofEntries_of_mem hA.1 he) d Γ a T hF hocc ht, fun _ => hT⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hstep := hA.2 i es[i] (List.getElem?_eq_getElem hi)
    rw [hp] at hstep
    generalize es[i].reads = rs at hstep
    generalize es[i].outcome = o at hstep
    cases hstep with
    | sizeOf hΦ hD hsz h ho =>
      obtain ⟨t, r, ht, hr, rfl, rfl, -⟩ := Definition.size_spec hsz
      refine ⟨j.definition, ⟨j.definition, []⟩, .node 0 0 [], ?_, ?_, ?_⟩
      · rw [hp]
        exact Occ.sizeOf hD ht hr
      · rw [hp]
        exact ((infra).frameOfInstance c.prog A j hj).2
      · refine ⟨fun T hT => ?_, fun hne => ?_⟩
        · rw [hp] at hT
          exact absurd trivial (Typed.not_sizeOf hT)
        · exact absurd (by rw [hp]) (hne t.measure r.name)

/-- Type soundness. -/
theorem typeSoundness' {c : Ctx} {A : Annotations} {es : List Entry} (hS : Setup c A)
    (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) : ∀ e ∈ es,
    ∃ (d : Nat) (Γ : Scope) (a : Ann),
      Occ c.prog A d Γ e.place.expr a ∧
      FrameTy c.prog A e.place.frame Γ ∧
      (∀ T, Typed c.prog Γ e.place.expr T →
        OutcomeTy c.prog A e.place.frame T e.outcome) ∧
      ((∀ m u, e.place.expr ≠ .sizeOf m u) → ∃ T, Typed c.prog Γ e.place.expr T) :=
  typeSoundnessFor hS.structural hA hall

theorem typeSoundness (c : Ctx) (A : Annotations) (es : List Entry) :
    TypeSoundness c A es :=
  fun hS hL => typeSoundness' hS hL.1 hL.placedIn

end Lemma.Ir
