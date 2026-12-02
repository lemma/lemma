module
public import Proofs.TypeSound.Main4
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
  leaf := framedFam_leaf infra
  read := framedFam_read infra
  apply := framedFam_apply
  given := framedFam_given infra
  unit := framedFam_unit infra
  prim := framedFam_prim infra
  logic := framedFam_logic infra
  iter := framedFam_iter infra
  seek := framedFam_seek infra
  fold := framedFam_fold infra
  keyed := framedFam_keyed infra

/-- Every entry of an answer that sweeps is framed: swept entries by the sweep, the others because a
later entry reads them. -/
theorem framed_all' {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {es : List Entry}
    (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → Swept c (Memo.ofEntries es) e.place ∨ ReadLater es i) :
    ∀ e ∈ es, FramedG c A e.place := by
  have hsnd : SoundIn c A (Memo.ofEntries es) := by
    have := soundIn_take infra families hS hA es.length
    rwa [List.take_length] at this
  have key : ∀ k i e, es.length - i ≤ k → es[i]? = some e → FramedG c A e.place := by
    intro k
    induction k with
    | zero =>
      intro i e hk he
      have := (List.getElem?_eq_some_iff.mp he).1
      omega
    | succ k ih =>
      intro i e hk he
      rcases hall i e he with hsw | ⟨j, e1, e2, hij, h1, h2, hr⟩
      · exact FramedG.of_typed (swept_framed infra hS hsnd hsw)
      · have h1' : e1 = e := by rw [he] at h1; exact (Option.some.inj h1).symm
        subst h1'
        have hf2 := ih j e2 (by
          have := (List.getElem?_eq_some_iff.mp h2).1
          omega) h2
        exact framed_reads infra families framedFamilies hS hA h2 hf2 _ hr
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact key es.length i _ (by omega) (List.getElem?_eq_getElem hi)

theorem framed_all {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {es : List Entry}
    (hL : SweepLaw c (c.prog.bound A L.rows) es) :
    ∀ e ∈ es, FramedG c A e.place :=
  framed_all' hS hL.1 hL.2.2.2

/-- Type soundness. -/
theorem typeSoundness (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) :
    TypeSoundness c A L es := by
  intro hS hL e he
  have hA := hL.1
  have hsnd : SoundIn c A (Memo.ofEntries es) := by
    have := soundIn_take infra families hS hA es.length
    rwa [List.take_length] at this
  rcases framed_all hS hL e he with ⟨d, Γ, a, ns, hF, hocc, hT⟩ | ⟨m, u, j, hp, hj, -⟩
  · exact ⟨d, Γ, a, ns, hocc, hF, fun T ht =>
      hsnd _ _ (Memo.ofEntries_of_mem hA.1 he) d Γ a ns T hF hocc ht, fun _ => hT⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hstep := hA.2 i es[i] (List.getElem?_eq_getElem hi)
    rw [hp] at hstep
    generalize es[i].reads = rs at hstep
    generalize es[i].outcome = o at hstep
    cases hstep with
    | sizeOf hΦ hD hsz h ho =>
      obtain ⟨t, r, ht, hr, rfl, rfl, -⟩ := Definition.size_spec hsz
      refine ⟨j.definition, ⟨j.definition, []⟩, .node 0 0 0 0 [], [], ?_, ?_, ?_⟩
      · rw [hp]
        exact Occ.sizeOf hD ht hr
      · rw [hp]
        exact (infra.frameOfInstance c.prog A j hj).2
      · refine ⟨fun T hT => ?_, fun hne => ?_⟩
        · rw [hp] at hT
          exact absurd trivial (Typed.not_sizeOf hT)
        · exact absurd (by rw [hp]) (hne t.measure r.name)

end Lemma.Ir
