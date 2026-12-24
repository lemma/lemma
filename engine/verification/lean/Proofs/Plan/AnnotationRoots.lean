module
public import Proofs.Plan.PremisesBasic
public import Specification.Link.Plan

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir

namespace Lemma.Link

/-- The annotation of a member that `member_ann` finds stands for that of the Lean, at a member of the
program. -/
theorem raw_member_ann_rep {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hin : AnnRep ra P A) {dl : Nat} {D : Definition}
    (hD : P.definitions[dl]? = some D) {m : MemberDecl} (hm : m ∈ D.members) (d l : Usize)
    (hd : d.val = dl) (hl : l.val = m.label) :
    plan.member_ann ra d l ⦃ r => RawAnnRefRep ra r (A.member dl m.label) ⦄ := by
  have h1 := (hin dl D hD).1 m hm
  refine spec_mono (PremMemberAnn_spec ra d l) ?_
  intro r hr
  unfold TreeRep at h1
  revert hr
  rw [hd, hl]
  rcases hroot : memberRoot ra dl m.label with _ | u
  · rw [hroot] at h1
    intro hr; subst hr; exact h1
  · rw [hroot] at h1
    intro hr; subst hr; exact h1

/-- The annotation of the size of a unit that `size_ann` finds stands for that of the Lean, at a unit
of the program. -/
theorem raw_size_ann_rep {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hin : AnnRep ra P A) {dl : Nat} {D : Definition}
    (hD : P.definitions[dl]? = some D) {t : Table} (ht : t ∈ D.tables) {r : UnitRow}
    (hr : r ∈ t.rows) (d m u : Usize) (hd : d.val = dl) (hm : m.val = t.measure)
    (hu : u.val = r.name) :
    plan.size_ann ra d m u ⦃ x => RawAnnRefRep ra x (A.size dl t.measure r.name) ⦄ := by
  have h1 := ((hin dl D hD).2 t ht r hr).1
  refine spec_mono (PremSizeAnn_spec ra d m u) ?_
  intro x hx
  unfold TreeRep at h1
  revert hx
  rw [hd, hm, hu]
  rcases hroot : sizeRoot ra dl t.measure r.name with _ | v
  · rw [hroot] at h1
    intro hx; subst hx; exact h1
  · rw [hroot] at h1
    intro hx; subst hx; exact h1

/-- The annotation of a member that `member_ann` finds stands for that of the Lean, at a member of the
program. -/
theorem member_ann_rep {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hin : AnnRep ra P A) (fit : Annotations.Fits P A) {dl : Nat} {D : Definition}
    (hD : P.definitions[dl]? = some D) {m : MemberDecl} (hm : m ∈ D.members) (d l : Usize)
    (hd : d.val = dl) (hl : l.val = m.label) :
    plan.member_ann ra d l ⦃ r => AnnRefRep ra r (A.member dl m.label) ⦄ := by
  have h1 := (hin dl D hD).1 m hm
  refine spec_mono (PremMemberAnn_spec ra d l) ?_
  intro r hr
  unfold TreeRep at h1
  revert hr
  rw [hd, hl]
  rcases hroot : memberRoot ra dl m.label with _ | u
  · rw [hroot] at h1
    intro hr; subst hr; exact h1
  · rw [hroot] at h1
    intro hr; subst hr; exact ⟨h1, member_tree_lt fit hD hm⟩

/-- The annotation of the size of a unit that `size_ann` finds stands for that of the Lean, at a unit
of the program. -/
theorem size_ann_rep {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hin : AnnRep ra P A) (fit : Annotations.Fits P A) {dl : Nat} {D : Definition}
    (hD : P.definitions[dl]? = some D) {t : Table} (ht : t ∈ D.tables) {r : UnitRow}
    (hr : r ∈ t.rows) (d m u : Usize) (hd : d.val = dl) (hm : m.val = t.measure)
    (hu : u.val = r.name) :
    plan.size_ann ra d m u ⦃ x => AnnRefRep ra x (A.size dl t.measure r.name) ⦄ := by
  have h1 := ((hin dl D hD).2 t ht r hr).1
  refine spec_mono (PremSizeAnn_spec ra d m u) ?_
  intro x hx
  unfold TreeRep at h1
  revert hx
  rw [hd, hm, hu]
  rcases hroot : sizeRoot ra dl t.measure r.name with _ | v
  · rw [hroot] at h1
    intro hx; subst hx; exact h1
  · rw [hroot] at h1
    intro hx; subst hx; exact ⟨h1, size_tree_lt fit hD ht hr⟩

end Lemma.Link
