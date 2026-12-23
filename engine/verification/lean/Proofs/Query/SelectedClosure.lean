module
public import Proofs.Query.ChoiceSeeds
public import Proofs.Query.CloseLoop

@[expose] public section

namespace Lemma.Link.CloseLoop

open Lemma.Ir

variable {c : Ctx} {π ρ : Place} {k : Key}

def OneChoice (π : Place) : Prop :=
  ∃ Φ d test body ty, π = ⟨Φ, .choose d [(test,body)] ty⟩

/-- Only the entry can change where traversal starts. Once selected,
a place contributes its entire pending closure. -/
def Seeds (c : Ctx) (π ρ : Place) : Prop :=
  MayBePresent (c.widening c.ann) π ∧ CanValue (c.accepting c.ann).ctx c.ann π ∧
  ((¬ OneChoice π ∧ π = ρ) ∨ (OneChoice π ∧ MayRead' (c.widening c.ann) π ρ ∧
    CanValue (c.accepting c.ann).ctx c.ann ρ))

theorem Seeds.reaches (h : Seeds c π ρ) : Reaches (c.widening c.ann) π ρ := by
  rcases h.2.2 with ⟨_,rfl⟩ | ⟨_,r,_⟩
  · exact .here
  · exact .read .here r

theorem Seeds.ordinary (pending : MayBePresent (c.widening c.ann) π)
    (can : CanValue (c.accepting c.ann).ctx c.ann π) (plain : ¬ OneChoice π) :
    Seeds c π = Eq π := by
  funext ρ
  exact propext (by simp [Seeds,pending,can,plain])

theorem Seeds.selected :
    SelectedDemand c c.ann π k ↔ ∃ ρ, Seeds c π ρ ∧ SourceDemand c c.ann ρ k := by
  by_cases choice : OneChoice π
  · obtain ⟨Φ,d,test,body,ty,h⟩ := choice
    subst π
    have single : OneChoice ⟨Φ,.choose d [(test,body)] ty⟩ := ⟨_,_,_,_,_,rfl⟩
    rw [SelectedDemand.choice_seeds]
    simp only [Seeds,single,not_true_eq_false,false_and,false_or,true_and]
    exact ⟨fun ⟨h,c,_,r,v,s⟩ => ⟨_,⟨h,c,r,v⟩,s⟩,
      fun ⟨_,⟨h,c,r,v⟩,s⟩ => ⟨h,c,_,r,v,s⟩⟩
  · rw [SelectedDemand.ordinary (fun Φ d test body ty eq => choice ⟨Φ,d,test,body,ty,eq⟩)]
    constructor
    · rintro ⟨src,can⟩
      obtain ⟨Φ,l,h,rest⟩ := src
      exact ⟨_,⟨h.head,can,.inl ⟨choice,rfl⟩⟩,Φ,l,h,rest⟩
    · rintro ⟨_,⟨_,can,⟨_,rfl⟩ | ⟨h,_⟩⟩,src⟩
      · exact ⟨src,can⟩
      · exact absurd h choice

abbrev Visited (c : Ctx) (π : Place) :=
  FromRoots (c.widening c.ann) (Seeds c π) .Pending

theorem visited_pending (h : Visited c π ρ) : Pending (c.widening c.ann) π ρ := by
  obtain ⟨σ,⟨pending,_,same | arm⟩,path⟩ := h
  · exact same.2.symm ▸ path
  · exact Pending.cons pending arm.2.1 path

theorem selected_visited :
    SelectedDemand c c.ann π k ↔ ∃ Φ l, Visited c π ⟨Φ,.given l none⟩ ∧
      Φ.instance.argument l = none ∧ Key.Matches (Φ.keyOf l) k ∧ c.req k = none ∧ c.RowsSited k := by
  rw [Seeds.selected]
  constructor
  · rintro ⟨σ,s,Φ,l,h,rest⟩
    exact ⟨Φ,l,⟨σ,s,h⟩,rest⟩
  · rintro ⟨Φ,l,⟨σ,s,h⟩,rest⟩
    exact ⟨σ,s,Φ,l,h,rest⟩

end Lemma.Link.CloseLoop
