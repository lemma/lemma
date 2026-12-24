module
public import Proofs.Query.StableWidening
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
  MayBePresent (c.widening c.ann) π ∧ WideCan c c.ann π ∧
  ((¬ OneChoice π ∧ π = ρ) ∨ (OneChoice π ∧ MayRead' (c.widening c.ann) π ρ ∧
    WideCan c c.ann ρ))

theorem Seeds.reaches (h : Seeds c π ρ) : Reaches (c.widening c.ann) π ρ := by
  rcases h.2.2 with ⟨_,rfl⟩ | ⟨_,r,_⟩
  · exact .here
  · exact .read .here r

theorem Seeds.ordinary (pending : MayBePresent (c.widening c.ann) π)
    (can : WideCan c c.ann π) (plain : ¬ OneChoice π) :
    Seeds c π = Eq π := by
  funext ρ
  exact propext (by simp [Seeds,pending,can,plain])

theorem Seeds.selected :
    WideDemand c c.ann π k ↔ ∃ ρ, Seeds c π ρ ∧ SourceDemand c c.ann ρ k := by
  constructor
  · rintro ⟨source,can,select⟩
    obtain ⟨Φ,l,path,rest⟩ := source
    by_cases choice : OneChoice π
    · obtain ⟨ρ,read,viable,src⟩ := select choice
      exact ⟨ρ,⟨path.head,can,.inr ⟨choice,read,viable⟩⟩,src⟩
    · exact ⟨π,⟨path.head,can,.inl ⟨choice,rfl⟩⟩,Φ,l,path,rest⟩
  · rintro ⟨ρ,⟨pending,can,⟨plain,rfl⟩ | ⟨_,read,viable⟩⟩,src⟩
    · exact ⟨src,can,fun choice => (plain choice).elim⟩
    · refine ⟨?_,can,fun _ => ⟨ρ,read,viable,src⟩⟩
      obtain ⟨Φ,l,path,rest⟩ := src
      exact ⟨Φ,l,path.cons pending read,rest⟩

abbrev Visited (c : Ctx) (π : Place) :=
  FromRoots (c.widening c.ann) (Seeds c π) .Pending

theorem visited_pending (h : Visited c π ρ) : Pending (c.widening c.ann) π ρ := by
  obtain ⟨σ,⟨pending,_,same | arm⟩,path⟩ := h
  · exact same.2.symm ▸ path
  · exact Pending.cons pending arm.2.1 path

theorem selected_visited :
    WideDemand c c.ann π k ↔ ∃ Φ l, Visited c π ⟨Φ,.given l none⟩ ∧
      Φ.instance.argument l = none ∧ Key.Matches (Φ.keyOf l) k ∧ c.req k = none ∧ c.RowsSited k := by
  rw [Seeds.selected]
  constructor
  · rintro ⟨σ,s,Φ,l,h,rest⟩
    exact ⟨Φ,l,⟨σ,s,h⟩,rest⟩
  · rintro ⟨Φ,l,⟨σ,s,h⟩,rest⟩
    exact ⟨σ,s,Φ,l,h,rest⟩

end Lemma.Link.CloseLoop
