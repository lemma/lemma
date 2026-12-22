module
public import Specification.Ir.Family
public import Proofs.StructuralAnswers
public import Proofs.AnswerExtend

@[expose] public section

namespace Lemma.Ir

variable {c : Ctx} {base answer sweep total : List Entry} {j : Instance} {D : Definition}
    {π : Place}

/-- Reading a family member uses the selected instance with its original
arguments. Every member is already a place of the ordinary sweep. -/
theorem Selected.swept (selected : Selected c base j D) (member : FamilyPlace j D π) :
    Swept c (Memo.ofEntries base) π := by
  obtain ⟨p,root,chosen⟩ := selected.chosen
  obtain ⟨m,mem,rfl⟩ := member
  exact .inst (.root root) (.place (.root root) chosen) rfl selected.definition mem

theorem Selected.entry (selected : Selected c base j D) (law : SweepLaw c sweep)
    (member : FamilyPlace j D π) : HasEntry sweep π :=
  law.2.1 π (SweepLaw.transport (agree_answers selected.roots.1 law.1) law.1
    (fun p _ => law.2.1 p) (selected.swept member))

theorem FamilyLaw.in_sweep (family : FamilyLaw c base j D answer) (law : SweepLaw c sweep) :
    answer ⊆ sweep := by
  apply Execution.subset_of_coverage (R := fun p => c.RootPlace p ∨ FamilyPlace j D p)
    family.valid law.1 family.requested
  rintro p (root | member)
  · exact law.2.1 p (.root root)
  · exact family.toSelected.entry law member

theorem FamilyLaw.in_total (family : FamilyLaw c base j D answer) (law : TotalLaw c total)
    (setup : StructuralSetup c c.ann) : answer ⊆ total := by
  obtain ⟨_,swept⟩ := setup.sweep
  exact List.Subset.trans (family.in_sweep swept) (swept.in_total law)

theorem FamilyLaw.preserve (family : FamilyLaw c base j D answer) {o : Outcome}
    (read : Memo.ofEntries base π = some o) : Memo.ofEntries answer π = some o := by
  obtain ⟨later,eq⟩ := family.kept
  rw [← eq]
  exact ofEntries_append_some read

theorem FamilyLaw.placedIn (family : FamilyLaw c base j D answer) :
    ∀ i e, answer[i]? = some e → PlacedIn c answer e.place ∨ ReadLater answer i := by
  intro i e found
  rcases family.requested i e found with (root | member) | read
  · exact .inl (.root root)
  · obtain ⟨m,mem,here⟩ := member
    obtain ⟨p,root,chosen⟩ := family.chosen
    rw [here]
    exact .inl (.inst (.place (.root root) (family.preserve chosen)) rfl family.definition mem)
  · exact .inr read

end Lemma.Ir
