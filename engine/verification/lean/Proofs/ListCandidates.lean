module
public import Proofs.ListFallback
public import Proofs.Reports.ReportsCompleteHolds

/-! A list without a fallback is valid precisely when no request can supply it. -/

@[expose] public section

namespace Lemma.Ir

theorem listsNeverMissing_iff_candidates {P : Program} {A : Annotations} (typed : WellTyped P A) :
    ListsNeverMissing P A ↔ ∀ d D, P.definitions[d]? = some D →
      ∀ m ∈ D.members, m.MissingList → ¬P.InputMember A d m.label := by
  rw [listsNeverMissing_iff]
  constructor
  · rintro lists d D hd m mem ⟨⟨e,ht⟩,⟨l,hg⟩,sup⟩ accessible
    have hm := Definition.member_of_nodup (typed.2.2 d D hd).1.1 mem
    obtain ⟨x,hx⟩ := lists d D hd _ m hm accessible (by rw [hg]; trivial) sup e ht
    rw [hg] at hx
    cases hx
  · intro checked d D hd l m hm accessible given sup e ht
    obtain ⟨mem,lab⟩ := member_mem_label hm
    cases hg : m.expr with
    | given key fb =>
      have label := (typed.2.2 d D hd).2.1 m mem |>.2.2.2.2.2.1 key fb hg
      cases fb with
      | none => exact (checked d D hd m mem ⟨⟨e,ht⟩,⟨key,hg⟩,sup⟩ (lab.symm ▸ accessible)).elim
      | some x => exact ⟨x,by rw [label,lab]⟩
    | _ => simp [hg,Expr.IsGiven] at given

/-- The label `l` is of the first member of the definition `d`, in the order of its members, that
is a missing list and is free. -/
def FirstAt (P : Program) (d : Nat) (free : Nat → Prop) (l : Nat) : Prop :=
  ∃ D i m, P.definitions[d]? = some D ∧ D.members[i]? = some m ∧ m.label = l ∧ m.MissingList ∧
    free l ∧ ∀ m' ∈ D.members.take i, m'.MissingList → ¬ free m'.label

/-- The first missing list of a definition is a missing list of it. -/
theorem FirstAt.missing {P : Program} {d : Nat} {free : Nat → Prop} {l : Nat}
    (h : FirstAt P d free l) : MissingAt P d free l := by
  obtain ⟨D, i, m, hd, hm, lab, missing, yes, -⟩ := h
  exact ⟨D, hd, m, List.mem_of_getElem? hm, missing, lab, yes⟩

end Lemma.Ir
