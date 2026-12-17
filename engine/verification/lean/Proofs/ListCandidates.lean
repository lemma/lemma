module
public import Proofs.ListFallback
public import Proofs.Reports.ReportsCompleteHolds

/-! A list without a fallback is valid precisely when no request can supply it. -/

@[expose] public section

namespace Lemma.Ir

def MemberDecl.MissingList (m : MemberDecl) : Prop :=
  (∃ e, m.ty = .list e) ∧ (∃ l, m.expr = .given l none) ∧ m.ty.Suppliable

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
    obtain ⟨mem,lab⟩ := Definition.member_mem hm
    cases hg : m.expr with
    | given key fb =>
      have label := (typed.2.2 d D hd).2.1 m mem |>.2.2.2.2.2.1 key fb hg
      cases fb with
      | none => exact (checked d D hd m mem ⟨⟨e,ht⟩,⟨key,hg⟩,sup⟩ (lab.symm ▸ accessible)).elim
      | some x => exact ⟨x,by rw [label,lab]⟩
    | _ => simp [hg,Expr.IsGiven] at given

def MissingAt (P : Program) (d : Nat) (free : Nat → Prop) (l : Nat) : Prop :=
  ∃ D, P.definitions[d]? = some D ∧ ∃ m ∈ D.members, m.MissingList ∧ m.label = l ∧ free l

end Lemma.Ir
