module
public import Proofs.Query.StableWideBudget

/-! The widening viability problem needs one bit per dependency. A pass
can retain every previous bit and mark a place when its rule no longer
requires every key. Every nonterminal pass adds at least one mark. -/

@[expose] public section
namespace Lemma.Ir.RequiredRule
open Classical

/-- Encode a Boolean mark with the two key-set states of the viability pass. -/
noncomputable def markState (marks : Set Place) (p : Place) : Set Key :=
  if p ∈ marks then ∅ else Set.univ

theorem markState_finite {marks : Set Place} {p : Place} :
    (markState marks p).Finite ↔ p ∈ marks := by
  by_cases h : p ∈ marks <;> simp [markState,h]
  exact Set.infinite_univ

/-- The rule uses the same operand order as the key solver and retains
no individual key in the stored state. -/
noncomputable def markPass (c : Ctx) (R : Place → Instance → Prop) (F : Set Place)
    (marks : Set Place) : Set Place :=
  marks ∪ {p | p ∈ F ∧ rule c R (markState marks) p ≠ Set.univ}

variable {c : Ctx} {R : Place → Instance → Prop} {F : Set Place} {π : Place}

theorem markPass_exact (finite : F.Finite)
    (closed : ∀ {p q}, p ∈ F → Needs c R p q → q ∈ F)
    (entry : π ∈ F) {limit : Nat} (room : F.ncard ≤ limit) :
    π ∈ (markPass c R F)^[limit] ∅ ↔ CanValueFor c R π := by
  let marks := fun n : Nat => (markPass c R F)^[n] ∅
  have step (n : Nat) : marks (n+1) = markPass c R F (marks n) :=
    Function.iterate_succ_apply' _ _ _
  have sub (n : Nat) : marks n ⊆ F := by
    induction n with
    | zero => exact Set.empty_subset _
    | succ n ih =>
      rw [step]
      rintro p (old | ⟨inside,_⟩)
      · exact ih old
      · exact inside
  have mono (n : Nat) : marks n ⊆ marks (n+1) := by
    rw [step]; exact Set.subset_union_left
  constructor
  · have sound (n : Nat) : ∀ p ∈ marks n, CanValueFor c R p := by
      induction n with
      | zero => exact fun _ h => (Set.notMem_empty _ h).elim
      | succ n ih =>
        rw [step]
        rintro p (old | ⟨_,ready⟩)
        · exact ih _ old
        · exact can_of_rule (fun q flag => ih q (by
            by_contra absent
            exact flag (by simp [markState,absent]))) ready
    exact sound limit π
  · intro can
    have grow (n : Nat) (missing : π ∉ marks n) : (marks n).ncard < (marks (n+1)).ncard := by
      refine Set.ncard_lt_ncard ⟨mono n,?_⟩ (finite.subset (sub _))
      intro stuck
      have stable : FiniteClosed c R (· ∈ F) (markState (marks n)) := by
        refine ⟨closed,?_⟩
        intro p inside ready
        apply markState_finite.mpr
        apply stuck
        rw [step]
        exact .inr ⟨inside,finite_ne ready⟩
      exact missing (markState_finite.mp (stable.finite can entry))
    have progress (n : Nat) (missing : π ∉ marks n) : n < (marks (n+1)).ncard := by
      induction n with
      | zero => exact lt_of_le_of_lt (Nat.zero_le _) (grow _ missing)
      | succ n ih =>
        exact lt_of_le_of_lt (ih (fun h => missing (mono n h))) (grow _ missing)
    by_contra absent
    exact Nat.not_lt_of_ge ((Set.ncard_le_ncard (sub (limit+1)) finite).trans room)
      (progress limit absent)

end Lemma.Ir.RequiredRule

namespace Lemma.Ir.WideCan
open RequiredRule

theorem exact_at_budget {c : Ctx} {es : List Entry} {π ρ : Place}
    (setup : Setup c c.ann) (law : TotalLaw c es) (entry : HasEntry es π)
    (path : Relation.ReflTransGen (Needs c (WideReceiver c c.ann)) π ρ) :
    let deps := {p | Relation.ReflTransGen (Needs c (WideReceiver c c.ann)) π p}
    let P := (c.widening c.ann).places c.ann π.frame.start
    ρ ∈ (markPass c (WideReceiver c c.ann) deps)^[P] ∅ ↔ WideCan c c.ann ρ := by
  obtain ⟨fin,bound⟩ := dependency_count setup law entry
  exact markPass_exact fin (fun h edge => Relation.ReflTransGen.tail h edge) path bound

end Lemma.Ir.WideCan
