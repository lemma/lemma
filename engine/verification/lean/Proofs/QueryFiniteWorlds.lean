module
public import Proofs.QueryFiniteSkel
public import Proofs.QueryFiniteReads
public import Proofs.QueryFiniteChain
public import Proofs.QueryFinitePatternReach

/-! Assembled: in the world of the requests that widen an accepted request a place of an answer
reaches finitely many places, and each of them has finitely many instances, elements and lists; the
keys of the `given`s it reaches are finitely many; and the keys of the reach and of `known` of the
place through at most `N` rows are finitely many patterns of keys (`Key.Matches`). -/

@[expose] public section

namespace Lemma.Ir

open Classical QueryDepthW.Rank QueryFinitePattern

namespace QueryFinite

variable {c : Ctx} {A : Annotations} {es : List Entry} {e : Entry}

/-- Every good place of the world of the requests that widen `c` reads finitely many places and has
finitely many elements, instances and lists. -/
theorem finW_branch (hS : Setup c A) : finBranch (c.widening A) A :=
  have hC := fin_chains_widening hS
  have hb := fin_stepReads_widening hS hC
  fin_branch_of_parts (ranked_widening hS _) (fin_stepSkel_widening hS hb) hb
    (fin_supReads_widening hC)

theorem reach_finite (hS : Setup c A) (hT : TotalLaw c es) (he : e ∈ es) :
    {ρ | Reaches (c.widening A) e.place ρ}.Finite :=
  (fin_widening_of_branch hS hT he (finW_branch hS)).1

theorem inst_finite (hS : Setup c A) (hT : TotalLaw c es) (he : e ∈ es)
    {ρ : Place} : Reaches (c.widening A) e.place ρ → {j | MayOut (c.widening A) ρ (.val (.inst j))}.Finite :=
  (fin_widening_of_branch hS hT he (finW_branch hS)).2.1 ρ

theorem elem_finite (hS : Setup c A) (hT : TotalLaw c es) (he : e ∈ es)
    {ρ : Place} : Reaches (c.widening A) e.place ρ → {t | ElemFrom (c.widening A) ρ t}.Finite :=
  (fin_widening_of_branch hS hT he (finW_branch hS)).2.2.1 ρ

theorem list_finite (hS : Setup c A) (hT : TotalLaw c es) (he : e ∈ es)
    {ρ : Place} : Reaches (c.widening A) e.place ρ → {ts | MayOut (c.widening A) ρ (.val (.list ts))}.Finite :=
  (fin_widening_of_branch hS hT he (finW_branch hS)).2.2.2.1 ρ

theorem keys_finite (hS : Setup c A) (hT : TotalLaw c es) (he : e ∈ es) :
    {k | ∃ ρ Φ l fb, Reaches (c.widening A) e.place ρ ∧ ρ = ⟨Φ, .given l fb⟩ ∧ k = Φ.keyOf l}.Finite :=
  (fin_widening_of_branch hS hT he (finW_branch hS)).2.2.2.2

theorem reach_pattern (hS : Setup c A) (hT : TotalLaw c es) (he : e ∈ es) (N : Nat) :
    ∃ P : Finset Key, ∀ k, (Reach c A e.place k ∧ Key.rows k ≤ N) ↔ ∃ p ∈ P, Key.Matches p k :=
  fin_reach_pattern hS (reach_finite hS hT he) N

theorem known_pattern (hS : Setup c A) (hT : TotalLaw c es) (he : e ∈ es) (N : Nat) :
    ∃ P : Finset Key, ∀ k, (Known c A e.place k ∧ Key.rows k ≤ N) ↔ ∃ p ∈ P, Key.Matches p k :=
  fin_known_pattern hS (reach_finite hS hT he) N

end QueryFinite

end Lemma.Ir
