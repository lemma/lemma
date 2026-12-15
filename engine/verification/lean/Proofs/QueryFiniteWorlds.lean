module
public import Proofs.QueryFiniteSkel
public import Proofs.QueryFiniteReads
public import Proofs.QueryFiniteChain
public import Proofs.QueryFinitePatternReach

/-! Part Fin, assembled: in the world of the requests that widen an accepted request, and in the
world of the requests that a plan may accept, a place of an answer reaches finitely many places,
and each of them has finitely many instances, elements and lists; the keys of the `given`s it
reaches are finitely many; and the reach and `known` of the place are finitely many patterns of
keys (`Key.Matches`). -/

@[expose] public section

namespace Lemma.Ir

open Classical QueryDepthW.Rank QueryFinitePattern

namespace QueryFinite

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}

/-- Every good place of the world of the requests that widen `c` reads finitely many places and has
finitely many elements, instances and lists. -/
theorem finW_branch (hS : Setup c A L) : finBranch (c.widening A L) A :=
  have hC := fin_chains_widening hS
  have hb := fin_stepReads_widening hS hC
  fin_branch_of_parts (ranked_widening hS _) (fin_stepSkel_widening hS hb) hb
    (fin_supReads_widening hC)

/-- The same for the world of the requests that a plan may accept. -/
theorem finW_branchA (hS : Setup c A L) : finBranch (c.accepting A L) A :=
  have hC := fin_chains_accepting hS
  have hb := fin_stepReads_accepting hS hC
  fin_branch_of_parts (ranked_accepting hS _) (fin_stepSkel_accepting hS hb) hb
    (fin_supReads_accepting hC)


theorem reach_finite (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) :
    {ρ | Reaches (c.widening A L) e.place ρ}.Finite :=
  (fin_widening_of_branch hS hT he (finW_branch hS)).1

theorem inst_finite (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {ρ : Place} : Reaches (c.widening A L) e.place ρ → {j | MayOut (c.widening A L) ρ (.val (.inst j))}.Finite :=
  (fin_widening_of_branch hS hT he (finW_branch hS)).2.1 ρ

theorem elem_finite (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {ρ : Place} : Reaches (c.widening A L) e.place ρ → {t | ElemFrom (c.widening A L) ρ t}.Finite :=
  (fin_widening_of_branch hS hT he (finW_branch hS)).2.2.1 ρ

theorem list_finite (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {ρ : Place} : Reaches (c.widening A L) e.place ρ → {ts | MayOut (c.widening A L) ρ (.val (.list ts))}.Finite :=
  (fin_widening_of_branch hS hT he (finW_branch hS)).2.2.2.1 ρ

theorem keys_finite (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) :
    {k | ∃ ρ Φ l fb, Reaches (c.widening A L) e.place ρ ∧ ρ = ⟨Φ, .given l fb⟩ ∧ k = Φ.keyOf l}.Finite :=
  (fin_widening_of_branch hS hT he (finW_branch hS)).2.2.2.2

theorem reach_finiteA (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) :
    {ρ | Reaches (c.accepting A L) e.place ρ}.Finite :=
  (fin_accepting_of_branch hS hT he (finW_branchA hS)).1

theorem inst_finiteA (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {ρ : Place} : Reaches (c.accepting A L) e.place ρ → {j | MayOut (c.accepting A L) ρ (.val (.inst j))}.Finite :=
  (fin_accepting_of_branch hS hT he (finW_branchA hS)).2.1 ρ

theorem elem_finiteA (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {ρ : Place} : Reaches (c.accepting A L) e.place ρ → {t | ElemFrom (c.accepting A L) ρ t}.Finite :=
  (fin_accepting_of_branch hS hT he (finW_branchA hS)).2.2.1 ρ

theorem list_finiteA (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {ρ : Place} : Reaches (c.accepting A L) e.place ρ → {ts | MayOut (c.accepting A L) ρ (.val (.list ts))}.Finite :=
  (fin_accepting_of_branch hS hT he (finW_branchA hS)).2.2.2.1 ρ

theorem keys_finiteA (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) :
    {k | ∃ ρ Φ l fb, Reaches (c.accepting A L) e.place ρ ∧ ρ = ⟨Φ, .given l fb⟩ ∧ k = Φ.keyOf l}.Finite :=
  (fin_accepting_of_branch hS hT he (finW_branchA hS)).2.2.2.2

theorem reach_pattern (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) :
    ∃ P : Finset Key, ∀ k, Reach c A L e.place k ↔ ∃ p ∈ P, Key.Matches p k :=
  fin_reach_pattern hS (reach_finite hS hT he)

theorem known_pattern (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) :
    ∃ P : Finset Key, ∀ k, Known c A L e.place k ↔ ∃ p ∈ P, Key.Matches p k :=
  fin_known_pattern hS (reach_finite hS hT he)

end QueryFinite

end Lemma.Ir
