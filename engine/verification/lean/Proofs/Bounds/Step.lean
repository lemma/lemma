module

public import Proofs.Bounds.Retry
public import Proofs.QueryLateWhole

/-! A keyed lookup contributes only matching instances to the cost of the
rules reading it, including when a key is still missing. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Ir Lemma.Ir.RecordJoin Lemma.Link.QueryTable Lemma.Link.QueryLists
open Lemma.Ir.AbsStep Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Decide
open Classical

variable {w : World} {A : Annotations} {S : Start} {Φ : Ir.Frame} {tb : Expr} {ks : List Expr}
    {π : Place} {rows : List (Instance × List Value)} {R : Place → ARec}
    {C : Caps} {e P N : Nat}

private theorem lookup_instance_step {i : Instance}
    (pin : ∀ o, MayOut w ⟨Φ, tb⟩ o ↔ o = .val (.keyed rows))
    (h : MayOut w ⟨Φ, .lookup tb ks⟩ (.val (.inst i))) :
    StepOut w.whole ⟨Φ, .lookup tb ks⟩ (.val (.inst i)) := by
  cases (Late.mayOut_whole w).mpr h with
  | step h hr => exact ⟨_,_,h,hr⟩
  | free _ _ hv | split _ _ _ hv | unknown _ hv | changing _ _ hv =>
    exact absurd (hv _ rfl) (inst_not_rigid i)
  | pick hx h₁ hp _ _ | pickFree hx h₁ hp _ =>
    cases hx
    cases (pin _).mp ((Late.mayOut_whole w).mp h₁)
    simp [Outcome.HasPresent, Outcome.sources] at hp

/-- Count a repeated matching instance once. Outcomes added by unrestricted
scalar propagation cannot add an instance to a lookup. -/
theorem lookup_instance_cap
    (pin : ∀ o, MayOut w ⟨Φ, tb⟩ o ↔ o = .val (.keyed rows))
    (distinct : Distinct rows)
    (keys : ∀ x ∈ (lookupKeys ks).1, Late.ARec.Rep w.whole ⟨Φ, x⟩ (R ⟨Φ, x⟩)) :
    {i | MayOut w ⟨Φ,.lookup tb ks⟩ (.val (.inst i)) ∧ MadeI w A S i}.ncard ≤
      lookupCount ((lookupKeys ks).1.map fun x => (R ⟨Φ,x⟩).rep) (lookupKeys ks).2 [rows] := by
  have hpin := fun o => (Late.mayOut_whole w).trans (pin o)
  rw [lookupCount_step (Φ := Φ) (tb := tb) (ks := ks) (fun h => h.1) hpin distinct keys]
  refine Set.ncard_le_ncard (fun i h => lookup_instance_step pin h.1) ?_
  refine (Finset.finite_toSet (rows.map Prod.fst).toFinset).subset ?_
  intro i hi
  obtain ⟨rs,j,table,eq,mem⟩ := lookup_val_row hi
  cases (hpin _).mp table
  cases eq
  obtain ⟨r,hr,he⟩ := List.mem_map.mp mem
  rw [Finset.mem_coe,List.mem_toFinset]
  exact List.mem_map.mpr ⟨r,hr,by simpa using he⟩

theorem askedInstances_lookup {n : Nat}
    (pin : ∀ o, MayOut w ⟨Φ, tb⟩ o ↔ o = .val (.keyed rows))
    (distinct : Distinct rows)
    (keys : ∀ x ∈ (lookupKeys ks).1, Late.ARec.Rep w.whole ⟨Φ, x⟩ (R ⟨Φ, x⟩))
    (other : ∀ ρ ∈ w.asked A S π, ρ ≠ ⟨Φ,.lookup tb ks⟩ →
      {i | MayOut w ρ (.val (.inst i)) ∧ MadeI w A S i}.ncard ≤ n) :
    askedInstances w A S π ≤ max n
      (lookupCount ((lookupKeys ks).1.map fun x => (R ⟨Φ,x⟩).rep) (lookupKeys ks).2 [rows]) := by
  apply csSup_le ⟨0,Set.mem_insert _ _⟩
  rintro k (rfl | ⟨ρ,hρ,rfl⟩)
  · exact Nat.zero_le _
  by_cases h : ρ = ⟨Φ,.lookup tb ks⟩
  · subst ρ
    exact le_max_of_le_right (lookup_instance_cap pin distinct keys)
  · exact le_max_of_le_left (other ρ hρ h)

/-- Price a rule whose other operands have at most `n` possible instances.
A scalar sibling needs no allowance at all, regardless of the table size. -/
theorem retryLen_lookup {n : Nat}
    (pin : ∀ o, MayOut w ⟨Φ, tb⟩ o ↔ o = .val (.keyed rows))
    (distinct : Distinct rows)
    (keys : ∀ x ∈ (lookupKeys ks).1, Late.ARec.Rep w.whole ⟨Φ, x⟩ (R ⟨Φ, x⟩))
    (other : ∀ ρ ∈ w.asked A S π, ρ ≠ ⟨Φ,.lookup tb ks⟩ →
      {i | MayOut w ρ (.val (.inst i)) ∧ MadeI w A S i}.ncard ≤ n) :
    retryLen w A S C e P N π ≤ runLen { C with
      insts := max n
        (lookupCount ((lookupKeys ks).1.map fun x => (R ⟨Φ,x⟩).rep) (lookupKeys ks).2 [rows]) } e P N := by
  have bound := askedInstances_lookup pin distinct keys other
  unfold retryLen runLen
  have le := astepLen_instances C e P N bound
  dsimp only
  exact Nat.add_le_add_right (Nat.add_le_add le (Nat.add_le_add_left bound _)) _

end Lemma.Size
