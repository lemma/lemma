module
public import Proofs.Plan.Pl2Base
public import Proofs.Plan.OccAnn

/-! `acyclic` of `core/src/plan/scope.rs`: the lists of successors and the marks that it starts
from. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

/-- The definitions that the applications of `apps` of the definition `d` apply, among the first `n`
definitions, in order. -/
def acSucc (apps : List plan.occurrences.Application) (n d : Nat) : List Nat :=
  (apps.filter fun a => decide (a.definition.val = d ∧ a.applied.val < n)).map (·.applied.val)

theorem acSucc_snoc (apps : List plan.occurrences.Application) (n d : Nat)
    (a : plan.occurrences.Application) :
    acSucc (apps ++ [a]) n d =
      acSucc apps n d ++ (if a.definition.val = d ∧ a.applied.val < n then [a.applied.val] else []) := by
  unfold acSucc
  rw [List.filter_append, List.map_append]
  congr 1
  by_cases h : a.definition.val = d ∧ a.applied.val < n <;> simp [h]

/-- The vector of successors of every definition: the first `n` are the successors, and are
vectors that stand for the lists. -/
def AcSuccRep (n : Nat) (S : Nat → List Nat) (succ : alloc.vec.Vec (alloc.vec.Vec Usize)) : Prop :=
  succ.val.length = n ∧ ∀ d, d < n → ∃ w, succ.val[d]? = some w ∧ w.val.map (·.val) = S d

theorem ac_loop0 (n : Usize) (succ : alloc.vec.Vec (alloc.vec.Vec Usize)) (d : Usize)
    (hd : d.val ≤ n.val) (hl : succ.val.length = d.val)
    (he : ∀ w ∈ succ.val, w.val = []) :
    plan.scope.acyclic_loop0 n succ d ⦃ r => r.val.length = n.val ∧ ∀ w ∈ r.val, w.val = [] ⦄ := by
  unfold plan.scope.acyclic_loop0
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec Usize) × Usize) =>
      n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ q.1.val.length = q.2.val ∧ ∀ w ∈ q.1.val, w.val = [])
  · rintro ⟨o, j⟩ ⟨hj, hl', he'⟩
    simp only at hj hl' he' ⊢
    unfold plan.scope.acyclic_loop0.body
    by_cases hlt : j < n
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < n.val := by scalar_tac
      have hcap : o.val.length < Usize.max := by have := n.hBounds; scalar_tac
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, by simp [ho1]; omega, ?_, by omega⟩
      intro w hw
      rw [ho1] at hw
      rcases List.mem_append.mp hw with hw | hw
      · exact he' w hw
      · simp at hw; subst hw; simp [alloc.vec.Vec.new]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : ¬ j.val < n.val := by scalar_tac
      exact ⟨by omega, he'⟩
  · exact ⟨hd, hl, he⟩

theorem ac_length_acSucc_le (apps : List plan.occurrences.Application) (n d : Nat) :
    (acSucc apps n d).length ≤ apps.length := by
  unfold acSucc
  simpa using List.length_filter_le _ _

theorem ac_loop1 (apps : Slice plan.occurrences.Application) (n : Usize)
    (hdef : ∀ a ∈ apps.val, a.definition.val < n.val) (succ : alloc.vec.Vec (alloc.vec.Vec Usize))
    (i : Usize) (hi : i.val ≤ apps.val.length)
    (hS : AcSuccRep n.val (acSucc (apps.val.take i.val) n.val) succ) :
    plan.scope.acyclic_loop1 apps n succ i ⦃ r => AcSuccRep n.val (acSucc apps.val n.val) r ⦄ := by
  unfold plan.scope.acyclic_loop1
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec Usize) × Usize) =>
      apps.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ apps.val.length ∧
      AcSuccRep n.val (acSucc (apps.val.take q.2.val) n.val) q.1)
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    simp only at hj ho ⊢
    unfold plan.scope.acyclic_loop1.body
    by_cases hlt : j.val < apps.val.length
    · have hlt' : j < Slice.len apps := (slice_len_lt apps j).mpr hlt
      simp only [hlt', ↓reduceIte]
      obtain ⟨a, ha⟩ : ∃ a, apps.val[j.val]? = some a := ⟨_, List.getElem?_eq_getElem hlt⟩
      rw [slice_at j ha]
      simp only [bind_ok]
      have hamem : a ∈ apps.val := List.mem_of_getElem? ha
      have hd := hdef a hamem
      have htake : apps.val.take (j.val + 1) = apps.val.take j.val ++ [a] := by
        rw [List.take_add_one, ha]; rfl
      obtain ⟨hol, hos⟩ := ho
      by_cases hap : a.applied < n
      · simp only [hap, ↓reduceIte]
        obtain ⟨w, hw, hwv⟩ := hos a.definition.val hd
        rw [alloc.vec.Vec.index_mut_slice_index, vec_idx_mut a.definition hw]
        simp only [bind_ok]
        have hwl : w.val.length < Usize.max := by
          have h1 := ac_length_acSucc_le (apps.val.take j.val) n.val a.definition.val
          have h2 : w.val.length = (acSucc (apps.val.take j.val) n.val a.definition.val).length := by
            rw [← hwv]; simp
          have h3 : (apps.val.take j.val).length ≤ j.val := by simp
          have h4 := apps.property
          omega
        step as ⟨w1, hw1⟩
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ⟨?_, ?_⟩, by omega⟩
        · simp [hol]
        · intro d hdn
          rw [hj1, htake, acSucc_snoc]
          by_cases hdd : d = a.definition.val
          · subst hdd
            refine ⟨w1, ?_, ?_⟩
            · simp only [alloc.vec.Vec.set_val_eq]
              rw [List.getElem?_set_self]
              rw [hol]; exact hd
            · have hap' : a.applied.val < n.val := by scalar_tac
              simp [hw1, hwv, hap']
          · obtain ⟨w', hw', hw'v⟩ := hos d hdn
            refine ⟨w', ?_, ?_⟩
            · simp only [alloc.vec.Vec.set_val_eq]
              rw [List.getElem?_set_ne (by omega)]
              exact hw'
            · rw [hw'v]
              have : ¬ (a.definition.val = d ∧ a.applied.val < n.val) := fun h => hdd h.1.symm
              simp [this]
      · simp only [hap, ↓reduceIte]
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ⟨hol, ?_⟩, by omega⟩
        intro d hdn
        obtain ⟨w', hw', hw'v⟩ := hos d hdn
        refine ⟨w', hw', ?_⟩
        rw [hj1, htake, acSucc_snoc, hw'v]
        have : ¬ (a.definition.val = d ∧ a.applied.val < n.val) := fun h => hap (by scalar_tac)
        simp [this]
    · have hlt' : ¬ j < Slice.len apps := fun h => hlt ((slice_len_lt apps j).mp h)
      simp only [hlt', ↓reduceIte, spec_ok]
      have : j.val = apps.val.length := by omega
      rw [this, List.take_length] at ho
      exact ho
  · refine ⟨hi, hS⟩

theorem ac_seen_loop (n : Usize) (seen : alloc.vec.Vec Bool) (d : Usize) (hd : d.val ≤ n.val)
    (hs : seen.val = List.replicate d.val false) :
    plan.scope.acyclic_loop2_loop0 n seen d ⦃ r => r.val = List.replicate n.val false ⦄ := by
  unfold plan.scope.acyclic_loop2_loop0
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec Bool × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ q.1.val = List.replicate q.2.val false)
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    simp only at hj ho ⊢
    unfold plan.scope.acyclic_loop2_loop0.body
    by_cases hlt : j < n
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < n.val := by scalar_tac
      have hcap : o.val.length < Usize.max := by
        have := n.hBounds
        have : o.val.length = j.val := by rw [ho]; simp
        scalar_tac
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho1, ho, hj1, List.replicate_succ']
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : j.val = n.val := by scalar_tac
      rw [ho, this]
  · exact ⟨hd, hs⟩

end Lemma.Link
