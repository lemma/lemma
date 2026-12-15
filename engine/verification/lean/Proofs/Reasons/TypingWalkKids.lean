module
public import Proofs.Reasons.TypingSpecs
public import Proofs.Reports.ScopeWalk
public import Proofs.Reports.FailsComplete
public import Proofs.Reports.ReportsCompleteOf
public import Proofs.Plan.TypingFormsParts

/-! The children of an item of the walk of `no_type_paths`: what a child is, the indices increase, and
the evidence of the children is smaller than that of the item. -/

@[expose] public section

open Lemma.Ir

namespace Lemma.Link

open Classical

theorem typeStep_iff (P : Program) (Γ : Scope) (e : Expr) (i : Nat) (Γ' : Scope) (p : Expr) :
    P.TypeStep Γ e i Γ' p ↔ e.parts[i]? = some p ∧ childScope P Γ e i = some Γ' := by
  unfold Program.TypeStep childScope
  refine and_congr_right fun _ => ?_
  rcases hb : e.bodyOp? with _ | ⟨l, b⟩
  · simp only [Option.some.injEq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  · by_cases hi : i = 1
    · simp only [hi, ite_true]
      constructor
      · rintro ⟨E, hE, rfl⟩
        have hex : ∃ E, Typed.LeastElem P Γ l E := ⟨E, hE⟩
        simp only [hex, ↓reduceDIte]
        rw [Typed.leastElem_unique hex.choose_spec hE]
      · intro h
        by_cases hex : ∃ E, Typed.LeastElem P Γ l E
        · simp only [hex, ↓reduceDIte] at h
          exact ⟨hex.choose, hex.choose_spec, (Option.some.inj h).symm⟩
        · simp only [hex, ↓reduceDIte] at h
          cases h
    · simp only [hi, ite_false, Option.some.injEq]
      exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem kids_mem (P : Program) (it : TItem) (i : Nat) (k : TItem) :
    (i, k) ∈ it.kids P ↔ ∃ p a' Γ', it.e.parts[i]? = some p ∧ it.a.parts[i]? = some a' ∧
      childScope P it.Γ it.e i = some Γ' ∧ ¬ Typed.Has P Γ' p ∧
      k = ⟨p, a', Γ', it.alive⟩ := by
  unfold TItem.kids
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨j, hj, h⟩
    cases h1 : it.e.parts[j]? with
    | none => simp [h1] at h
    | some p =>
      cases h2 : it.a.parts[j]? with
      | none => simp [h1, h2] at h
      | some a' =>
        cases h3 : childScope P it.Γ it.e j with
        | none => simp [h1, h2, h3] at h
        | some Γ' =>
          simp only [h1, h2, h3] at h
          by_cases hh : Typed.Has P Γ' p
          · simp [hh] at h
          · simp only [hh, ite_false, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨p, a', Γ', h1, h2, h3, hh, rfl⟩
  · rintro ⟨p, a', Γ', h1, h2, h3, hh, rfl⟩
    refine ⟨i, (List.getElem?_eq_some_iff.mp h1).1, ?_⟩
    simp [h1, h2, h3, hh]

/-- The child at the index `i`, if the part has no type. -/
noncomputable def kidAt (P : Program) (it : TItem) (i : Nat) : Option (Nat × TItem) :=
  match it.e.parts[i]?, it.a.parts[i]?, childScope P it.Γ it.e i with
  | some p, some a', some Γ' =>
    if Typed.Has P Γ' p then none else some (i, ⟨p, a', Γ', it.alive⟩)
  | _, _, _ => none

theorem kids_eq (P : Program) (it : TItem) :
    it.kids P = (List.range it.e.parts.length).filterMap (kidAt P it) := rfl

theorem kidAt_fst {P : Program} {it : TItem} {i : Nat} {x : Nat × TItem}
    (h : kidAt P it i = some x) : x.1 = i := by
  unfold kidAt at h
  split at h <;> try (cases h)
  split at h
  · cases h
  · cases h; rfl

theorem kidAt_size {P : Program} {it : TItem} {i : Nat} {x : Nat × TItem}
    (h : kidAt P it i = some x) : ∃ a', it.a.parts[i]? = some a' ∧ x.2.a.size = a'.size := by
  unfold kidAt at h
  split at h <;> try (cases h)
  rename_i p a' Γ' h1 h2 h3
  split at h
  · cases h
  · cases h; exact ⟨a', h2, rfl⟩

theorem kids_sorted (P : Program) (it : TItem) : ((it.kids P).map (·.1)).Pairwise (· < ·) := by
  have hsub : ∀ (l : List Nat), (((l.filterMap (kidAt P it)).map (·.1))).Sublist l := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.filterMap_cons]
      cases hk : kidAt P it i with
      | none => exact ih.cons _
      | some x =>
        simp only [List.map_cons]
        have := kidAt_fst hk
        rw [this]
        exact ih.cons_cons _
  rw [kids_eq]
  exact List.pairwise_lt_range.sublist (hsub _)

/-- The evidence of the children of an item is that of its parts, so smaller. -/
theorem kids_size (P : Program) (it : TItem) :
    (((it.kids P).map fun k => k.2.a.size).sum) + 1 ≤ it.a.size := by
  have key : ∀ n, ((((List.range n).filterMap (kidAt P it)).map fun k => k.2.a.size)).sum ≤
      ((it.a.parts.take n).map Ann.size).sum := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.filterMap_append, List.map_append, List.sum_append]
      have hmono := Lemma.Ir.Typing.sumTake_mono it.a.parts (Nat.le_add_right n 1)
      cases hk : kidAt P it n with
      | none =>
        have : List.filterMap (kidAt P it) [n] = [] := by simp [hk]
        rw [this]
        simp only [List.map_nil, List.sum_nil]
        omega
      | some x =>
        obtain ⟨a', h2, hx⟩ := kidAt_size hk
        have hn : n < it.a.parts.length := (List.getElem?_eq_some_iff.mp h2).1
        have hs := Lemma.Ir.Typing.sumTake_succ Ann.size it.a.parts n hn
        have hg : it.a.parts[n] = a' := (List.getElem?_eq_some_iff.mp h2).2
        have : List.filterMap (kidAt P it) [n] = [x] := by simp [hk]
        rw [this]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hx]
        rw [hs, hg]
        omega
  have h := key it.e.parts.length
  have hall : ((it.a.parts.take it.e.parts.length).map Ann.size).sum ≤
      (it.a.parts.map Ann.size).sum := by
    have := congrArg (fun l => (l.map Ann.size).sum)
      (List.take_append_drop it.e.parts.length it.a.parts)
    simp only [List.map_append, List.sum_append] at this
    omega
  have hs := Lemma.Ir.Typing.Ann.size_eq it.a
  rw [kids_eq]
  omega

end Lemma.Link
