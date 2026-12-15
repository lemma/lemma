module
public import Proofs.Plan.TypingMachineCount

/-! The positions of a tree of evidence are numbered below its size (the pre order index). -/

@[expose] public section

namespace Lemma.Ir.Typing

open Lemma.Ir

theorem Ann.size_node (r l n t : Nat) (ps : List Ann) :
    Ann.size (.node r l n t ps) = 1 + (ps.map Ann.size).sum := by
  rw [Ann.size]
  simp

theorem Ann.size_eq (a : Ann) : a.size = 1 + (a.parts.map Ann.size).sum := by
  cases a with
  | node r l n t ps => exact Ann.size_node r l n t ps

theorem Ann.size_pos (a : Ann) : 1 ≤ a.size := by
  cases a with
  | node r l n t ps => rw [Ann.size_node]; omega

theorem parts_length_lt (a : Ann) : a.parts.length < a.size := by
  have h : ∀ l : List Ann, l.length ≤ (l.map Ann.size).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      have := Ann.size_pos x
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  rw [Ann.size_eq a]
  have := h a.parts
  omega

/-- The tree of evidence at a position. -/
def annAt : Ann → List Nat → Option Ann
  | a, [] => some a
  | a, j :: p => (a.parts[j]?).bind fun c => annAt c p

/-- The index of a position in the pre order of the tree. -/
def idx : Ann → List Nat → Nat
  | _, [] => 0
  | a, j :: q => 1 + ((a.parts.take j).map Ann.size).sum +
      (match a.parts[j]? with
        | some c => idx c q
        | none => 0)

theorem sumTake_succ (f : Ann → Nat) (l : List Ann) (j : Nat) (h : j < l.length) :
    ((l.take (j + 1)).map f).sum = ((l.take j).map f).sum + f l[j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, Nat.add_zero]

theorem sumTake_mono (l : List Ann) {j j' : Nat} (h : j ≤ j') :
    ((l.take j).map Ann.size).sum ≤ ((l.take j').map Ann.size).sum := by
  induction j', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    by_cases hl : n < l.length
    · rw [sumTake_succ _ l n hl]; omega
    · rw [List.take_of_length_le (by omega : l.length ≤ n + 1),
        List.take_of_length_le (by omega : l.length ≤ n)] at *
      omega

theorem sum_split (l : List Ann) (j : Nat) (h : j < l.length) :
    (l.map Ann.size).sum = ((l.take j).map Ann.size).sum + l[j].size +
      ((l.drop (j + 1)).map Ann.size).sum := by
  have h1 : (l.map Ann.size).sum = ((l.take j).map Ann.size).sum + ((l.drop j).map Ann.size).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  rw [h1, List.drop_eq_getElem_cons h]
  simp only [List.map_cons, List.sum_cons]
  omega

theorem idx_bound : ∀ (p : List Nat) (a a' : Ann), annAt a p = some a' → idx a p + a'.size ≤ a.size := by
  intro p
  induction p with
  | nil => intro a a' h; simp [annAt] at h; subst h; simp [idx]
  | cons j q ih =>
    intro a a' h
    simp only [annAt] at h
    cases hc : a.parts[j]? with
    | none => rw [hc] at h; simp at h
    | some c =>
      rw [hc] at h
      simp only [Option.bind_some] at h
      have hj : j < a.parts.length := (List.getElem?_eq_some_iff.mp hc).1
      have hcj : a.parts[j] = c := (List.getElem?_eq_some_iff.mp hc).2
      have := ih c a' h
      have hs := sum_split a.parts j hj
      rw [Ann.size_eq a, hs, hcj]
      simp only [idx, hc]
      omega

theorem idx_inj : ∀ (p : List Nat) (a : Ann) (q : List Nat) (a1 a2 : Ann), annAt a p = some a1 →
    annAt a q = some a2 → idx a p = idx a q → p = q := by
  intro p
  induction p with
  | nil =>
    intro a q a1 a2 h1 h2 he
    cases q with
    | nil => rfl
    | cons j' q' =>
      simp only [idx] at he
      omega
  | cons j p' ih =>
    intro a q a1 a2 h1 h2 he
    cases q with
    | nil => simp only [idx] at he; omega
    | cons j' q' =>
      simp only [annAt] at h1 h2
      cases hc : a.parts[j]? with
      | none => rw [hc] at h1; simp at h1
      | some c =>
        cases hc' : a.parts[j']? with
        | none => rw [hc'] at h2; simp at h2
        | some c' =>
          rw [hc] at h1
          rw [hc'] at h2
          simp only [Option.bind_some] at h1 h2
          have hj : j < a.parts.length := (List.getElem?_eq_some_iff.mp hc).1
          have hj' : j' < a.parts.length := (List.getElem?_eq_some_iff.mp hc').1
          have hcj : a.parts[j] = c := (List.getElem?_eq_some_iff.mp hc).2
          have hcj' : a.parts[j'] = c' := (List.getElem?_eq_some_iff.mp hc').2
          have b1 := idx_bound p' c a1 h1
          have b2 := idx_bound q' c' a2 h2
          have s1 := Ann.size_pos a1
          have s2 := Ann.size_pos a2
          simp only [idx, hc, hc'] at he
          rcases lt_trichotomy j j' with hlt | heq | hgt
          · exfalso
            have := sumTake_mono a.parts (show j + 1 ≤ j' by omega)
            rw [sumTake_succ _ a.parts j hj, hcj] at this
            omega
          · subst heq
            have hcc : c = c' := by rw [← hcj, ← hcj']
            subst hcc
            have := ih c q' a1 a2 h1 h2 (by omega)
            rw [this]
          · exfalso
            have := sumTake_mono a.parts (show j' + 1 ≤ j by omega)
            rw [sumTake_succ _ a.parts j' hj', hcj'] at this
            omega

theorem fits_part {a : Ann} {e c : Expr} {j : Nat} (hf : Ann.Fits a e) (h : e.parts[j]? = some c) :
    ∃ ca, a.parts[j]? = some ca ∧ Ann.Fits ca c := by
  cases hf with
  | node hl hz =>
    have hj : j < e.parts.length := (List.getElem?_eq_some_iff.mp h).1
    have hj' : j < a.parts.length := by omega
    refine ⟨a.parts[j], List.getElem?_eq_getElem hj', ?_⟩
    have hz1 : (a.parts[j], e.parts[j]) ∈ a.parts.zip e.parts := by
      apply List.mem_of_getElem?
      rw [List.getElem?_zip_eq_some]
      exact ⟨List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hj⟩
    have hc : e.parts[j] = c := (List.getElem?_eq_some_iff.mp h).2
    have := hz _ hz1
    rw [hc] at this
    exact this

theorem bodyOp_parts' {e l b : Expr} (h : e.bodyOp? = some (l, b)) : e.parts = [l, b] := by
  cases e <;> simp only [Expr.bodyOp?, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    first
    | (obtain ⟨rfl, rfl⟩ := h; simp [Expr.parts])

theorem stepAt_part {P : Program} {D : Nat} {e c : Expr} {bs bsc : List Ty} {j : Nat}
    (h : stepAt P D e bs j = some (c, bsc)) : e.parts[j]? = some c := by
  unfold stepAt at h
  cases hb : e.bodyOp? with
  | none =>
    rw [hb] at h
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨c', hc', rfl, _⟩ := h
    exact hc'
  | some q =>
    obtain ⟨l, b⟩ := q
    rw [hb] at h
    have hp := bodyOp_parts' hb
    simp only at h
    split_ifs at h with h0 h1
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [hp, h0, ← h.1]; rfl
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [hp, h1, ← h.1]; rfl

/-- The positions of a tree of evidence that fits an expression are those of the expression. -/
theorem walk_ann (P : Program) (D : Nat) : ∀ (p : List Nat) (a : Ann) (e : Expr) (bs : List Ty)
    (e' : Expr) (bs' : List Ty), Ann.Fits a e → walk P D e bs p = some (e', bs') →
    ∃ a', annAt a p = some a' ∧ Ann.Fits a' e' := by
  intro p
  induction p with
  | nil =>
    intro a e bs e' bs' hf h
    simp only [walk, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨a, rfl, hf⟩
  | cons j q ih =>
    intro a e bs e' bs' hf h
    simp only [walk] at h
    cases hs : stepAt P D e bs j with
    | none => rw [hs] at h; simp at h
    | some r =>
      rw [hs] at h
      simp only [Option.bind_some] at h
      obtain ⟨c, bsc⟩ := r
      obtain ⟨ca, hca, hfc⟩ := fits_part hf (stepAt_part hs)
      obtain ⟨a', ha', hfa⟩ := ih ca c bsc e' bs' hfc h
      refine ⟨a', ?_, hfa⟩
      simp only [annAt, hca, Option.bind_some]
      exact ha'

end Lemma.Ir.Typing
