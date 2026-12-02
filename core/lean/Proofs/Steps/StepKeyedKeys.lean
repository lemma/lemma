module
public import Proofs.Steps.ListsStepGen
public import Proofs.Defined
public import Proofs.Determinism
public import Proofs.Explains

/-! Package K2: facts about `Keys` (`Specification/Ir/Steps.lean`) that the rule of `unique` and
`index` uses: the reads of the elements of a list put together, and cut at the first element. -/

@[expose] public section

namespace Lemma.Link.Lists

open Lemma.Ir

theorem keys_append_intro {c : Ctx} {M : Memo} {xs ys : List Thunk} {rs1 rs2 : List Place}
    {os1 os2 : List Outcome} (h1 : Keys c M xs rs1 os1) (h2 : Keys c M ys rs2 os2) :
    Keys c M (xs ++ ys) (rs1 ++ rs2) (os1 ++ os2) := by
  induction h1 with
  | nil => simpa using h2
  | cons hf hp hk hr ih =>
    have := Keys.cons hf hp hk ih
    simpa [List.append_assoc] using this
  | none hf hn hr ih =>
    have := Keys.none hf hn ih
    simpa [List.append_assoc] using this

theorem keys_append_elim {c : Ctx} {M : Memo} {xs ys : List Thunk} {rs : List Place}
    {os : List Outcome} (h : Keys c M (xs ++ ys) rs os) :
    ∃ rs1 rs2 os1 os2, Keys c M xs rs1 os1 ∧ Keys c M ys rs2 os2 ∧ rs = rs1 ++ rs2 ∧
      os = os1 ++ os2 := by
  induction xs generalizing rs os with
  | nil => exact ⟨[], rs, [], os, Keys.nil, by simpa using h, rfl, rfl⟩
  | cons t xs ih =>
    rw [List.cons_append] at h
    cases h with
    | cons hf hp hk hr =>
      obtain ⟨r1, r2, o1, o2, h1, h2, e1, e2⟩ := ih hr
      subst e1 e2
      exact ⟨_, r2, _, o2, Keys.cons hf hp hk h1, h2, by simp [List.append_assoc],
        by simp [List.append_assoc]⟩
    | none hf hn hr =>
      obtain ⟨r1, r2, o1, o2, h1, h2, e1, e2⟩ := ih hr
      subst e1 e2
      exact ⟨_, r2, _, o2, Keys.none hf hn h1, h2, by simp [List.append_assoc], by simp⟩

theorem keys_nil_iff {c : Ctx} {M : Memo} {rs : List Place} {os : List Outcome} :
    Keys c M [] rs os ↔ rs = [] ∧ os = [] := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact Keys.nil

/-- The reads of the elements `ts.take (i + 1)` are those of `ts.take i` and of the element `i`. -/
theorem keys_take_succ {c : Ctx} {M : Memo} {ts : List Thunk} {i : Nat} (hi : i < ts.length)
    {rs1 rs2 : List Place} {os1 os2 : List Outcome} (h1 : Keys c M (ts.take i) rs1 os1)
    (h2 : Keys c M [ts[i]] rs2 os2) :
    Keys c M (ts.take (i + 1)) (rs1 ++ rs2) (os1 ++ os2) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simpa using keys_append_intro h1 h2

/-- A prefix of the elements read: the reads of the whole list are those of the prefix and of the
rest. -/
theorem keys_take_drop {c : Ctx} {M : Memo} {ts : List Thunk} (i : Nat) {rs : List Place}
    {os : List Outcome} (h : Keys c M ts rs os) :
    ∃ rs1 rs2 os1 os2, Keys c M (ts.take i) rs1 os1 ∧ Keys c M (ts.drop i) rs2 os2 ∧
      rs = rs1 ++ rs2 ∧ os = os1 ++ os2 := by
  apply keys_append_elim
  rwa [List.take_append_drop]

theorem keys_drop_cons {c : Ctx} {M : Memo} {ts : List Thunk} {i : Nat} (hi : i < ts.length)
    {rs : List Place} {os : List Outcome} (h : Keys c M (ts.drop i) rs os) :
    ∃ rs1 rs2 os1 os2, Keys c M [ts[i]] rs1 os1 ∧ Keys c M (ts.drop (i + 1)) rs2 os2 ∧
      rs = rs1 ++ rs2 ∧ os = os1 ++ os2 := by
  rw [List.drop_eq_getElem_cons hi] at h
  have h' : Keys c M ([ts[i]] ++ ts.drop (i + 1)) rs os := by simpa using h
  exact keys_append_elim h'

/-- An extension of the memo that has the reads of a list gives the same reads. -/
theorem keys_of_ext {c : Ctx} {M M' : Memo} (hext : ∀ x v, M x = some v → M' x = some v)
    {ts : List Thunk} {rs : List Place} {os : List Outcome} (h : Keys c M' ts rs os)
    (hall : ∀ r ∈ rs, M r ≠ none) : Keys c M ts rs os := by
  apply Keys.congr h
  intro r hr
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hall r hr)
  rw [hv, hext r v hv]

theorem keys_defd' {c : Ctx} {M : Memo} {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (h : Keys c M ts rs os) : ∀ r ∈ rs, M r ≠ none := by
  intro r hr
  obtain ⟨x, hx⟩ := h.defd r hr
  rw [hx]; simp

end Lemma.Link.Lists
