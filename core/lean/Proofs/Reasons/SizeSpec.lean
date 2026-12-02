module
public import Proofs.Reasons.SizeWalk

/-! The roots of a definition as the Rust lists them, with a key each, and the reasons of the paths of
the roots that the size causes `tooManyOperands` and `lengthTooLong` are: each path of a root is
reported once, at the first of the candidates of that root that has it. -/

@[expose] public section

namespace Lemma.Link

open Lemma.Ir

/-- The roots of the definition `d`, each with its key: the expression of each member, then the size
of each unit of each table. -/
def rootCands (A : Annotations) (d : Nat) (D : Definition) : List (Root × Expr × Ann) :=
  D.members.map (fun m => (Root.member m.label, m.expr, A.member d m.label)) ++
    D.tables.flatMap fun t =>
      t.rows.map fun r => (Root.size t.measure r.name, r.size, A.size d t.measure r.name)

theorem rootAt_iff (A : Annotations) (d : Nat) (D : Definition) (r : Root) (e : Expr) (a : Ann) :
    D.RootAt A d r e a ↔ (r, e, a) ∈ rootCands A d D := by
  cases r with
  | member l =>
    simp only [Definition.RootAt, rootCands, List.mem_append, List.mem_map, List.mem_flatMap,
      Prod.mk.injEq, Root.member.injEq, reduceCtorEq, false_and]
    constructor
    · rintro ⟨m, hm, h1, h2, h3⟩
      exact Or.inl ⟨m, hm, h1, h2.symm, by subst h3; rw [h1]⟩
    · rintro (⟨m, hm, h1, h2, h3⟩ | ⟨t, ht, r, hr, h⟩)
      · exact ⟨m, hm, h1, h2.symm, by subst h3; rw [h1]⟩
      · exact h.elim
  | size m u =>
    simp only [Definition.RootAt, rootCands, List.mem_append, List.mem_map, List.mem_flatMap,
      Prod.mk.injEq, Root.size.injEq, reduceCtorEq, false_and]
    constructor
    · rintro ⟨t, ht, h1, r, hr, h2, h3, h4⟩
      exact Or.inr ⟨t, ht, r, hr, ⟨h1, h2⟩, h3.symm, by subst h4; rw [h1, h2]⟩
    · rintro (⟨m', hm, h⟩ | ⟨t, ht, r, hr, ⟨h1, h2⟩, h3, h4⟩)
      · exact h.elim
      · exact ⟨t, ht, h1, r, hr, h2, h3.symm, by subst h4; rw [h1, h2]⟩

/-- The reason of a path of a root: of the lengths when `annOnly`, else of the operands. -/
def PathReason (annOnly : Bool) (d : Nat) (key : Root) (ns : List Nat) : Reason :=
  if annOnly then .lengthTooLong d key ns else .tooManyOperands d key ns

theorem tlf_pathReason_iff (P : Program) (A : Annotations) (annOnly : Bool) (d : Nat)
    (D : Definition) (key : Root) (ns : List Nat) (hD : P.definitions[d]? = some D) :
    P.TooLargeFails A (PathReason annOnly d key ns) ↔
      ∃ x ∈ rootCands A d D, x.1 = key ∧ PathHit annOnly (x.2.1, x.2.2) ns := by
  cases annOnly with
  | false =>
    simp only [PathReason, Bool.false_eq_true, ↓reduceIte, Program.TooLargeFails]
    constructor
    · rintro ⟨D', e, a, hD', hr, hw⟩
      rw [hD] at hD'
      cases hD'
      exact ⟨(key, e, a), (rootAt_iff A d D key e a).mp hr, rfl,
        (walk_operands_iff e a ns).mp hw⟩
    · rintro ⟨⟨k, e, a⟩, hx, rfl, hh⟩
      exact ⟨D, e, a, hD, (rootAt_iff A d D k e a).mpr hx, (walk_operands_iff e a ns).mpr hh⟩
  | true =>
    simp only [PathReason, ↓reduceIte, Program.TooLargeFails]
    constructor
    · rintro ⟨D', e, a, hD', hr, hw⟩
      rw [hD] at hD'
      cases hD'
      exact ⟨(key, e, a), (rootAt_iff A d D key e a).mp hr, rfl,
        (failsAt_within_iff e a ns).mp hw⟩
    · rintro ⟨⟨k, e, a⟩, hx, rfl, hh⟩
      exact ⟨D, e, a, hD, (rootAt_iff A d D k e a).mpr hx, (failsAt_within_iff e a ns).mpr hh⟩

/-- The path is reported at the candidate `j`: a reason there, and not at an earlier candidate of
its root. -/
def FirstHit (annOnly : Bool) (cands : List (Root × Expr × Ann)) (j : Nat) (ns : List Nat) :
    Prop :=
  ∃ cj, cands[j]? = some cj ∧ PathHit annOnly (cj.2.1, cj.2.2) ns ∧
    ∀ k ck, k < j → cands[k]? = some ck → ck.1 = cj.1 → ¬ PathHit annOnly (ck.2.1, ck.2.2) ns

/-- The reasons of the paths of the candidate `j`. -/
def QCand (annOnly : Bool) (d : Nat) (cands : List (Root × Expr × Ann)) (j : Nat) :
    Reason → Prop :=
  fun c => ∃ cj ns, cands[j]? = some cj ∧ c = PathReason annOnly d cj.1 ns ∧
    FirstHit annOnly cands j ns

theorem exists_first (annOnly : Bool) (cands : List (Root × Expr × Ann)) (key : Root)
    (ns : List Nat) :
    (∃ x ∈ cands, x.1 = key ∧ PathHit annOnly (x.2.1, x.2.2) ns) ↔
      ∃ (j : Nat) (cj : Root × Expr × Ann), cands[j]? = some cj ∧ cj.1 = key ∧
        FirstHit annOnly cands j ns := by
  classical
  constructor
  · intro h
    have hex : ∃ (j : Nat) (cj : Root × Expr × Ann), cands[j]? = some cj ∧ cj.1 = key ∧
        PathHit annOnly (cj.2.1, cj.2.2) ns := by
      obtain ⟨x, hx, hk, hh⟩ := h
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
      exact ⟨j, x, hj, hk, hh⟩
    have hex' : ∃ j, ∃ cj : Root × Expr × Ann, cands[j]? = some cj ∧ cj.1 = key ∧
        PathHit annOnly (cj.2.1, cj.2.2) ns := hex
    let j := Nat.find hex'
    obtain ⟨cj, hcj, hk, hh⟩ := Nat.find_spec hex'
    refine ⟨j, cj, hcj, hk, cj, hcj, hh, fun k ck hkj hck hck1 hph => ?_⟩
    exact Nat.find_min hex' hkj ⟨ck, hck, hck1.trans hk, hph⟩
  · rintro ⟨j, cj, hj, hk, cj', hj', hh, -⟩
    rw [hj] at hj'
    cases hj'
    exact ⟨cj, List.mem_of_getElem? hj, hk, hh⟩

end Lemma.Link
