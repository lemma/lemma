module
public import Proofs.Reasons.SizeCands

/-! The reasons of one definition for the size, as sets of reasons. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RS

/-- The reasons of the definition `dl` that are reported: its members, the units of its tables, and,
where `paths`, the operands and the lengths of its roots. -/
def QDef (P : Program) (A : Annotations) (paths : Prop) (dl : Nat) : Reason → Prop
  | .tooManyMembers d => d = dl ∧ P.TooLargeFails A (.tooManyMembers d)
  | .tooManyRows d i => d = dl ∧ P.TooLargeFails A (.tooManyRows d i)
  | .tooManyOperands d r ns => d = dl ∧ paths ∧ P.TooLargeFails A (.tooManyOperands d r ns)
  | .lengthTooLong d r ns => d = dl ∧ paths ∧ P.TooLargeFails A (.lengthTooLong d r ns)
  | _ => False

/-- The reasons of the members, of the units of the tables, and of the roots of the definition. -/
def QMem (D : Definition) (dl : Nat) : Reason → Prop :=
  fun c => c = .tooManyMembers dl ∧ largest < D.members.length

def QRows (D : Definition) (dl : Nat) (k : Nat) : Reason → Prop :=
  fun c => ∃ i t, i < k ∧ D.tables[i]? = some t ∧ largest < t.rows.length ∧ c = .tooManyRows dl i

def QRoots (A : Annotations) (dl : Nat) (D : Definition) (k : Nat) : Reason → Prop :=
  fun c => ∃ j, j < k ∧ (QCand false dl (rootCands A dl D) j c ∨ QCand true dl (rootCands A dl D) j c)

theorem PathReason_inj2 (ao : Bool) (d d' : Nat) (key key' : Root) (ns ns' : List Nat)
    (h : PathReason ao d key ns = PathReason ao d' key' ns') : d = d' ∧ key = key' ∧ ns = ns' := by
  cases ao <;> simpa [PathReason] using h

theorem qCand_pathReason (ao : Bool) (dl : Nat) (cands : List (Root × Expr × Ann)) (j : Nat)
    (r : Root) (ns : List Nat) :
    QCand ao dl cands j (PathReason ao dl r ns) ↔
      ∃ cj : Root × Expr × Ann, cands[j]? = some cj ∧ cj.1 = r ∧ FirstHit ao cands j ns := by
  constructor
  · rintro ⟨cj, ns', hcj, h, hf⟩
    obtain ⟨-, h2, h3⟩ := PathReason_inj2 _ _ _ _ _ _ _ h
    subst h3
    exact ⟨cj, hcj, h2.symm, hf⟩
  · rintro ⟨cj, hcj, hk, hf⟩
    exact ⟨cj, ns, hcj, by rw [hk], hf⟩

theorem qRoots_pathReason (ao : Bool) (dl : Nat) (cands : List (Root × Expr × Ann)) (r : Root)
    (ns : List Nat) :
    (∃ j, j < cands.length ∧ QCand ao dl cands j (PathReason ao dl r ns)) ↔
      ∃ x ∈ cands, x.1 = r ∧ PathHit ao (x.2.1, x.2.2) ns := by
  rw [exists_first]
  constructor
  · rintro ⟨j, -, h⟩
    obtain ⟨cj, hcj, hk, hf⟩ := (qCand_pathReason ao dl cands j r ns).mp h
    exact ⟨j, cj, hcj, hk, hf⟩
  · rintro ⟨j, cj, hcj, hk, hf⟩
    exact ⟨j, (List.getElem?_eq_some_iff.mp hcj).1,
      (qCand_pathReason ao dl cands j r ns).mpr ⟨cj, hcj, hk, hf⟩⟩

theorem qRoots_other (ao : Bool) (dl : Nat) (cands : List (Root × Expr × Ann)) (c : Reason)
    (hc : ∀ r ns, c ≠ PathReason ao dl r ns) (j : Nat) : ¬ QCand ao dl cands j c := by
  rintro ⟨cj, ns, -, h, -⟩
  exact hc _ _ h

theorem qdef_iff (P : Program) (A : Annotations) (paths : Prop) (dl : Nat) (D : Definition)
    (hD : P.definitions[dl]? = some D) (c : Reason) :
    QDef P A paths dl c ↔ QMem D dl c ∨ QRows D dl D.tables.length c ∨
      (paths ∧ QRoots A dl D (rootCands A dl D).length c) := by
  have hno : ∀ c' : Reason, (∀ r ns, c' ≠ PathReason false dl r ns) →
      (∀ r ns, c' ≠ PathReason true dl r ns) → ¬ QRoots A dl D (rootCands A dl D).length c' := by
    rintro c' h1 h2 ⟨j, -, hj | hj⟩
    · exact qRoots_other false dl _ c' h1 j hj
    · exact qRoots_other true dl _ c' h2 j hj
  by_cases hM : ∃ d, c = .tooManyMembers d
  · obtain ⟨d, rfl⟩ := hM
    simp only [QDef, QMem, QRows, Program.TooLargeFails]
    have h1 := hno (.tooManyMembers d) (by simp [PathReason]) (by simp [PathReason])
    constructor
    · rintro ⟨rfl, D', hD', hl⟩
      rw [hD] at hD'; cases hD'
      exact Or.inl ⟨rfl, hl⟩
    · rintro (⟨h, hl⟩ | ⟨i, t, -, -, -, h⟩ | ⟨-, h⟩)
      · simp only [Reason.tooManyMembers.injEq] at h
        subst h
        exact ⟨rfl, D, hD, hl⟩
      · simp at h
      · exact absurd h h1
  
  by_cases hR : ∃ d i, c = .tooManyRows d i
  · obtain ⟨d, i, rfl⟩ := hR
    simp only [QDef, QMem, QRows, Program.TooLargeFails]
    have h1 := hno (.tooManyRows d i) (by simp [PathReason]) (by simp [PathReason])
    constructor
    · rintro ⟨rfl, D', t, hD', ht, hl⟩
      rw [hD] at hD'; cases hD'
      exact Or.inr (Or.inl ⟨i, t, (List.getElem?_eq_some_iff.mp ht).1, ht, hl, rfl⟩)
    · rintro (⟨h, -⟩ | ⟨i', t, -, ht, hl, h⟩ | ⟨-, h⟩)
      · simp at h
      · simp only [Reason.tooManyRows.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, D, t, hD, ht, hl⟩
      · exact absurd h h1
  
  by_cases hO : ∃ d r ns, c = .tooManyOperands d r ns
  · obtain ⟨d, r, ns, rfl⟩ := hO
    simp only [QDef, QMem, QRows]
    have hpr : Reason.tooManyOperands d r ns = PathReason false d r ns := by simp [PathReason]
    constructor
    · rintro ⟨rfl, hp, htl⟩
      refine Or.inr (Or.inr ⟨hp, ?_⟩)
      have := (tlf_pathReason_iff P A false d D r ns hD).mp (by rw [← hpr]; exact htl)
      obtain ⟨j, hj, hq⟩ := (qRoots_pathReason false d (rootCands A d D) r ns).mpr this
      exact ⟨j, hj, Or.inl (by rw [hpr]; exact hq)⟩
    · rintro (⟨h, -⟩ | ⟨i, t, -, -, -, h⟩ | ⟨hp, j, hj, hq | hq⟩)
      · simp at h
      · simp at h
      · obtain ⟨cj, ns', hcj, h, hf⟩ := hq
        have h' : PathReason false d r ns = PathReason false dl cj.1 ns' := by rw [← hpr]; exact h
        obtain ⟨hd, hk, hns⟩ := PathReason_inj2 false _ _ _ _ _ _ h'
        subst hd hns
        refine ⟨rfl, hp, ?_⟩
        rw [hpr]
        refine (tlf_pathReason_iff P A false d D r ns hD).mpr ⟨cj, List.mem_of_getElem? hcj, hk.symm, ?_⟩
        obtain ⟨cj', hcj', hph, -⟩ := hf
        rw [hcj] at hcj'; cases hcj'; exact hph
      · obtain ⟨cj, ns', hcj, h, hf⟩ := hq
        simp [PathReason] at h
  
  by_cases hL : ∃ d r ns, c = .lengthTooLong d r ns
  · obtain ⟨d, r, ns, rfl⟩ := hL
    simp only [QDef, QMem, QRows]
    have hpr : Reason.lengthTooLong d r ns = PathReason true d r ns := by simp [PathReason]
    constructor
    · rintro ⟨rfl, hp, htl⟩
      refine Or.inr (Or.inr ⟨hp, ?_⟩)
      have := (tlf_pathReason_iff P A true d D r ns hD).mp (by rw [← hpr]; exact htl)
      obtain ⟨j, hj, hq⟩ := (qRoots_pathReason true d (rootCands A d D) r ns).mpr this
      exact ⟨j, hj, Or.inr (by rw [hpr]; exact hq)⟩
    · rintro (⟨h, -⟩ | ⟨i, t, -, -, -, h⟩ | ⟨hp, j, hj, hq | hq⟩)
      · simp at h
      · simp at h
      · obtain ⟨cj, ns', hcj, h, hf⟩ := hq
        simp [PathReason] at h
      · obtain ⟨cj, ns', hcj, h, hf⟩ := hq
        have h' : PathReason true d r ns = PathReason true dl cj.1 ns' := by rw [← hpr]; exact h
        obtain ⟨hd, hk, hns⟩ := PathReason_inj2 true _ _ _ _ _ _ h'
        subst hd hns
        refine ⟨rfl, hp, ?_⟩
        rw [hpr]
        refine (tlf_pathReason_iff P A true d D r ns hD).mpr ⟨cj, List.mem_of_getElem? hcj, hk.symm, ?_⟩
        obtain ⟨cj', hcj', hph, -⟩ := hf
        rw [hcj] at hcj'; cases hcj'; exact hph
  
  have hQD : ¬ QDef P A paths dl c := by
    cases c <;> simp_all [QDef]
  have hQM : ¬ QMem D dl c := by
    rintro ⟨h, -⟩; exact hM ⟨dl, h⟩
  have hQR : ¬ QRows D dl D.tables.length c := by
    rintro ⟨i, t, -, -, -, h⟩; exact hR ⟨dl, i, h⟩
  have hQP : ¬ QRoots A dl D (rootCands A dl D).length c :=
    hno c (fun r ns h => hO ⟨dl, r, ns, by simpa [PathReason] using h⟩)
      (fun r ns h => hL ⟨dl, r, ns, by simpa [PathReason] using h⟩)
  simp only [hQD, hQM, hQR, false_or, false_iff]
  rintro ⟨-, h⟩
  exact hQP h


end Lemma.Link.RS
