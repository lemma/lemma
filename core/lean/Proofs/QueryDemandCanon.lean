module
public import Proofs.QueryDemandKeys
public import Proofs.QueryRenameClass
public import Proofs.QueryFiniteWorlds
public import Proofs.QueryRenameInv

/-! Canonical places (part B3a): canonicalizing a place keeps whether it is good, its measure `μ`,
whether it is a leaf and the rows of the path of its instance (`canon_props`); a place has at most
one canonical place (`canon_unique`); canonicalizing meets finitely many roots (`meets_finite`),
each at a site and with at most the rows of the place (`meets_props`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Demand

open Ren QueryDepthW QueryDepthW.Rank

/-- What the proofs of the demand use of a world: it is ranked, every good place reads finitely many
places and has finitely many elements, instances and lists, and the swap of two roots of one class
is a renaming of it, with the places that change in it; its program is scoped by its annotations,
which have the shape of its expressions; it may supply only keys of members; it is well typed. -/
structure Env (w : World) (A : Annotations) (L : Limits) : Prop where
  hyp : TS.Hyp w A L
  ranked : RankedWorld w A
  branch : finBranch w A
  wlaws : ∀ {R1 R2 : Key} {dd : Nat}, OneClass w R1 R2 dd → WLaws w (swapK R1 R2) (Below R1 R2)
  scope : Scoped w.ctx.prog A
  shaped : Shaped w.ctx.prog A
  ann : w.ctx.ann = A
  openKey : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k
  typed : WellTyped w.ctx.prog A

variable {w : World} {A : Annotations} {L : Limits} {ch : Key → Key}

theorem path_rP (fk : Key → Key) (π : Place) : Place.path (rP fk π) = fk (Place.path π) := by
  simp [Place.path, rP]

theorem next_self {R : Key} {π : Place} (he : ch R = R) : next ch R π = π := by
  simp [next, he]

theorem next_swap {R : Key} {π : Place} (he : ch R ≠ R) :
    next ch R π = rP (swapK R (ch R)) π := by
  simp [next, he]

/-- Meeting a root below which the place is keeps whether it is good, its measure, whether it is a
leaf and the rows of its path. -/
theorem next_props (E : Env w A L) (hch : ClassChoice w ch) {R : Key} {π : Place}
    (hR : R <+: Place.path π) (hr : ch R ≠ R → ∃ dd, IsRoot w R dd)
    (hb : ch R ≠ R → oP (Below R R) π) :
    (GoodP w A (next ch R π) ↔ GoodP w A π) ∧ μ w A (next ch R π) = μ w A π ∧
      (LeafW w (next ch R π) ↔ LeafW w π) ∧
      Key.rows (Place.path (next ch R π)) = Key.rows (Place.path π) := by
  by_cases he : ch R = R
  · rw [next_self he]
    exact ⟨Iff.rfl, rfl, Iff.rfl, rfl⟩
  · rw [next_swap he]
    obtain ⟨dd, hrr⟩ := hr he
    have hO := hch.rep R dd hrr
    have hL := (E.wlaws hO).laws
    have hrw : ∀ k, Below R (ch R) k → Key.rows (swapK R (ch R) k) = Key.rows k :=
      fun k hk => rows_swap hO hk
    have hbo : oP (Below R (ch R)) π :=
      oF_mono (fun k hk => hk.elim Or.inl Or.inl) (hb he)
    refine ⟨goodP_iff hL hrw hbo, μ_ren hL hrw hbo, leafW_ren hL hbo, ?_⟩
    rw [path_rP]
    exact rows_swap hO (Or.inl hR)

/-- **Canonicalizing keeps whether a place is good, its measure, whether it is a leaf, and the rows
of its path.** -/
theorem canon_props (E : Env w A L) (hch : ClassChoice w ch) {s : Nat} {π π' : Place}
    (h : Canon w ch s π π') :
    (GoodP w A π' ↔ GoodP w A π) ∧ μ w A π' = μ w A π ∧ (LeafW w π' ↔ LeafW w π) ∧
      Key.rows (Place.path π') = Key.rows (Place.path π) := by
  induction h with
  | stop => exact ⟨Iff.rfl, rfl, Iff.rfl, rfl⟩
  | @swap s n π π' hf hs hr hb h ih =>
    obtain ⟨n1, n2, n3, n4⟩ := next_props E hch (List.take_prefix n _) hr hb
    exact ⟨ih.1.trans n1, ih.2.1.trans n2, ih.2.2.1.trans n3, ih.2.2.2.trans n4⟩

/-- **A place has at most one canonical place.** -/
theorem canon_unique {s : Nat} {π π₁ : Place} (h₁ : Canon w ch s π π₁) :
    ∀ {π₂ : Place}, Canon w ch s π π₂ → π₂ = π₁ := by
  induction h₁ with
  | stop hst =>
    intro π₂ h₂
    cases h₂ with
    | stop _ => rfl
    | swap hf _ _ _ _ =>
      have := hst _ hf.1
      have := hf.2.1
      omega
  | swap hf _ _ _ _ ih =>
    intro π₂ h₂
    cases h₂ with
    | stop hst =>
      have := hst _ hf.1
      have := hf.2.1
      omega
    | swap hf' _ _ _ h' =>
      have := hf.unique hf'
      subst this
      exact ih h'

theorem canon_finite (s : Nat) (π : Place) : {π' | Canon w ch s π π'}.Finite :=
  Set.Subsingleton.finite fun _ h₁ _ h₂ => (canon_unique h₁ h₂).symm

/-! ## The roots met -/

theorem firstRoot_finite (k : Key) (s : Nat) : {n | FirstRoot k s n}.Finite :=
  Set.Subsingleton.finite fun _ h₁ _ h₂ => h₁.unique h₂

/-- After meeting the first root `n` from `s` on, fewer parts of the path are left. -/
theorem next_left {π : Place} {s n : Nat} (hf : FirstRoot (Place.path π) s n) :
    (Place.path (next ch ((Place.path π).take n) π)).length -
        (ch ((Place.path π).take n)).length < (Place.path π).length - s := by
  have hn := hf.1.le_length
  have hs := hf.2.1
  by_cases he : ch ((Place.path π).take n) = (Place.path π).take n
  · rw [next_self he, he, List.length_take]
    omega
  · rw [next_swap he, path_rP, swap_one (List.take_prefix _ _), List.length_append,
      List.length_drop, List.length_take]
    omega

/-- **Canonicalizing a place meets finitely many roots.** -/
theorem meets_finite : ∀ (m s : Nat) (π : Place), (Place.path π).length - s ≤ m →
    {R | Meets w ch s π R}.Finite
  | 0, s, π, hm => by
    refine Set.finite_empty.subset ?_
    intro R hR
    have hf : ∃ n, FirstRoot (Place.path π) s n := by
      cases hR with
      | here hf _ => exact ⟨_, hf⟩
      | next hf _ _ _ _ => exact ⟨_, hf⟩
    obtain ⟨n, hf⟩ := hf
    have := hf.1.le_length
    have := hf.2.1
    omega
  | m + 1, s, π, hm => by
    refine (Set.Finite.biUnion (firstRoot_finite (Place.path π) s) fun n hn =>
      (Set.finite_singleton ((Place.path π).take n)).union
        (meets_finite m (ch ((Place.path π).take n)).length
          (next ch ((Place.path π).take n) π) ?_)).subset ?_
    · have := next_left (ch := ch) (show FirstRoot (Place.path π) s n from hn)
      omega
    · intro R hR
      cases hR with
      | here hf _ => exact Set.mem_biUnion hf (Or.inl rfl)
      | next hf _ _ _ h => exact Set.mem_biUnion hf (Or.inr h)

/-- **A root that canonicalizing a place meets is at a site, ends in a label and the position `0`,
and has at most the rows of the path of the place.** -/
theorem meets_props (E : Env w A L) (hch : ClassChoice w ch) {s : Nat} {π : Place} {R : Key}
    (h : Meets w ch s π R) :
    Sited w R ∧ (∃ q l, R = q ++ [.label l, .position 0]) ∧
      Key.rows R ≤ Key.rows (Place.path π) := by
  induction h with
  | here hf hs => exact ⟨hs, hf.1.take, rows_le_prefix (List.take_prefix _ _)⟩
  | @next s n π R hf hs hr hb h ih =>
    obtain ⟨-, -, -, n4⟩ := next_props E hch (List.take_prefix n _) hr hb
    exact ⟨ih.1, ih.2.1, n4 ▸ ih.2.2⟩

end Demand

end Lemma.Ir
