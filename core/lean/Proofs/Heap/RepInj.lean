module
public import Specification.Link.Static

/-! The Rust data of a type, a measure, a dimension or a set are determined by what they stand for. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.HeapSpec

open Lemma.Ir Lemma.Link

theorem find_self {α : Type} (f : α → Nat) : ∀ (l : List α) (p : α), (l.map f).Pairwise (· < ·) → p ∈ l →
    l.find? (fun q => f q == f p) = some p := by
  intro l
  induction l with
  | nil => intro p _ h; simp at h
  | cons x t ih =>
    intro p hp hm
    rw [List.map_cons, List.pairwise_cons] at hp
    rcases List.mem_cons.mp hm with rfl | hm
    · simp
    · have hlt := hp.1 (f p) (List.mem_map.mpr ⟨p, hm, rfl⟩)
      have : (f x == f p) = false := by simp; omega
      simp [this, ih p hp.2 hm]

theorem dim_val {a : List (Usize × I64)} {d : Dimension} (h : DimListRep a d) :
    ∀ p ∈ a, d p.1.val = p.2.val := by
  intro p hp
  rw [h.2.2, find_self (fun q => q.1.val) a p h.1 hp]
  simp

theorem dim_sub {a b : List (Usize × I64)} {d : Dimension} (ha : DimListRep a d)
    (hb : DimListRep b d) : ∀ p ∈ a, p ∈ b := by
  intro p hp
  have h1 := dim_val ha p hp
  have hne := (ha.2.1 p hp).2
  have h2 := hb.2.2 p.1.val
  rw [h1] at h2
  cases hf : b.find? (fun q => q.1.val == p.1.val) with
  | none => rw [hf] at h2; simp at h2; exact (hne (by omega)).elim
  | some q =>
    rw [hf] at h2
    have hq := List.mem_of_find?_eq_some hf
    have hk := List.find?_some hf
    simp at hk h2
    have h3 := dim_val hb q hq
    have hq1 : q.1 = p.1 := UScalar.eq_of_val_eq hk
    have hq2 : q.2 = p.2 := IScalar.eq_of_val_eq (by rw [h2])
    have : q = p := Prod.ext hq1 hq2
    rw [← this]; exact hq

theorem dim_inj {a b : List (Usize × I64)} {d e : Dimension} (ha : DimListRep a d)
    (hb : DimListRep b e) : a = b ↔ d = e := by
  constructor
  · rintro rfl
    apply Finsupp.ext
    intro m
    rw [ha.2.2 m, hb.2.2 m]
  · rintro rfl
    have hmem : ∀ x, x ∈ a ↔ x ∈ b := fun x => ⟨dim_sub ha hb x, dim_sub hb ha x⟩
    have hinj : Function.Injective (fun p : Usize × I64 => (p.1.val, p.2.val)) := by
      intro p q h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (UScalar.eq_of_val_eq h.1) (IScalar.eq_of_val_eq h.2)
    have : Std.Antisymm (fun (x y : Nat × Int) => x.1 < y.1) :=
      ⟨fun x y h1 h2 => absurd (h1.trans h2) (lt_irrefl _)⟩
    have : Std.Irrefl (fun (x y : Nat × Int) => x.1 < y.1) := ⟨fun x => lt_irrefl _⟩
    have hP : ∀ {l : List (Usize × I64)}, (l.map (·.1.val)).Pairwise (· < ·) →
        (l.map fun p => (p.1.val, p.2.val)).Pairwise (fun (x y : Nat × Int) => x.1 < y.1) := by
      intro l hl
      rw [List.pairwise_map] at hl ⊢
      exact hl
    have h := List.Pairwise.eq_of_mem_iff (hP ha.1) (hP hb.1) (by
      intro x
      simp only [List.mem_map]
      constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨p, (hmem p).mp hp, rfl⟩
      · rintro ⟨p, hp, rfl⟩; exact ⟨p, (hmem p).mpr hp, rfl⟩)
    exact (List.map_injective_iff.mpr hinj) h

theorem set_inj {v w : alloc.vec.Vec Usize} {S T : Finset Nat} (hv : SetRep v S)
    (hw : SetRep w T) : v = w ↔ S = T := by
  constructor
  · rintro rfl
    rw [hv.2.2, hw.2.2]
  · rintro rfl
    have hmem : ∀ x, x ∈ ids v ↔ x ∈ ids w := by
      intro x
      have := congrArg (x ∈ ·) (hv.2.2.symm.trans hw.2.2)
      simpa using this
    have h := List.Pairwise.eq_of_mem_iff hv.1 hw.1 hmem
    apply alloc.vec.Vec.ext
    exact (List.map_injective_iff.mpr (fun (x y : Usize) (hxy : x.val = y.val) => UScalar.eq_of_val_eq hxy)) h

/-! ## The loops of the `same_*` functions -/

theorem meas_inj {a b : ir.syntax.Meas} {M N : Meas} (ha : MeasRep a M) (hb : MeasRep b N) :
    a = b ↔ M = N := by
  cases a <;> cases M <;> cases b <;> cases N <;> simp only [MeasRep] at ha hb
  all_goals simp
  rw [alloc.vec.Vec.eq_iff]
  exact dim_inj ha hb

theorem range_inj {a b : ir.syntax.RangeOf} {M N : RangeOf} (ha : RangeOfRep a M)
    (hb : RangeOfRep b N) : a = b ↔ M = N := by
  cases a <;> cases M <;> cases b <;> cases N <;> simp only [RangeOfRep] at ha hb
  all_goals simp
  simpa using meas_inj ha hb

theorem part_inj {a b : ir.syntax.Part} {M N : Part} (ha : PartRep a M) (hb : PartRep b N) :
    a = b ↔ M = N := by
  cases a <;> cases M <;> cases b <;> cases N <;> simp only [PartRep] at ha hb
  all_goals simp
  simpa using meas_inj ha hb

theorem key_part_inj {a b : ir.syntax.KeyPart} {M N : KeyPart} (ha : KeyPartRep a M)
    (hb : KeyPartRep b N) : a = b ↔ M = N := by
  cases a <;> cases M <;> cases b <;> cases N <;> simp only [KeyPartRep] at ha hb
  all_goals simp
  · exact part_inj ha hb
  · exact part_inj ha hb

theorem elem_inj {a b : ir.syntax.Elem} {M N : Elem} (ha : ElemRep a M) (hb : ElemRep b N) :
    a = b ↔ M = N := by
  cases a <;> cases M <;> cases b <;> cases N <;> simp only [ElemRep] at ha hb
  all_goals simp
  · simpa using meas_inj ha hb
  · simpa using range_inj ha hb
  · simpa using set_inj ha hb
  · rename_i x m y n
    constructor
    · intro h; rw [← ha.1, ← hb.1, h]
    · intro h; apply UScalar.eq_of_val_eq; rw [ha.1, hb.1, h]

theorem key_parts_inj {l l' : List ir.syntax.KeyPart} {qs qs' : List KeyPart}
    (h : List.Forall₂ KeyPartRep l qs) (h' : List.Forall₂ KeyPartRep l' qs') :
    l = l' ↔ qs = qs' := by
  induction h generalizing l' qs' with
  | nil => cases h' <;> simp
  | cons h1 _ ih =>
    cases h' with
    | nil => simp
    | cons h1' h2' =>
      rw [List.cons.injEq, List.cons.injEq, key_part_inj h1 h1', ih h2']

theorem ty_inj {a b : ir.syntax.Ty} {M N : Ty} (ha : TyRep a M) (hb : TyRep b N) :
    a = b ↔ M = N := by
  cases a <;> cases M <;> cases b <;> cases N <;> simp only [TyRep] at ha hb
  all_goals simp
  · simpa using elem_inj ha hb
  · simpa using elem_inj ha hb
  · rw [set_inj ha.1 hb.1, alloc.vec.Vec.eq_iff, key_parts_inj ha.2 hb.2]

end Lemma.Link.HeapSpec
