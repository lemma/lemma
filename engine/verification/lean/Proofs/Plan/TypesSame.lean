module
public import Proofs.Plan.TypesStatements

/-! Package PT-T: equality of representatives of sets, dimensions and types, and the `same_*`
functions of `engine/src/core/ir/syntax.rs` (`TypesSameDimension`, `TypesSameKeyParts`, `TypesSameElem`,
`TypesSameTy`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir


theorem Tt_find_self {α : Type} (f : α → Nat) : ∀ (l : List α) (p : α), (l.map f).Pairwise (· < ·) → p ∈ l →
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

theorem Tt_dim_val {a : List (Usize × I64)} {d : Dimension} (h : DimListRep a d) :
    ∀ p ∈ a, d p.1.val = p.2.val := by
  intro p hp
  rw [h.2.2, Tt_find_self (fun q => q.1.val) a p h.1 hp]
  simp

theorem Tt_dim_sub {a b : List (Usize × I64)} {d : Dimension} (ha : DimListRep a d)
    (hb : DimListRep b d) : ∀ p ∈ a, p ∈ b := by
  intro p hp
  have h1 := Tt_dim_val ha p hp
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
    have h3 := Tt_dim_val hb q hq
    have hq1 : q.1 = p.1 := UScalar.eq_of_val_eq hk
    have hq2 : q.2 = p.2 := IScalar.eq_of_val_eq (by rw [h2])
    have : q = p := Prod.ext hq1 hq2
    rw [← this]; exact hq

theorem Tt_dim_inj {a b : List (Usize × I64)} {d e : Dimension} (ha : DimListRep a d)
    (hb : DimListRep b e) : a = b ↔ d = e := by
  constructor
  · rintro rfl
    apply Finsupp.ext
    intro m
    rw [ha.2.2 m, hb.2.2 m]
  · rintro rfl
    have hmem : ∀ x, x ∈ a ↔ x ∈ b := fun x => ⟨Tt_dim_sub ha hb x, Tt_dim_sub hb ha x⟩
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

/-! ## Sets -/

theorem Tt_set_inj {v w : alloc.vec.Vec Usize} {S T : Finset Nat} (hv : SetRep v S)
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

def Tt_body {α β : Type} (a : Slice α) (b : Slice β) (cmp : α → β → Result Bool)
    (same : Bool) (i : Usize) : Result (ControlFlow (Bool × Usize) Bool) := do
  if same then
    let i1 := Slice.len a
    if i < i1 then
      let x ← Slice.index_usize a i
      let y ← Slice.index_usize b i
      let r ← cmp x y
      let i' ← i + 1#usize
      ok (cont (r, i'))
    else ok (done same)
  else ok (done same)

def Tt_Agree {α β : Type} (Q : α → β → Prop) (a : Slice α) (b : Slice β) : Prop :=
  a.val.length = b.val.length ∧ ∀ j (h1 : j < a.val.length) (h2 : j < b.val.length),
    Q a.val[j] b.val[j]

theorem Tt_loop_spec {α β : Type} (a : Slice α) (b : Slice β) (cmp : α → β → Result Bool)
    (Q : α → β → Prop) (hcmp : ∀ x y, cmp x y ⦃ r => r = true ↔ Q x y ⦄) (same : Bool)
    (i : Usize) (hi : i.val ≤ a.val.length)
    (h : same = true ↔ (a.val.length = b.val.length ∧ ∀ j (h1 : j < a.val.length)
      (h2 : j < b.val.length), j < i.val → Q a.val[j] b.val[j])) :
    loop (fun (q : Bool × Usize) => Tt_body a b cmp q.1 q.2) (same, i)
      ⦃ r => r = true ↔ Tt_Agree Q a b ⦄ := by
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => a.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ a.val.length ∧
      (q.1 = true ↔ (a.val.length = b.val.length ∧ ∀ j (h1 : j < a.val.length)
        (h2 : j < b.val.length), j < q.2.val → Q a.val[j] b.val[j])))
  · rintro ⟨s, j⟩ ⟨hj, hs⟩
    simp only at hj hs ⊢
    unfold Tt_body
    dsimp only
    split_ifs with hsame hlt
    · have hlt' : j.val < a.val.length := by have := Slice.len_val a; scalar_tac
      obtain ⟨hl, hpre⟩ := hs.mp hsame
      have hlt2 : j.val < b.val.length := by omega
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step with hcmp x y as ⟨r, hr⟩
      step as ⟨j', hj'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hj']
      constructor
      · intro hr'
        refine ⟨hl, fun k h1 h2 hk => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact hpre k h1 h2 hk
        · have := hr.mp hr'
          simpa [hx, hy] using this
      · rintro ⟨_, hall⟩
        apply hr.mpr
        have := hall j.val hlt' hlt2 (by omega)
        simpa [hx, hy] using this
    · simp only [spec_ok]
      have hj2 : j.val = a.val.length := by have := Slice.len_val a; scalar_tac
      constructor
      · intro _
        obtain ⟨hl, hpre⟩ := hs.mp hsame
        exact ⟨hl, fun k h1 h2 => hpre k h1 h2 (by omega)⟩
      · intro _; exact hsame
    · simp only [spec_ok]
      constructor
      · intro hh; exact absurd hh hsame
      · rintro ⟨hl, hall⟩
        exfalso
        apply hsame
        exact hs.mpr ⟨hl, fun k h1 h2 _ => hall k h1 h2⟩
  · exact ⟨hi, h⟩

theorem Tt_start {α β : Type} (a : Slice α) (b : Slice β) (cmp : α → β → Result Bool)
    (Q : α → β → Prop) (hcmp : ∀ x y, cmp x y ⦃ r => r = true ↔ Q x y ⦄) :
    loop (fun (q : Bool × Usize) => Tt_body a b cmp q.1 q.2)
      (decide (Slice.len a = Slice.len b), 0#usize) ⦃ r => r = true ↔ Tt_Agree Q a b ⦄ := by
  apply Tt_loop_spec a b cmp Q hcmp
  · simp
  · simp only [decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨?_, fun j h1 h2 hj => by simp at hj⟩
      have := congrArg UScalar.val h
      simpa [Slice.len_val] using this
    · rintro ⟨h, -⟩
      apply UScalar.eq_of_val_eq
      simpa [Slice.len_val] using h

theorem Tt_agree_eq {α : Type} (a b : Slice α) : Tt_Agree (fun x y => x = y) a b ↔ a.val = b.val := by
  constructor
  · rintro ⟨hl, h⟩
    apply List.ext_getElem hl
    intro j h1 h2
    exact h j h1 h2
  · intro h
    refine ⟨by rw [h], fun j h1 h2 => ?_⟩
    simp [h]

theorem Tt_same_ids (a b : Slice Usize) :
    ir.syntax.same_ids a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold ir.syntax.same_ids ir.syntax.same_ids_loop
  have hb : ∀ s i, ir.syntax.same_ids_loop.body a b s i =
      Tt_body a b (fun x y => ok (decide (x = y))) s i := by
    intro s i
    unfold ir.syntax.same_ids_loop.body Tt_body
    simp
  simp only [hb]
  have := Tt_start a b (fun x y => ok (decide (x = y))) (fun x y => x = y)
    (fun x y => by simp)
  exact spec_mono this (fun r hr => hr.trans (Tt_agree_eq a b))

theorem Tt_same_dimension_eq (a b : Slice (Usize × I64)) :
    ir.syntax.same_dimension a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold ir.syntax.same_dimension ir.syntax.same_dimension_loop
  have hb : ∀ s i, ir.syntax.same_dimension_loop.body a b s i =
      Tt_body a b (fun x y => if x.1 = y.1 then ok (decide (x.2 = y.2)) else ok false) s i := by
    intro s i
    unfold ir.syntax.same_dimension_loop.body Tt_body
    rfl
  simp only [hb]
  have := Tt_start a b (fun x y => if x.1 = y.1 then ok (decide (x.2 = y.2)) else ok false)
    (fun x y => x = y) (fun x y => by
      by_cases h : x.1 = y.1
      · simp [h, Prod.ext_iff]
      · simp [h, Prod.ext_iff])
  exact spec_mono this (fun r hr => hr.trans (Tt_agree_eq a b))

end Lemma.Link
