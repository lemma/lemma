module
public import Proofs.Plan.TypesStatements
public import Proofs.CommonRust
public import Proofs.Heap.RepInj

/-! Equality of representatives of sets, dimensions and types, and the `same_*`
functions of `engine/src/core/ir/syntax.rs` (`TypesSameDimension`, `TypesSameKeyParts`, `TypesSameElem`,
`TypesSameTy`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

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
