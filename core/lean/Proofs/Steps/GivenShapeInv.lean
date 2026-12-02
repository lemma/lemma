module
public import Proofs.Steps.GivenShapeUnits

/-! Package F2-B: what `Shape` says of each element type and value, as an equivalence. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

variable {c : Ctx} {d l : Nat}

theorem gs_shape_boolean {x : ReqVal} :
    Shape c d l (.elem .boolean) x ↔ ∃ b, x = .bool b := by
  constructor
  · intro h; cases h; exact ⟨_, rfl⟩
  · rintro ⟨b, rfl⟩; exact .boolean

theorem gs_shape_number {x : ReqVal} :
    Shape c d l (.elem .number) x ↔ ∃ q, x = .num q ∧ Fits q := by
  constructor
  · intro h; cases h with | number h => exact ⟨_, rfl, h⟩
  · rintro ⟨q, rfl, h⟩; exact .number h

theorem gs_shape_text {x : ReqVal} :
    Shape c d l (.elem .text) x ↔ ∃ s, x = .text s ∧ s.length < 2 ^ bits ∧ ∀ y ∈ s, ScalarOk y := by
  constructor
  · intro h; cases h with | text h hs => exact ⟨_, rfl, h, hs⟩
  · rintro ⟨s, rfl, h, hs⟩; exact .text h hs

theorem gs_shape_ratio {x : ReqVal} :
    Shape c d l (.elem (.measure .ratio)) x ↔ ∃ n u, x = .ratio n u ∧ Fits n := by
  constructor
  · intro h; cases h with | ratio h => exact ⟨_, _, rfl, h⟩
  · rintro ⟨n, u, rfl, h⟩; exact .ratio h

theorem gs_shape_amount {dim : Dimension} {x : ReqVal} :
    Shape c d l (.elem (.measure (.dimension dim))) x ↔ ∃ n fs, x = .amount n fs ∧ Fits n ∧
      fs ≠ [] ∧ (∀ f ∈ fs, UnitOk c d l f) ∧ c.prog.factorsDim fs = dim := by
  constructor
  · intro h; cases h with | amount h hf hu hd => exact ⟨_, _, rfl, h, hf, hu, hd⟩
  · rintro ⟨n, fs, rfl, h, hf, hu, hd⟩; exact .amount h hf hu hd

theorem gs_shape_range {r : RangeOf} {x : ReqVal} :
    Shape c d l (.elem (.range r)) x ↔ ∃ a b, x = .range a b ∧ Shape c d l (.elem r.elem) a ∧
      Shape c d l (.elem r.elem) b := by
  constructor
  · intro h; cases h with | range ha hb => exact ⟨_, _, rfl, ha, hb⟩
  · rintro ⟨a, b, rfl, ha, hb⟩; exact .range ha hb

theorem gs_shape_range_pair {r : RangeOf} {x y : ReqVal} :
    Shape c d l (.elem (.range r)) (.range x y) ↔
      Shape c d l (.elem r.elem) x ∧ Shape c d l (.elem r.elem) y := by
  rw [gs_shape_range]
  constructor
  · rintro ⟨a, b, h, ha, hb⟩; cases h; exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩; exact ⟨x, y, rfl, ha, hb⟩

theorem gs_shape_list {e : Elem} {x : ReqVal} :
    Shape c d l (.list e) x ↔
      (∃ items, x = .list items ∧ e.NoInstance ∧ ∀ y ∈ items, Shape c d l (.elem e) y) ∨
      ((∃ dd, e = .inst {dd}) ∧ ∃ n, x = .rows n) ∨
      ((∃ dd, e = .row dd) ∧ ∃ n, x = .rows n) := by
  constructor
  · intro h
    cases h with
    | list he hi => exact .inl ⟨_, rfl, he, hi⟩
    | rowsInst => exact .inr (.inl ⟨⟨_, rfl⟩, _, rfl⟩)
    | rowsRow => exact .inr (.inr ⟨⟨_, rfl⟩, _, rfl⟩)
  · rintro (⟨items, rfl, he, hi⟩ | ⟨⟨dd, rfl⟩, n, rfl⟩ | ⟨⟨dd, rfl⟩, n, rfl⟩)
    · exact .list he hi
    · exact .rowsInst
    · exact .rowsRow

theorem gs_shape_inst {ds : Finset Nat} {x : ReqVal} : ¬ Shape c d l (.elem (.inst ds)) x := by
  intro h; cases h

theorem gs_shape_row {dd : Nat} {x : ReqVal} : ¬ Shape c d l (.elem (.row dd)) x := by
  intro h; cases h

theorem gs_shape_keyed {ds : Finset Nat} {ps : List KeyPart} {x : ReqVal} :
    ¬ Shape c d l (.keyed ds ps) x := by
  intro h; cases h

/-- What a table entry of a request is, by the value that it stands for. -/
theorem gs_reqValRep_inv {vals : List eval.request.ReqVal} {cells : List eval.heap.Cell} {i : Nat}
    {rv : ReqVal} {rvR : eval.request.ReqVal} (h : ReqValRep vals cells i rv)
    (hid : vals[i]? = some rvR) :
    (∃ b, rv = .bool b ∧ rvR = .Bool b) ∨
    (∃ q r, rv = .num q ∧ rvR = .Num r ∧ Rational.Wf r ∧ Rational.toQ r = q) ∨
    (∃ ps v, rv = .text ps ∧ rvR = .Text v ∧ v.val.map (·.val) = ps) ∨
    (∃ n fs r v, rv = .amount n fs ∧ rvR = .Amount r v ∧ Rational.Wf r ∧ Rational.toQ r = n ∧
      List.Forall₂ (ReqFactorRep cells) v.val fs) ∨
    (∃ n u r ru, rv = .ratio n u ∧ rvR = .Ratio r ru ∧ Rational.Wf r ∧ Rational.toQ r = n ∧
      u = ratioUnitIr ru) ∨
    (∃ x y a b, rv = .range x y ∧ rvR = .Range a b ∧ ReqValRep vals cells a.val x ∧
      ReqValRep vals cells b.val y) ∨
    (∃ items v, rv = .list items ∧ rvR = .List v ∧
      List.Forall₂ (ReqValRep vals cells) (ids v) items) ∨
    (∃ n nl, rv = .rows nl ∧ rvR = .Rows n ∧ NatRep n nl) := by
  cases h with
  | bool h => rw [h] at hid; cases hid; exact .inl ⟨_, rfl, rfl⟩
  | num h hv hq => rw [h] at hid; cases hid; exact .inr (.inl ⟨_, _, rfl, rfl, hv, hq⟩)
  | text h hp => rw [h] at hid; cases hid; exact .inr (.inr (.inl ⟨_, _, rfl, rfl, hp⟩))
  | amount h hv hq hf =>
    rw [h] at hid; cases hid; exact .inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, hv, hq, hf⟩)))
  | ratio h hv hq =>
    rw [h] at hid; cases hid
    exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, hv, hq, rfl⟩))))
  | range h hx hy =>
    rw [h] at hid; cases hid
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, hx, hy⟩)))))
  | list h hi =>
    rw [h] at hid; cases hid
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl, rfl, hi⟩))))))
  | rows h hn =>
    rw [h] at hid; cases hid
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, rfl, rfl, hn⟩))))))

end Lemma.Link
