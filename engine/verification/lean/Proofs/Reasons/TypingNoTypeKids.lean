module
public import Proofs.Reasons.TypingNoTypeBase
public import Proofs.Reports.ScopeWalk
public import Proofs.Plan.ScopeHyp

/-! The children of an item (`TItem.kids`) of an expression that is not a list operator with a body,
and of one that is, by the cases that `expand` tells apart. -/

@[expose] public section

open Lemma.Ir Lemma.Ir.Typing

namespace Lemma.Link

open Classical

theorem childScope_plain (P : Program) (Γ : Scope) (e : Expr) (i : Nat) (h : e.bodyOp? = none) :
    childScope P Γ e i = some Γ := by
  simp [childScope, h]

theorem childScope_first (P : Program) (Γ : Scope) (e l b : Expr) (h : e.bodyOp? = some (l, b)) :
    childScope P Γ e 0 = some Γ := by
  simp [childScope, h]

theorem childScope_body_some (P : Program) (Γ : Scope) (e l b : Expr) (h : e.bodyOp? = some (l, b))
    (E0 : Elem) (hE : Typed.LeastElem P Γ l E0) :
    childScope P Γ e 1 = some (Γ.push (.elem E0)) := by
  have hex : ∃ E, Typed.LeastElem P Γ l E := ⟨E0, hE⟩
  simp only [childScope, h, ↓reduceIte, hex, ↓reduceDIte]
  have := Typed.leastElem_unique hex.choose_spec hE
  rw [this]

theorem childScope_body_none (P : Program) (Γ : Scope) (e l b : Expr) (h : e.bodyOp? = some (l, b))
    (hE : ¬ ∃ E, Typed.LeastElem P Γ l E) : childScope P Γ e 1 = none := by
  simp [childScope, h, hE]

theorem bodyOp_two {e l b : Expr} (h : e.bodyOp? = some (l, b)) : e.parts = [l, b] :=
  bodyOp_parts h

/-- The evidence of a node with two parts has two parts. -/
theorem fits_two {a : Ann} {e : Expr} {l b : Expr} (hf : Ann.Fits a e) (h : e.parts = [l, b]) :
    ∃ a0 a1, a.parts = [a0, a1] ∧ Ann.Fits a0 l ∧ Ann.Fits a1 b := by
  cases hf with
  | node hl hh =>
    rw [h] at hl hh
    match hp : a.parts, hl with
    | [a0, a1], _ =>
      rw [hp] at hh
      exact ⟨a0, a1, rfl, hh (a0, l) (by simp), hh (a1, b) (by simp)⟩

/-- The evidence of a part fits the part. -/
theorem fits_part {a : Ann} {e p : Expr} {i : Nat} (hf : Ann.Fits a e) (hp : e.parts[i]? = some p) :
    ∃ a', a.parts[i]? = some a' ∧ Ann.Fits a' p := by
  cases hf with
  | node hl hh =>
    have hi : i < e.parts.length := (List.getElem?_eq_some_iff.mp hp).1
    have hi' : i < a.parts.length := by omega
    refine ⟨a.parts[i], List.getElem?_eq_getElem hi', hh (a.parts[i], p) ?_⟩
    have hp' : e.parts[i] = p := (List.getElem?_eq_some_iff.mp hp).2
    exact List.mem_iff_getElem?.mpr ⟨i, by simp [List.getElem?_zip_eq_some, hi', hp', List.getElem?_eq_getElem hi]⟩

/-- A part of the evidence has fewer nodes than the evidence. -/
theorem part_size_lt {a a' : Ann} {i : Nat} (h : a.parts[i]? = some a') : a'.size < a.size := by
  have h1 : a' ∈ a.parts := List.mem_of_getElem? h
  have h2 : a'.size ≤ (a.parts.map Ann.size).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem h1)
  have := Ann.size_eq a
  omega

/-- The children of an item that is no list operator with a body: the parts that have no type. -/
theorem kids_plain (P : Program) (it : TItem) (h : it.e.bodyOp? = none) :
    it.kids P = (List.range it.e.parts.length).filterMap fun i =>
      match it.e.parts[i]?, it.a.parts[i]? with
      | some p, some a' => if Typed.Has P it.Γ p then none else some (i, ⟨p, a', it.Γ, it.alive⟩)
      | _, _ => none := by
  unfold TItem.kids
  congr 1
  funext i
  simp only [childScope_plain P it.Γ it.e i h]
  cases it.e.parts[i]? <;> cases it.a.parts[i]? <;> simp

/-- The operand of a list operator has no type: its child is the only one. -/
theorem kids_body_operand (P : Program) (it : TItem) {l b : Expr} {a0 a1 : Ann}
    (hb : it.e.bodyOp? = some (l, b)) (ha : it.a.parts = [a0, a1]) (hl : ¬ Typed.Has P it.Γ l) :
    it.kids P = [(0, ⟨l, a0, it.Γ, it.alive⟩)] := by
  have hp := bodyOp_two hb
  have hno : ¬ ∃ E, Typed.LeastElem P it.Γ l E := fun ⟨E, hE⟩ => hl ⟨_, hE.1⟩
  unfold TItem.kids
  rw [hp]
  simp [List.range_succ, childScope_first P it.Γ it.e l b hb, childScope_body_none P it.Γ it.e l b hb hno,
    ha, hl]

/-- The operand has a type but no least element type: no child. -/
theorem kids_body_nobase (P : Program) (it : TItem) {l b : Expr} {a0 a1 : Ann}
    (hb : it.e.bodyOp? = some (l, b)) (ha : it.a.parts = [a0, a1]) (hl : Typed.Has P it.Γ l)
    (hno : ¬ ∃ E, Typed.LeastElem P it.Γ l E) : it.kids P = [] := by
  have hp := bodyOp_two hb
  unfold TItem.kids
  rw [hp]
  simp [List.range_succ, childScope_first P it.Γ it.e l b hb, childScope_body_none P it.Γ it.e l b hb hno,
    ha, hl]

/-- The operand has the least element type `E0`, and the body has a type in the scope of it. -/
theorem kids_body_typed (P : Program) (it : TItem) {l b : Expr} {a0 a1 : Ann} {E0 : Elem}
    (hb : it.e.bodyOp? = some (l, b)) (ha : it.a.parts = [a0, a1]) (hl : Typed.Has P it.Γ l)
    (hE : Typed.LeastElem P it.Γ l E0) (hty : Typed.Has P (it.Γ.push (.elem E0)) b) :
    it.kids P = [] := by
  have hp := bodyOp_two hb
  unfold TItem.kids
  rw [hp]
  simp [List.range_succ, childScope_first P it.Γ it.e l b hb, childScope_body_some P it.Γ it.e l b hb E0 hE,
    ha, hl, hty]

/-- The operand has the least element type `E0`, and the body has no type in the scope of it. -/
theorem kids_body_untyped (P : Program) (it : TItem) {l b : Expr} {a0 a1 : Ann} {E0 : Elem}
    (hb : it.e.bodyOp? = some (l, b)) (ha : it.a.parts = [a0, a1]) (hl : Typed.Has P it.Γ l)
    (hE : Typed.LeastElem P it.Γ l E0) (hty : ¬ Typed.Has P (it.Γ.push (.elem E0)) b) :
    it.kids P = [(1, ⟨b, a1, it.Γ.push (.elem E0), it.alive⟩)] := by
  have hp := bodyOp_two hb
  unfold TItem.kids
  rw [hp]
  simp [List.range_succ, childScope_first P it.Γ it.e l b hb, childScope_body_some P it.Γ it.e l b hb E0 hE,
    ha, hl, hty]

/-- The operand has a least type with no element type: no operand of a list. -/
theorem no_leastElem_of_listBase_none {P : Program} {Γ : Scope} {l : Expr} {T : Ty}
    (hΓ : Scope.WF P Γ) (hk : Typed.Least P Γ l T) (hn : listBase P Γ.definition T = none) :
    ¬ ∃ E, Typed.LeastElem P Γ l E := by
  rintro ⟨E, hE⟩
  obtain ⟨kl, E0, hkl, hb, -⟩ := Typed.exists_leastElem hΓ hE.1
  rw [← Typed.Least.unique hk hkl, hn] at hb
  cases hb

end Lemma.Link
