module
public import Proofs.Plan.TypingRustForms3

/-! The list operators of `Typer::combine` (`map`, `filter`, `find`, `any`, `all`, `sort`, `sum`,
`product`, `top`, `first`, `last`), which read the element type of their operand by `list_base`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link

open Classical

theorem typ_list_base (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {t : ir.syntax.Ty}
    {K : Ty} {D : Nat} (hI : PlanInputs rp ra P A) (hD : NatRep self.definition D)
    (ht : TyRep t K) :
    ∃ o, plan.typing.Typer.list_base self rp t = .ok o ∧ OptRep ElemRep o (Typing.listBase P D K) := by
  obtain ⟨o, ho, hm⟩ := listBase_proof N rp ra P A self t K D hI hD ht
  refine ⟨o, ho, ?_⟩
  cases o with
  | none => rw [hm]; trivial
  | some e =>
    obtain ⟨E, hE, hl⟩ := hm
    rw [hl]; exact hE

theorem typ_is_some_opt {α β : Type} {R : α → β → Prop} {a : Option α} {b : Option β}
    (h : OptRep R a b) : a.isSome = b.isSome := by
  cases a <;> cases b <;> simp_all [OptRep]

/-- `map_type`. -/
theorem typ_map_type (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {l body : ir.syntax.Ty}
    {KL KB : Ty} {D : Nat} {bs : List Ty} {x y : Expr} (hI : PlanInputs rp ra P A)
    (hD : NatRep self.definition D) (hl : TyRep l KL) (hb : TyRep body KB) :
    ∃ o, plan.typing.forms.Typer.map_type self rp l body = .ok o ∧
      OptRep TyRep o (Typing.comb P ⟨D, bs⟩ (.map x y) [KL, KB]) := by
  unfold plan.typing.forms.Typer.map_type
  obtain ⟨o, ho, hor⟩ := typ_list_base N self hI hD hl
  rw [ho]
  simp only [bind_ok]
  have hs := typ_is_some_opt hor
  rcases typ_elem_of_cases N hb with ⟨E, e, rfl, he, her⟩ | ⟨hn, he⟩
  · cases hL : Typing.listBase P D KL with
    | none =>
      rw [hL] at hor
      have := typ_optRep_none_r hor
      subst this
      exact ⟨none, by simp, by simp [Typing.comb, hL, OptRep]⟩
    | some E0 =>
      rw [hL] at hs
      have hso : o.isSome = true := by simpa using hs
      simp only [core.option.Option.is_some, hso, ↓reduceIte]
      rw [he]
      refine ⟨some (.List e), by simp, ?_⟩
      simp only [Typing.comb, hL]
      exact her
  · cases hL : Typing.listBase P D KL with
    | none =>
      rw [hL] at hor
      have := typ_optRep_none_r hor
      subst this
      exact ⟨none, by simp [core.option.Option.is_some], by simp [Typing.comb, hL, OptRep]⟩
    | some E0 =>
      rw [hL] at hs
      have hso : o.isSome = true := by simpa using hs
      simp only [core.option.Option.is_some, hso, ↓reduceIte]
      rw [he]
      refine ⟨none, by simp, ?_⟩
      cases KB <;> simp_all [Typing.comb, OptRep]

/-- The result of `with_list` by its kind: a list, an element, a boolean. -/
def withRes (k : Nat) (e0 : Elem) : Ty :=
  if k = 0 then .list e0 else if k = 1 then .elem e0 else .elem .boolean

theorem typ_with_list (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {l body : ir.syntax.Ty}
    {KL KB : Ty} {D : Nat} (hI : PlanInputs rp ra P A) (hD : NatRep self.definition D)
    (hl : TyRep l KL) (hb : TyRep body KB) (kind : Usize) :
    ∃ o, plan.typing.forms.Typer.with_list self rp l body kind = .ok o ∧
      OptRep TyRep o (match Typing.listBase P D KL with
        | some e0 => if Typing.check P D KB (.elem .boolean) then some (withRes kind.val e0)
          else none
        | none => none) := by
  unfold plan.typing.forms.Typer.with_list
  obtain ⟨o, ho, hor⟩ := typ_list_base N self hI hD hl
  rw [ho]
  simp only [bind_ok]
  cases hL : Typing.listBase P D KL with
  | none =>
    rw [hL] at hor
    have := typ_optRep_none_r hor
    subst this
    exact ⟨none, by simp, trivial⟩
  | some E0 =>
    rw [hL] at hor
    obtain ⟨e0, rfl, her⟩ := typ_optRep_some' hor
    simp only
    obtain ⟨b, hb', hbi⟩ := typ_check N self hI hD hb (W := .elem .boolean) (w := .Elem .Boolean)
      (by trivial)
    rw [hb']
    simp only [bind_ok]
    by_cases hbt : b = true
    · simp only [hbt, ↓reduceIte, hbi.mp hbt]
      by_cases h0 : kind = 0#usize
      · simp only [h0, ↓reduceIte, withRes]
        exact ⟨some (.List e0), rfl, her⟩
      · by_cases h1 : kind = 1#usize
        · have : kind.val = 1 := by simp [h1]
          simp only [h1, ↓reduceIte, withRes]
          exact ⟨some (.Elem e0), rfl, her⟩
        · have a0 : kind.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))
          have a1 : kind.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by simpa using h))
          simp only [h0, h1, ↓reduceIte, withRes, a0, a1]
          exact ⟨some (.Elem .Boolean), rfl, trivial⟩
    · have : ¬ Typing.check P D KB (.elem .boolean) := fun h => hbt (hbi.mpr h)
      simp only [hbt, Bool.false_eq_true, ↓reduceIte, this]
      exact ⟨none, rfl, trivial⟩

/-- `sort_type`. -/
theorem typ_sort_type (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {l key : ir.syntax.Ty}
    {KL KK : Ty} {D : Nat} {bs : List Ty} {x y : Expr} {d : Direction} (hI : PlanInputs rp ra P A)
    (hD : NatRep self.definition D) (hl : TyRep l KL) (hk : TyRep key KK) :
    ∃ o, plan.typing.forms.Typer.sort_type self rp l key = .ok o ∧
      OptRep TyRep o (Typing.comb P ⟨D, bs⟩ (.sort x y d) [KL, KK]) := by
  unfold plan.typing.forms.Typer.sort_type
  obtain ⟨o, ho, hor⟩ := typ_list_base N self hI hD hl
  rw [ho]
  simp only [bind_ok]
  cases hL : Typing.listBase P D KL with
  | none =>
    rw [hL] at hor
    have := typ_optRep_none_r hor
    subst this
    exact ⟨none, by simp, by simp [Typing.comb, hL, OptRep]⟩
  | some E0 =>
    rw [hL] at hor
    obtain ⟨e0, rfl, her⟩ := typ_optRep_some' hor
    simp only
    rcases typ_elem_of_cases N hk with ⟨E, e, rfl, he, her'⟩ | ⟨hn, he⟩
    · rw [he]
      simp only [bind_ok]
      obtain ⟨b, hb, hbi⟩ := N.isOrdered _ _ her'
      rw [hb]
      simp only [bind_ok]
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte]
        refine ⟨some (.List e0), rfl, ?_⟩
        simp only [Typing.comb, hL, hbi.mp hbt, ↓reduceIte]
        exact her
      · have : ¬ E.Ordered := fun h => hbt (hbi.mpr h)
        simp only [hbt, Bool.false_eq_true, ↓reduceIte]
        exact ⟨none, rfl, by simp [Typing.comb, hL, this, OptRep]⟩
    · rw [he]
      refine ⟨none, by simp, ?_⟩
      cases KK <;> simp_all [Typing.comb, OptRep]

/-- `top_type`. -/
theorem typ_top_type (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {l cnt : ir.syntax.Ty}
    {KL KC : Ty} {D : Nat} {bs : List Ty} {x y : Expr} (hI : PlanInputs rp ra P A)
    (hD : NatRep self.definition D) (hl : TyRep l KL) (hc : TyRep cnt KC) :
    ∃ o, plan.typing.forms.Typer.top_type self rp l cnt = .ok o ∧
      OptRep TyRep o (Typing.comb P ⟨D, bs⟩ (.top x y) [KL, KC]) := by
  unfold plan.typing.forms.Typer.top_type
  obtain ⟨o, ho, hor⟩ := typ_list_base N self hI hD hl
  rw [ho]
  simp only [bind_ok]
  cases hL : Typing.listBase P D KL with
  | none =>
    rw [hL] at hor
    have := typ_optRep_none_r hor
    subst this
    exact ⟨none, by simp, by simp [Typing.comb, hL, OptRep]⟩
  | some E0 =>
    rw [hL] at hor
    obtain ⟨e0, rfl, her⟩ := typ_optRep_some' hor
    simp only
    obtain ⟨b, hb', hbi⟩ := typ_check N self hI hD hc (W := .elem .number) (w := .Elem .Number)
      (by trivial)
    rw [hb']
    simp only [bind_ok]
    by_cases hbt : b = true
    · simp only [hbt, ↓reduceIte]
      refine ⟨some (.List e0), rfl, ?_⟩
      simp only [Typing.comb, hL, hbi.mp hbt, ↓reduceIte]
      exact her
    · have : ¬ Typing.check P D KC (.elem .number) := fun h => hbt (hbi.mpr h)
      simp only [hbt, Bool.false_eq_true, ↓reduceIte]
      exact ⟨none, rfl, by simp [Typing.comb, hL, this, OptRep]⟩

/-- `first_type`. -/
theorem typ_first_type (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {l : ir.syntax.Ty}
    {KL : Ty} {D : Nat} (hI : PlanInputs rp ra P A) (hD : NatRep self.definition D)
    (hl : TyRep l KL) :
    ∃ o, plan.typing.forms.Typer.first_type self rp l = .ok o ∧
      OptRep TyRep o ((Typing.listBase P D KL).map Ty.elem) := by
  unfold plan.typing.forms.Typer.first_type
  obtain ⟨o, ho, hor⟩ := typ_list_base N self hI hD hl
  rw [ho]
  simp only [bind_ok]
  cases hL : Typing.listBase P D KL with
  | none =>
    rw [hL] at hor
    have := typ_optRep_none_r hor
    subst this
    exact ⟨none, by simp, trivial⟩
  | some E0 =>
    rw [hL] at hor
    obtain ⟨e0, rfl, her⟩ := typ_optRep_some' hor
    exact ⟨some (.Elem e0), by simp, her⟩

/-- `sum_type`, for the Boolean `numeric` that it computes first. -/
theorem typ_sum_rest (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {T : Elem}
    {e : ir.syntax.Elem} {l body : ir.syntax.Ty} {KL KB : Ty} {D : Nat} {bs : List Ty}
    {x y : Expr} (hI : PlanInputs rp ra P A) (hD : NatRep self.definition D) (her : ElemRep e T)
    (hl : TyRep l KL) (hb : TyRep body KB) (numeric : Bool)
    (hn : numeric = true ↔ (T = .number ∨ ∃ m, T = .measure m)) :
    ∃ o, (do
        let o ← plan.typing.Typer.list_base self rp l
        let b := core.option.Option.is_some o
        if b then
          if numeric then
            (do
              let b1 ← plan.typing.Typer.check self rp body (ir.syntax.Ty.Elem e)
              if b1 then
                (do
                  let b2 ← plan.typing.Typer.wf self rp (ir.syntax.Ty.Elem e)
                  if b2 then ok (some (ir.syntax.Ty.Elem e)) else ok none)
              else ok none)
          else ok none
        else ok none) = .ok o ∧
      OptRep TyRep o (Typing.comb P ⟨D, bs⟩ (.sum x y T) [KL, KB]) := by
  obtain ⟨o, ho, hor⟩ := typ_list_base N self hI hD hl
  rw [ho]
  simp only
  cases hL : Typing.listBase P D KL with
  | none =>
    rw [hL] at hor
    have := typ_optRep_none_r hor
    subst this
    exact ⟨none, by simp [core.option.Option.is_some], by simp [Typing.comb, hL, OptRep]⟩
  | some E0 =>
    rw [hL] at hor
    obtain ⟨e0, rfl, -⟩ := typ_optRep_some' hor
    simp only [core.option.Option.is_some]
    by_cases hnt : numeric = true
    · simp only [hnt, ↓reduceIte]
      obtain ⟨b1, hb1, hb1i⟩ := typ_check N self hI hD hb (W := .elem T) (w := .Elem e) her
      rw [hb1]
      simp only [bind_ok]
      obtain ⟨b2, hb2, hb2i⟩ := typ_wf N self (.Elem e) (T := .elem T) hI hD her
      by_cases h1 : b1 = true
      · simp only [h1, ↓reduceIte]
        rw [hb2]
        simp only [bind_ok]
        by_cases h2 : b2 = true
        · simp only [h2, ↓reduceIte]
          refine ⟨some (.Elem e), by simp, ?_⟩
          simp only [Typing.comb, hL]
          split_ifs with hh
          · exact her
          · exact absurd ⟨hn.mp hnt, hb1i.mp h1, hb2i.mp h2⟩ hh
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          refine ⟨none, by simp, ?_⟩
          simp only [Typing.comb, hL]
          split_ifs with hh
          · exact absurd (hb2i.mpr hh.2.2) h2
          · trivial
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        refine ⟨none, by simp, ?_⟩
        simp only [Typing.comb, hL]
        split_ifs with hh
        · exact absurd (hb1i.mpr hh.2.1) h1
        · trivial
    · simp only [hnt, Bool.false_eq_true, ↓reduceIte]
      refine ⟨none, by simp, ?_⟩
      simp only [Typing.comb, hL]
      split_ifs with hh
      · exact absurd (hn.mpr hh.1) hnt
      · trivial

theorem typ_sum_type (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {t : ir.syntax.Elem}
    {T : Elem} {l body : ir.syntax.Ty} {KL KB : Ty} {D : Nat} {bs : List Ty} {x y : Expr}
    (hI : PlanInputs rp ra P A) (hD : NatRep self.definition D) (ht : ElemRep t T)
    (hl : TyRep l KL) (hb : TyRep body KB) :
    ∃ o, plan.typing.forms.Typer.sum_type self rp t l body = .ok o ∧
      OptRep TyRep o (Typing.comb P ⟨D, bs⟩ (.sum x y T) [KL, KB]) := by
  unfold plan.typing.forms.Typer.sum_type
  obtain ⟨e, he, her⟩ := N.cloneElem _ _ ht
  rw [he]
  simp only [bind_ok]
  cases t <;> cases T
  all_goals try (exfalso; revert ht; simp [ElemRep]; done)
  · dsimp only
    simp only [bind_ok]
    exact typ_sum_rest N self (bs := bs) (x := x) (y := y) hI hD her hl hb false (by simp)
  · dsimp only
    simp only [bind_ok]
    exact typ_sum_rest N self (bs := bs) (x := x) (y := y) hI hD her hl hb true (by simp)
  · dsimp only
    simp only [bind_ok]
    exact typ_sum_rest N self (bs := bs) (x := x) (y := y) hI hD her hl hb false (by simp)
  · dsimp only
    simp only [bind_ok]
    exact typ_sum_rest N self (bs := bs) (x := x) (y := y) hI hD her hl hb true (by simp)
  · dsimp only
    simp only [bind_ok]
    exact typ_sum_rest N self (bs := bs) (x := x) (y := y) hI hD her hl hb false (by simp)
  · dsimp only
    simp only [bind_ok]
    exact typ_sum_rest N self (bs := bs) (x := x) (y := y) hI hD her hl hb false (by simp)
  · dsimp only
    simp only [bind_ok]
    exact typ_sum_rest N self (bs := bs) (x := x) (y := y) hI hD her hl hb false (by simp)

/-- `product_type`. -/
theorem typ_product_type (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer)
    {l body : ir.syntax.Ty} {KL KB : Ty} {D : Nat} {bs : List Ty} {x y : Expr}
    (hI : PlanInputs rp ra P A) (hD : NatRep self.definition D) (hl : TyRep l KL)
    (hb : TyRep body KB) :
    ∃ o, plan.typing.forms.Typer.product_type self rp l body = .ok o ∧
      OptRep TyRep o (Typing.comb P ⟨D, bs⟩ (.product x y) [KL, KB]) := by
  unfold plan.typing.forms.Typer.product_type
  obtain ⟨o, ho, hor⟩ := typ_list_base N self hI hD hl
  rw [ho]
  simp only [bind_ok]
  cases hL : Typing.listBase P D KL with
  | none =>
    rw [hL] at hor
    have := typ_optRep_none_r hor
    subst this
    exact ⟨none, by simp [core.option.Option.is_some], by simp [Typing.comb, hL, OptRep]⟩
  | some E0 =>
    rw [hL] at hor
    obtain ⟨e0, rfl, -⟩ := typ_optRep_some' hor
    simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte]
    rcases typ_elem_of_cases N hb with ⟨E, e, rfl, he, her⟩ | ⟨hn, he⟩
    · rw [he]
      simp only [bind_ok]
      cases e <;> cases E
      all_goals try (exfalso; revert her; simp [ElemRep]; done)
      · exact ⟨none, by simp, by simp [Typing.comb, hL, OptRep]⟩
      · exact ⟨some (.Elem .Number), by simp, by simp [Typing.comb, hL, OptRep, TyRep, ElemRep]⟩
      · exact ⟨none, by simp, by simp [Typing.comb, hL, OptRep]⟩
      · rename_i m M
        cases m <;> cases M
        all_goals try (exfalso; revert her; simp [ElemRep, MeasRep]; done)
        · exact ⟨some (.Elem (.Measure .Ratio)), by simp,
            by simp [Typing.comb, hL, OptRep, TyRep, ElemRep, MeasRep]⟩
        · exact ⟨none, by simp, by simp [Typing.comb, hL, OptRep]⟩
      · exact ⟨none, by simp, by simp [Typing.comb, hL, OptRep]⟩
      · exact ⟨none, by simp, by simp [Typing.comb, hL, OptRep]⟩
      · exact ⟨none, by simp, by simp [Typing.comb, hL, OptRep]⟩
    · rw [he]
      refine ⟨none, by simp, ?_⟩
      cases KB <;> simp_all [Typing.comb, OptRep]

end Lemma.Link
