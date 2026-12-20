module
public import Proofs.Plan.TypingRustForms6

/-! `append` of `Typer::combine`: `join_elems` and `append_type`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link

open Classical

/-- The union of two sets of definitions as an instance type, when it is not empty. -/
noncomputable def unionRes (x y : Finset Nat) : Option Elem :=
  if (x ∪ y).Nonempty then some (.inst (x ∪ y)) else none

theorem typ_union_step (N : TypesNeeds) {x y : alloc.vec.Vec Usize} {sx sy : Finset Nat}
    (hx : SetRep x sx) (hy : SetRep y sy) :
    ∃ o, (do
        let u ← plan.types.union_sets (alloc.vec.Vec.deref x) (alloc.vec.Vec.deref y)
        let b ← alloc.vec.Vec.is_empty u
        if b = true then ok none else ok (some (ir.syntax.Elem.Inst u))) = .ok o ∧
      OptRep ElemRep o (unionRes sx sy) := by
  obtain ⟨u, hu, hur⟩ := N.unionSets x y sx sy hx hy
  rw [hu]
  simp only [bind_tc_ok, alloc.vec.Vec.is_empty]
  by_cases hne : u.length = 0
  · simp only [hne, decide_true, ↓reduceIte]
    refine ⟨none, rfl, ?_⟩
    have : ¬ (sx ∪ sy).Nonempty := by
      obtain ⟨_, _, h⟩ := hur
      rw [h]
      have : u.val = [] := List.length_eq_zero_iff.mp hne
      simp [ids, this]
    simp [unionRes, this, OptRep]
  · simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨some (.Inst u), rfl, ?_⟩
    have : (sx ∪ sy).Nonempty := by
      obtain ⟨_, _, h⟩ := hur
      rw [h]
      cases hl : u.val with
      | nil => exact absurd (by simpa [alloc.vec.Vec.length] using hl) hne
      | cons a t => exact ⟨a.val, by simp [ids, hl]⟩
    simp only [unionRes, this, ↓reduceIte, OptRep]
    exact hur

theorem typ_join_elems (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {D : Nat}
    (hI : PlanInputs rp ra P A) (hD : NatRep self.definition D) {ea eb : ir.syntax.Elem}
    {EA EB : Elem} (hea : ElemRep ea EA) (heb : ElemRep eb EB) :
    ∃ o, plan.typing.forms.Typer.join_elems self rp ea eb = .ok o ∧
      OptRep ElemRep o (Typing.joinElems P D EA EB) := by
  unfold plan.typing.forms.Typer.join_elems
  obtain ⟨o, ho, hor⟩ := N.instDefs _ _ hea
  rw [ho]
  simp only [bind_ok]
  obtain ⟨o1, ho1, hor1⟩ := N.instDefs _ _ heb
  rw [ho1]
  simp only [bind_ok]
  cases o with
  | none =>
    cases o1 with
    | none =>
      obtain ⟨b, hb, hbi⟩ := N.sameElem _ _ _ _ hea heb
      rw [hb]
      simp only [bind_ok]
      by_cases hbt : b = true
      · have hEq := hbi.mp hbt
        subst hEq
        simp only [hbt, ↓reduceIte]
        obtain ⟨e, he, her⟩ := N.cloneElem _ _ hea
        rw [he]
        simp only [bind_ok]
        refine ⟨some e, rfl, ?_⟩
        simp only [Typing.joinElems, hor, ↓reduceIte]
        exact her
      · have : ¬ EA = EB := fun h => hbt (hbi.mpr h)
        simp only [hbt, Bool.false_eq_true, ↓reduceIte]
        exact ⟨none, rfl, by simp [Typing.joinElems, hor, hor1, this, OptRep]⟩
    | some y =>
      obtain ⟨sy, hsy, -⟩ := hor1
      exact ⟨none, rfl, by simp [Typing.joinElems, hor, hsy, OptRep]⟩
  | some x =>
    obtain ⟨sx, hsx, hxr⟩ := hor
    cases o1 with
    | none =>
      exact ⟨none, rfl, by simp [Typing.joinElems, hsx, hor1, OptRep]⟩
    | some y =>
      obtain ⟨sy, hsy, hyr⟩ := hor1
      cases ea <;> cases EA <;> cases eb <;> cases EB
      all_goals try (exfalso; revert hea; simp [ElemRep]; done)
      all_goals try (exfalso; revert heb; simp [ElemRep]; done)
      all_goals try (exfalso; revert hsx; simp [Elem.instDefs]; done)
      all_goals try (exfalso; revert hsy; simp [Elem.instDefs]; done)
      · simp only [Elem.instDefs, Option.some.injEq] at hsx hsy
        subst hsx hsy
        dsimp only
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨o', ho', hor'⟩ := typ_union_step N hxr hyr
        refine ⟨o', ho', ?_⟩
        simpa [Typing.joinElems, Elem.instDefs, unionRes] using hor'
      · simp only [Elem.instDefs, Option.some.injEq] at hsx hsy
        subst hsx hsy
        dsimp only
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨o', ho', hor'⟩ := typ_union_step N hxr hyr
        refine ⟨o', ho', ?_⟩
        simpa [Typing.joinElems, Elem.instDefs, unionRes] using hor'
      · simp only [Elem.instDefs, Option.some.injEq] at hsx hsy
        subst hsx hsy
        dsimp only
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨o', ho', hor'⟩ := typ_union_step N hxr hyr
        refine ⟨o', ho', ?_⟩
        simpa [Typing.joinElems, Elem.instDefs, unionRes] using hor'
      · simp only [Elem.instDefs, Option.some.injEq] at hsx hsy
        subst hsx hsy
        dsimp only
        rename_i a1 dl1 a2 dl2
        have hrow : a1 = a2 ↔ dl1 = dl2 := typ_natrep_eq ⟨hea.1, lt_of_lt_of_le hea.2 nodeLimit_room.2⟩ ⟨heb.1, lt_of_lt_of_le heb.2 nodeLimit_room.2⟩
        have hlift : (lift (core.cmp.impls.PartialEqUsize.eq a1 a2) : Result Bool) =
            ok (decide (a1 = a2)) := rfl
        rw [hlift]
        simp only [bind_ok]
        obtain ⟨o', ho', hor'⟩ := typ_union_step N hxr hyr
        by_cases hdd : a1 = a2
        · subst hdd
          have hdl : dl1 = dl2 := hrow.mp rfl
          subst hdl
          simp only [decide_true, ↓reduceIte]
          obtain ⟨b, hb, hbi⟩ := typ_wf_elem N self (ir.syntax.Elem.Row a1) (E := .row dl1) hI hD hea
          rw [hb]
          simp only [bind_ok]
          by_cases hbt : b = true
          · simp only [hbt, ↓reduceIte]
            obtain ⟨e, he, her⟩ := N.cloneElem _ _ hea
            rw [he]
            simp only [bind_ok]
            refine ⟨some e, rfl, ?_⟩
            have hj : Typing.joinElems P D (.row dl1) (.row dl1) = some (.row dl1) := by
              simp [Typing.joinElems, Elem.instDefs, hbi.mp hbt]
            rw [hj]; exact her
          · have hwf : ¬ Elem.WF P D (.row dl1) := fun h => hbt (hbi.mpr h)
            simp only [hbt, Bool.false_eq_true, ↓reduceIte]
            refine ⟨o', ?_, ?_⟩
            · exact ho'
            · have hj : Typing.joinElems P D (.row dl1) (.row dl1) = unionRes {dl1} {dl1} := by
                simp [Typing.joinElems, Elem.instDefs, hwf, unionRes]
              rw [hj]; exact hor'
        · have hdl : ¬ dl1 = dl2 := fun h => hdd (hrow.mpr h)
          simp only [hdd, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine ⟨o', ho', ?_⟩
          have hj : Typing.joinElems P D (.row dl1) (.row dl2) = unionRes {dl1} {dl2} := by
            have hdl' : dl2 ≠ dl1 := fun h => hdl h.symm
            simp [Typing.joinElems, Elem.instDefs, hdl', unionRes]
          rw [hj]; exact hor'

theorem typ_append_type (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {a b : ir.syntax.Ty}
    {KA KB : Ty} {D : Nat} (hI : PlanInputs rp ra P A) (hD : NatRep self.definition D)
    (ha : TyRep a KA) (hb : TyRep b KB) :
    ∃ o, plan.typing.forms.Typer.append_type self rp a b = .ok o ∧
      OptRep TyRep o (Typing.appendTy P D KA KB) := by
  unfold plan.typing.forms.Typer.append_type
  obtain ⟨oa, hoa, hora⟩ := typ_list_base N self hI hD ha
  rw [hoa]
  simp only [bind_ok]
  obtain ⟨ob, hob, horb⟩ := typ_list_base N self hI hD hb
  rw [hob]
  simp only [bind_ok]
  cases hLa : Typing.listBase P D KA with
  | none =>
    rw [hLa] at hora
    have := typ_optRep_none_r hora
    subst this
    exact ⟨none, by simp, by simp [Typing.appendTy, hLa, OptRep]⟩
  | some EA =>
    rw [hLa] at hora
    obtain ⟨ea, rfl, hear⟩ := typ_optRep_some' hora
    cases hLb : Typing.listBase P D KB with
    | none =>
      rw [hLb] at horb
      have := typ_optRep_none_r horb
      subst this
      exact ⟨none, by simp, by simp [Typing.appendTy, hLa, hLb, OptRep]⟩
    | some EB =>
      rw [hLb] at horb
      obtain ⟨eb, rfl, hebr⟩ := typ_optRep_some' horb
      simp only
      obtain ⟨j, hj, hjr⟩ := typ_join_elems N self hI hD hear hebr
      rw [hj]
      simp only [bind_ok]
      cases hJ : Typing.joinElems P D EA EB with
      | none =>
        rw [hJ] at hjr
        have := typ_optRep_none_r hjr
        subst this
        exact ⟨none, by simp, by simp [Typing.appendTy, hLa, hLb, hJ, OptRep]⟩
      | some E =>
        rw [hJ] at hjr
        obtain ⟨e, rfl, her⟩ := typ_optRep_some' hjr
        simp only
        obtain ⟨c, hc, hci⟩ := typ_wf_elem N self e hI hD her
        rw [hc]
        simp only [bind_ok]
        by_cases hct : c = true
        · simp only [hct, ↓reduceIte]
          refine ⟨some (.List e), rfl, ?_⟩
          simp only [Typing.appendTy, hLa, hLb, hJ, hci.mp hct, ↓reduceIte]
          exact her
        · have : ¬ E.WF P D := fun h => hct (hci.mpr h)
          simp only [hct, Bool.false_eq_true, ↓reduceIte]
          exact ⟨none, rfl, by simp [Typing.appendTy, hLa, hLb, hJ, this, OptRep]⟩

end Lemma.Link
