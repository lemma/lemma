module
public import Proofs.Reasons.TypingNoTypeExpand
public import Proofs.Plan.TypingRustFinal
public import Proofs.Plan.OccRep

/-! `expand` of `engine/src/core/plan/typing_reasons.rs` against `TItem.kidItems`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

theorem len_gt_iff (s s1 : alloc.vec.Vec plan.typing_reasons.Pending)
    (news : List plan.typing_reasons.Pending) (h : s1.val = s.val ++ news) :
    decide (alloc.vec.Vec.len s1 > alloc.vec.Vec.len s) = true ↔ news ≠ [] := by
  have h1 : (alloc.vec.Vec.len s1).val = s1.val.length := by simp
  have h2 : (alloc.vec.Vec.len s).val = s.val.length := by simp
  have h3 : s1.val.length = s.val.length + news.length := by rw [h]; simp
  rw [decide_eq_true_iff]
  constructor
  · intro hh hn
    subst hn
    have : (alloc.vec.Vec.len s).val < (alloc.vec.Vec.len s1).val := hh
    simp at h3
    omega
  · intro hn
    have : 0 < news.length := List.length_pos_iff.mpr hn
    show (alloc.vec.Vec.len s).val < (alloc.vec.Vec.len s1).val
    omega

theorem ne_nil_iff_of_forall₂ {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) : l ≠ [] ↔ m ≠ [] := by
  cases h <;> simp

/-- `expand` pushes exactly the children of the item. -/
theorem expand_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hI : PlanInputs rp ra P A) {dl : Nat} (d : Usize) (hd : NatRep d dl)
    (typer : plan.typing.Typer) (htyp : NatRep typer.definition dl)
    (it : TItem) (ns : List Nat) (F : ItF P dl it ns)
    (stack : alloc.vec.Vec plan.typing_reasons.Pending) («at» : Usize)
    (pd : plan.typing_reasons.Pending) (hpd : stack.val[«at».val]? = some pd)
    (hrep : PendRep rp dl pd (it, ns))
    (hroom : stack.val.length + (TItem.kidItems P (it, ns)).length < Usize.max) :
    Spec' (plan.typing_reasons.expand rp typer d stack «at») (fun r =>
      ∃ news, r.2.val = stack.val ++ news ∧
        List.Forall₂ (PendRep rp dl) news (TItem.kidItems P (it, ns)) ∧
        (r.1 = true ↔ TItem.kidItems P (it, ns) ≠ [])) := by
  have hmax := nodeLimit_room.1
  have large := nodeLimit_large
  have hNd := tyDec_tmNeeds
  have hcl := hNd.types.cloneTy
  have hatl : «at».val < stack.val.length := (List.getElem?_eq_some_iff.mp hpd).1
  have hpd' : stack.val[«at».val] = pd := (List.getElem?_eq_some_iff.mp hpd).2
  obtain ⟨n, hn⟩ := Lemma.Link.ExprRep.node hrep.1
  obtain ⟨o, ho, hmatch⟩ := ExprRep.body_op_rep hrep.1 hn
  have hexl : pd.expr.val < rp.exprs.nodes.val.length := (List.getElem?_eq_some_iff.mp hn).1
  have hn' : rp.exprs.nodes.val[pd.expr.val] = n := (List.getElem?_eq_some_iff.mp hn).2
  have hprts := ExprRep.parts_rep hrep.1 hn
  have hpl : pd.path.val.length < Usize.max := by
    have : pd.path.val.length = ns.length :=
      (hrep.2.2.2.1 : List.Forall₂ NatRep pd.path.val ns).length_eq
    have h2 := F.nl
    have hnr := nodeLimit_room
    have hnl := nodeLimit_large
    omega
  unfold plan.typing_reasons.expand
  rw [Lemma.Link.Meas.vindex_eq stack «at» hatl, hpd']
  simp only [bind_ok]
  rw [Lemma.Link.Meas.vindex_eq rp.exprs.nodes pd.expr hexl, hn']
  simp only [bind_ok]
  refine Spec'.bind (copy_binders_spec hcl (alloc.vec.Vec.deref pd.binders) it.Γ.binders
    (by rw [Lemma.Proofs.deref_val]; exact hrep.2.1)) ?_
  intro v hv
  rw [ho]
  simp only [bind_ok]
  cases o with
  | none =>
    have hb : it.e.bodyOp? = none := by
      cases hh : it.e.bodyOp? with
      | none => rfl
      | some q => rw [hh] at hmatch; exact hmatch.elim
    have hnl : (nodeParts n).length ≤ Usize.max := by
      have h1 : (nodeParts n).length = it.e.parts.length := hprts.length_eq
      have h2 := F.parts_lt
      have hnr := nodeLimit_room
      have hnl := nodeLimit_large
      omega
    obtain ⟨parts, hparts, hids⟩ := operand_view n hnl
    rw [hparts]
    simp only [bind_ok]
    have hroom' : stack.val.length + (TItem.kidItems P (it, ns)).length < Usize.max := hroom
    refine Spec'.bind (expand_plain_loop hI d hd it ns F hb stack «at» pd hpd hrep v hv n parts hids
      (by rw [hids]; exact hprts) hroom') ?_
    rintro stack1 ⟨news, hs1, hnews⟩
    refine Spec'.of_ok ⟨news, hs1, hnews, ?_⟩
    have := len_gt_iff stack stack1 news hs1
    rw [this]
    exact ne_nil_iff_of_forall₂ hnews
  | some p1 =>
    obtain ⟨l, b⟩ := p1
    obtain ⟨x, y, hb⟩ : ∃ x y, it.e.bodyOp? = some (x, y) := by
      cases hh : it.e.bodyOp? with
      | none => rw [hh] at hmatch; exact hmatch.elim
      | some q => exact ⟨q.1, q.2, rfl⟩
    rw [hb] at hmatch
    obtain ⟨hnp, hxa, hyb⟩ := hmatch
    have hpe := Lemma.Ir.Expr.parts_of_bodyOp hb
    obtain ⟨a0, a1, ha, hfa0, hfa1⟩ := fits_two F.fit hpe
    have hsz0 : a0.size < nodeLimit := by
      have := part_size_lt (a := it.a) (a' := a0) (i := 0) (by rw [ha]; rfl)
      have := F.sz
      omega
    have hsz1 : a1.size < nodeLimit := by
      have := part_size_lt (a := it.a) (a' := a1) (i := 1) (by rw [ha]; rfl)
      have := F.sz
      omega
    have hsc : ScopeRep { definition := d, binders := v } it.Γ := scopeRep_of hd F.def_ hv
    have hroom' : stack.val.length + (TItem.kidItems P (it, ns)).length < Usize.max := hroom
    refine Spec'.bind (least_type_none hI _ _ F.wf hsc hxa ⟨a0, hfa0, hsz0⟩
      (by have := F.bl; omega)) ?_
    rintro o1 ⟨hnone, hsome⟩
    cases o1 with
    | none =>
      have hl : ¬ Typed.Has P it.Γ x := hnone.mp (by simp [core.option.Option.is_none])
      have hkids := kids_body_operand P it hb ha hl
      have hkl : TItem.kidItems P (it, ns) = [(⟨x, a0, it.Γ, it.alive⟩, ns ++ [0])] := by
        unfold TItem.kidItems; rw [hkids]; rfl
      rw [hkl] at hroom'
      refine Spec'.bind (copy_binders_spec hcl (alloc.vec.Vec.deref pd.binders) it.Γ.binders
        (by rw [Lemma.Proofs.deref_val]; exact hrep.2.1)) ?_
      intro bs' hbs'
      refine Spec'.bind (push_child_spec stack «at» 0#usize l bs' pd.alive pd hpd
        (by simp at hroom'; omega) hpl) ?_
      rintro stack1 ⟨path, hpath, hst1⟩
      have h0n : NatRep 0#usize 0 := ⟨rfl, by unfold nameLimit; omega⟩
      refine Spec'.of_ok ⟨[mkPend l bs' path pd.alive], hst1, ?_, ?_⟩
      · rw [hkl]
        exact List.Forall₂.cons ⟨hxa, hbs', F.def_, pathRep_snoc hrep.2.2.2.1 hpath h0n,
          hrep.2.2.2.2⟩ List.Forall₂.nil
      · rw [len_gt_iff stack stack1 [mkPend l bs' path pd.alive] hst1, hkl]
        simp
    | some operand =>
      obtain ⟨T, hTr, hLeast⟩ := hsome operand rfl
      have hl : Typed.Has P it.Γ x := by
        by_contra hh
        exact absurd (hnone.mpr hh) (by simp [core.option.Option.is_none])
      obtain ⟨o2, ho2, hmo⟩ := hNd.listBase rp ra P A typer operand T dl hI htyp hTr
      dsimp only
      rw [ho2]
      simp only [bind_ok]
      cases o2 with
      | none =>
        have hno := no_leastElem_of_listBase_none F.wf hLeast (by rw [F.def_]; exact hmo)
        have hkids := kids_body_nobase P it hb ha hl hno
        have hkl : TItem.kidItems P (it, ns) = [] := by
          unfold TItem.kidItems; rw [hkids]; rfl
        refine Spec'.of_ok ⟨[], by simp, ?_, ?_⟩
        · rw [hkl]; exact List.Forall₂.nil
        · rw [hkl]; simp
      | some base =>
        obtain ⟨E, hEr, hlb⟩ := hmo
        have hlb' : Typing.listBase P it.Γ.definition T = some E := by rw [F.def_]; exact hlb
        have hLE := Typed.leastElem_of_listBase F.wf hLeast hlb'
        have hEwf : Elem.WF P it.Γ.definition E :=
          listBase_wf (Typing.Typed.wf hLeast.1 F.wf) hlb'
        refine Spec'.bind (Spec'.push (alloc.vec.Vec.new ir.syntax.Ty) (ir.syntax.Ty.Elem base)
          (by simp [alloc.vec.Vec.new]; omega)) ?_
        intro inner hinner
        have hin : List.Forall₂ TyRep inner.val [Ty.elem E] := by
          rw [hinner]; exact List.Forall₂.cons hEr List.Forall₂.nil
        have hbl1 : inner.val.length + it.Γ.binders.length < Usize.max := by
          have := F.bl
          have h1 : inner.val.length = 1 := by rw [hinner]; simp [alloc.vec.Vec.new]
          have hnr := nodeLimit_room
          have hnl := nodeLimit_large
          omega
        refine Spec'.bind (expand_loop1_spec hcl stack «at» pd hpd it.Γ.binders hrep.2.1 inner
          [Ty.elem E] hin hbl1) ?_
        intro inner1 hinner1
        refine Spec'.bind (copy_binders_spec hcl (alloc.vec.Vec.deref inner1)
          ([Ty.elem E] ++ it.Γ.binders) (by rw [Lemma.Proofs.deref_val]; exact hinner1)) ?_
        intro v1 hv1
        have hΓwf : Scope.WF P (it.Γ.push (.elem E)) := Typing.scopeWF_push F.wf hEwf
        have hsc1 : ScopeRep { definition := d, binders := v1 } (it.Γ.push (.elem E)) :=
          scopeRep_of (Γ := it.Γ.push (.elem E)) hd F.def_ hv1
        refine Spec'.bind (least_type_none hI _ _ hΓwf hsc1 hyb ⟨a1, hfa1, hsz1⟩
          (by have := F.bl; simp only [Scope.push, List.length_cons]; omega)) ?_
        rintro o3 ⟨hnone3, -⟩
        by_cases hb3 : core.option.Option.is_none o3 = true
        · simp only [hb3, ↓reduceIte]
          have hnh : ¬ Typed.Has P (it.Γ.push (.elem E)) y := hnone3.mp hb3
          have hkids := kids_body_untyped P it hb ha hl hLE hnh
          have hkl : TItem.kidItems P (it, ns) = [(⟨y, a1, it.Γ.push (.elem E), it.alive⟩,
              ns ++ [1])] := by
            unfold TItem.kidItems; rw [hkids]; rfl
          rw [hkl] at hroom'
          refine Spec'.bind (push_child_spec stack «at» 1#usize b inner1 pd.alive pd hpd
            (by simp at hroom'; omega) hpl) ?_
          rintro stack1 ⟨path, hpath, hst1⟩
          have h1n : NatRep 1#usize 1 := ⟨rfl, by unfold nameLimit; omega⟩
          have hnm : pd.alive = it.alive := hrep.2.2.2.2
          refine Spec'.of_ok ⟨[mkPend b inner1 path pd.alive], hst1, ?_, ?_⟩
          · rw [hkl]
            exact List.Forall₂.cons ⟨hyb, hinner1, F.def_, pathRep_snoc hrep.2.2.2.1 hpath h1n, hnm⟩
              List.Forall₂.nil
          · rw [len_gt_iff stack stack1 [mkPend b inner1 path pd.alive] hst1, hkl]
            simp
        · simp only [hb3, Bool.false_eq_true, ↓reduceIte, bind_ok]
          have hnh : Typed.Has P (it.Γ.push (.elem E)) y := by
            by_contra hh
            exact hb3 (hnone3.mpr hh)
          have hkids := kids_body_typed P it hb ha hl hLE hnh
          have hkl : TItem.kidItems P (it, ns) = [] := by
            unfold TItem.kidItems; rw [hkids]; rfl
          refine Spec'.of_ok ⟨[], by simp, ?_, ?_⟩
          · rw [hkl]; exact List.Forall₂.nil
          · rw [hkl]; simp

end Lemma.Link
