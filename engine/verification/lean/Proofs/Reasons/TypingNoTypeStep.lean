module
public import Proofs.Plan.RankingKeyed
public import Proofs.Plan.TypingBinder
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
    {A : Annotations} (hI : PlanInputs rp ra P A) {dl : Nat}
    {members : eval.table.KeyTable} (hidx : KeyTableRep members (onTwo (memberAt rp)))
    (it : TItem) (ns : List Nat) (F : ItF P dl it ns)
    (stack : alloc.vec.Vec plan.typing_reasons.Pending) («at» : Usize)
    (pd : plan.typing_reasons.Pending) (hpd : stack.val[«at».val]? = some pd)
    (hrep : PendRep rp dl pd (it, ns))
    (hroom : stack.val.length + (TItem.kidItems P (it, ns)).length < Usize.max) :
    ExpansionReady members rp pd ∧
    Spec' (plan.typing_reasons.expand SC.directReports () members rp stack «at») (fun r =>
      ∃ b news, r.1 = .Ok b ∧ r.2.2.val = stack.val ++ news ∧
        List.Forall₂ (PendRep rp dl) news (TItem.kidItems P (it, ns)) ∧
        (b = true ↔ TItem.kidItems P (it, ns) ≠ [])) := by
  have hmax := nodeLimit_room.1
  have large := nodeLimit_large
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
    simp only [plan.typing_reasons.enqueue_parts,hparts,bind_ok]
    have hroom' : stack.val.length + (TItem.kidItems P (it, ns)).length < Usize.max := hroom
    constructor
    · refine ⟨n,hn,none,ho,?_⟩
      intro count length i inside expr read o call
      rw [hparts] at length
      cases ok_injective length
      have hi := (vec_len_lt parts i).mp inside
      rw [operand_read hids i (List.getElem?_eq_getElem hi)] at read
      cases ok_injective read
      have rel : List.Forall₂ (ExprRep rp.exprs.nodes.val) (ids parts) it.e.parts := by
        rw [hids]; exact hprts
      obtain ⟨x,hit,rep⟩ := Lemma.Ir.forall₂_getElem? rel
        (a := (parts.val[i.val]).val) (i := i.val)
        (by unfold ids; rw [List.getElem?_map,List.getElem?_eq_getElem hi]; rfl)
      obtain ⟨child,atChild,fit⟩ := Lemma.Ir.Typing.fits_part F.fit hit
      obtain ⟨o',direct,writes,_⟩ := least_operand hI (index := some members)
        (by intro t h; cases h; exact hidx) pd.scope parts.val[i.val] F.wf hrep.2.1 rep
        ⟨child,fit,lt_trans (part_size_lt atChild) F.sz⟩ (by have := F.bl; omega)
      change plan.typing.least_in (some members) rp pd.scope none parts.val[i.val] = _ at direct
      rw [direct] at call
      cases ok_injective call
      exact writes
    refine Spec'.bind (expand_plain_loop hI hidx it ns F hb stack «at» pd hpd hrep n parts hids
      (by rw [hids]; exact hprts) hroom') ?_
    rintro ⟨r,⟨⟩,stack1⟩ ⟨hr,news, hs1, hnews⟩
    simp only at hr hs1
    subst r
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    refine Spec'.of_ok ⟨_, news, rfl, hs1, hnews, ?_⟩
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
    have hsc : ScopeRep pd.scope it.Γ := hrep.2.1
    have hroom' : stack.val.length + (TItem.kidItems P (it, ns)).length < Usize.max := hroom
    obtain ⟨o1,operandCall,operandWrites,hnone,hsome⟩ := least_operand hI (index := some members) (by rintro t ht; cases ht; exact hidx) pd.scope l F.wf hsc hxa ⟨a0, hfa0, hsz0⟩
      (by have := F.bl; omega)
    change plan.typing.least_in (some members) rp pd.scope none l = ok o1 at operandCall
    have operandReady : OperandWrites members rp pd.scope none l := by
      intro result call
      rw [operandCall] at call
      cases ok_injective call
      exact operandWrites
    simp only [plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.infer,
      operandCall,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    cases o1 with
    | none =>
      constructor
      · exact ⟨n,hn,some (l,b),ho,operandReady,by simp [operandCall]⟩
      have hl : ¬ Typed.Has P it.Γ x := hnone.mp (by simp [core.option.Option.is_none])
      have hkids := kids_body_operand P it hb ha hl
      have hkl : TItem.kidItems P (it, ns) = [(⟨x, a0, it.Γ, it.alive⟩, ns ++ [0])] := by
        unfold TItem.kidItems; rw [hkids]; rfl
      rw [hkl] at hroom'
      obtain ⟨stack1,path,push,hpath,hst1⟩ := push_child_spec stack «at» 0#usize l pd.scope none pd.alive pd hpd
        (by simp at hroom'; omega) hpl (rkB_copy_scope pd.scope)
      simp only [push,uncurry,bind_ok]
      have h0n : NatRep 0#usize 0 := ⟨rfl, by unfold nameLimit; omega⟩
      refine Spec'.of_ok ⟨_, [mkPend l pd.scope path pd.alive], rfl, hst1, ?_, ?_⟩
      · rw [hkl]
        exact List.Forall₂.cons ⟨hxa, hsc, F.def_, pathRep_snoc hrep.2.2.2.1 hpath h0n,
          hrep.2.2.2.2⟩ List.Forall₂.nil
      · rw [len_gt_iff stack stack1 [mkPend l pd.scope path pd.alive] hst1, hkl]
        simp
    | some operand =>
      obtain ⟨T, hTr, hLeast⟩ := hsome operand rfl
      have hl : Typed.Has P it.Γ x := by
        by_contra hh
        exact absurd (hnone.mpr hh) (by simp [core.option.Option.is_none])
      obtain ⟨o2, ho2, hmo⟩ := spec_imp_exists
        (rk_list_element_least (l := x) F.wf (some operand) ⟨T, hTr, hLeast⟩)
      dsimp only
      rw [ho2]
      simp only [bind_ok]
      cases o2 with
      | none =>
        constructor
        · refine ⟨n,hn,some (l,b),ho,operandReady,?_⟩
          intro op eq
          rw [operandCall] at eq
          cases Option.some.inj (ok_injective eq)
          simp [ho2]
        have hno : ¬ ∃ E, Typed.LeastElem P it.Γ x E := fun ⟨E, h⟩ => hmo E h
        have hkids := kids_body_nobase P it hb ha hl hno
        have hkl : TItem.kidItems P (it, ns) = [] := by
          unfold TItem.kidItems; rw [hkids]; rfl
        refine Spec'.of_ok ⟨_, [], rfl, by simp, ?_, ?_⟩
        · rw [hkl]; exact List.Forall₂.nil
        · rw [hkl]; simp
      | some base =>
        obtain ⟨E, hEr, hLE⟩ := hmo
        have hEwf : Elem.WF P it.Γ.definition E := Typing.Typed.wf hLE.1 F.wf
        have cap : pd.scope.binders.val.length + 1 ≤ Usize.max := by
          have := F.bl
          rw [hsc.2.length_eq]
          omega
        obtain ⟨inner1,pushed,hdef,bs⟩ := rkB_push_scope pd.scope (ir.syntax.Ty.Elem base) cap
        have hΓwf : Scope.WF P (it.Γ.push (.elem E)) := Typing.scopeWF_push F.wf hEwf
        have hsc1 : ScopeRep inner1 (it.Γ.push (.elem E)) :=
          ⟨by rw [hdef]; exact hsc.1, by rw [bs]; exact .cons hEr hsc.2⟩
        obtain ⟨o3,bodyCall,bodyWrites,hnone3,_⟩ := least_operand hI (index := some members) (by rintro t ht; cases ht; exact hidx) inner1 b hΓwf hsc1 hyb ⟨a1, hfa1, hsz1⟩
          (by have := F.bl; simp only [Scope.push, List.length_cons]; omega)
        have innerCall := (least_in_some hdef bs (some members) rp b).trans bodyCall
        constructor
        · refine ⟨n,hn,some (l,b),ho,operandReady,?_⟩
          intro op eq
          rw [operandCall] at eq
          cases Option.some.inj (ok_injective eq)
          intro base' eq
          rw [ho2] at eq
          cases Option.some.inj (ok_injective eq)
          intro result call
          rw [innerCall] at call
          cases ok_injective call
          exact PlanRoom.input_head hdef bs bodyWrites
        simp only [innerCall,bind_ok,uncurry]
        by_cases hb3 : core.option.Option.is_none o3 = true
        · simp only [hb3, ↓reduceIte]
          have hnh : ¬ Typed.Has P (it.Γ.push (.elem E)) y := hnone3.mp hb3
          have hkids := kids_body_untyped P it hb ha hl hLE hnh
          have hkl : TItem.kidItems P (it, ns) = [(⟨y, a1, it.Γ.push (.elem E), it.alive⟩,
              ns ++ [1])] := by
            unfold TItem.kidItems; rw [hkids]; rfl
          rw [hkl] at hroom'
          obtain ⟨stack1,path,push,hpath,hst1⟩ := push_child_spec stack «at» 1#usize b inner1 (some (.Elem base)) pd.alive pd hpd
            (by simp at hroom'; omega) hpl pushed
          simp only [push,uncurry,bind_ok]
          have h1n : NatRep 1#usize 1 := ⟨rfl, by unfold nameLimit; omega⟩
          have hnm : pd.alive = it.alive := hrep.2.2.2.2
          refine Spec'.of_ok ⟨_, [mkPend b inner1 path pd.alive], rfl, hst1, ?_, ?_⟩
          · rw [hkl]
            exact List.Forall₂.cons ⟨hyb, hsc1, F.def_, pathRep_snoc hrep.2.2.2.1 hpath h1n, hnm⟩
              List.Forall₂.nil
          · rw [len_gt_iff stack stack1 [mkPend b inner1 path pd.alive] hst1, hkl]
            simp
        · simp only [hb3, Bool.false_eq_true, ↓reduceIte]
          have hnh : Typed.Has P (it.Γ.push (.elem E)) y := by
            by_contra hh
            exact hb3 (hnone3.mpr hh)
          have hkids := kids_body_typed P it hb ha hl hLE hnh
          have hkl : TItem.kidItems P (it, ns) = [] := by
            unfold TItem.kidItems; rw [hkids]; rfl
          refine Spec'.of_ok ⟨_, [], rfl, by simp, ?_, ?_⟩
          · rw [hkl]; exact List.Forall₂.nil
          · rw [hkl]; simp

end Lemma.Link
