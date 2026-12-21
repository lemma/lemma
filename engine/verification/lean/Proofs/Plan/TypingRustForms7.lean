module
public import Proofs.Plan.TypingRustForms6
public import Proofs.Plan.BinderLayout

/-! `append` of `Typer::combine`: `join_elems` and `append_type`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link

open Classical

/-- The union of two sets of definitions as an instance type, when it is not empty. -/
noncomputable def unionRes (x y : Finset Nat) : Option Elem :=
  if (x ∪ y).Nonempty then some (.inst (x ∪ y)) else none

theorem instance_count {v : alloc.vec.Vec Usize} {ds : Finset Nat} (h : SetRep v ds) :
    v.val.length ≤ nodeLimit := by
  have within : ds ⊆ Finset.range nodeLimit := by
    intro x hx
    rw [h.2.2] at hx
    exact Finset.mem_range.mpr (h.2.1 x (List.mem_toFinset.mp hx))
  rw [BinderStorage.ids_length h]
  simpa using Finset.card_le_card within

theorem join_capacity {a b : alloc.vec.Vec Usize} {A B : Finset Nat}
    (ha : SetRep a A) (hb : SetRep b B) :
    a.val.length + b.val.length ≤ Usize.max ∧
    (A ∪ B).card ≤ a.val.length + b.val.length := by
  constructor
  · have := instance_count ha
    have := instance_count hb
    have := nodeLimit_room.1
    omega
  · rw [BinderStorage.ids_length ha,BinderStorage.ids_length hb]
    exact Finset.card_union_le A B

theorem merged_capacity {a b out : alloc.vec.Vec Usize} {A B : Finset Nat}
    (ha : SetRep a A) (hb : SetRep b B) (h : SetRep out (A ∪ B)) :
    out.val.length ≤ a.val.length + b.val.length := by
  rw [BinderStorage.ids_length h]
  exact (join_capacity ha hb).2

open plan.occurrences.Direct.Insts

abbrev directJoined := plan.typing.forms.Typer.joined_instances
  (Lemma_irPlanPremisesTableBuffer Usize)

theorem typ_union_step (N : TypesNeeds) {x y : alloc.vec.Vec Usize} {sx sy : Finset Nat}
    (hx : SetRep x sx) (hy : SetRep y sy) :
    ∃ o, directJoined x.deref y.deref () = ok (.Ok o,()) ∧
      OptRep ElemRep o (unionRes sx sy) := by
  obtain ⟨u, hu, hur⟩ := N.unionSets x y sx sy hx hy
  have room := (join_capacity hx hy).1
  obtain ⟨n,add,-⟩ := spec_imp_exists (Usize.add_spec (x := x.deref.len) (y := y.deref.len)
    (by simpa using room))
  unfold plan.types.union_sets at hu
  unfold directJoined plan.typing.forms.Typer.joined_instances
  simp only [add,bind_ok,uncurry,
    Lemma_irPlanPremisesTableBuffer.fresh,core.result.Result.Insts.CoreOpsTry.branch,hu,alloc.vec.Vec.is_empty]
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

theorem one_definition (d : Usize) (D : Nat) (h : d.val = D ∧ D < nodeLimit) :
    ∃ v, SetRep v {D} ∧ (Array.make 1#usize [d]).to_slice = v.deref := by
  obtain ⟨v,hv,rep⟩ := TypesSingle_proof d D h
  obtain ⟨w,hw,contents⟩ := spec_imp_exists (Meas.single_spec d)
  rw [hv] at hw
  cases ok_injective hw
  refine ⟨v,rep,?_⟩
  apply Slice.ext
  simp [Array.to_slice,contents]

abbrev directJoin := plan.typing.forms.Typer.join_elems (Lemma_irPlanPremisesTableBuffer Usize)

theorem scalar_join {ea eb : ir.syntax.Elem} {EA EB : Elem}
    (N : TypesNeeds) (P : Program) (D : Nat) (hea : ElemRep ea EA) (heb : ElemRep eb EB)
    (h : EA.instDefs = none ∨ EB.instDefs = none) :
    ∃ o, (do
      let same ← ir.syntax.same_elem ea eb
      if same then ok (.Ok (some ea),()) else ok (.Ok none,()) :
        CopyTrace.Call (Option ir.syntax.Elem) Unit) = ok (.Ok o,()) ∧
      OptRep ElemRep o (Typing.joinElems P D EA EB) := by
  obtain ⟨b,hb,iff⟩ := N.sameElem _ _ _ _ hea heb
  simp only [hb,bind_ok]
  cases b with
  | true =>
    have eq := iff.mp rfl
    subst EB
    have absent := h.elim id id
    exact ⟨some ea,rfl,by simpa [Typing.joinElems,absent,OptRep] using hea⟩
  | false =>
    have ne : EA ≠ EB := fun eq => Bool.false_ne_true (iff.mpr eq)
    refine ⟨none,rfl,?_⟩
    cases a : EA.instDefs <;> cases b : EB.instDefs <;> simp_all [Typing.joinElems,OptRep]

theorem typ_join_elems (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {D : Nat}
    (hI : PlanInputs rp ra P A) (hD : NatRep self.definition D) {ea eb : ir.syntax.Elem}
    {EA EB : Elem} (hea : ElemRep ea EA) (heb : ElemRep eb EB) :
    ∃ o, directJoin self rp ea eb () = ok (.Ok o,()) ∧
      OptRep ElemRep o (Typing.joinElems P D EA EB) := by
  unfold directJoin plan.typing.forms.Typer.join_elems
  cases ea <;> cases EA <;> try (exfalso; revert hea; simp [ElemRep]; done)
  all_goals cases eb <;> cases EB <;> try (exfalso; revert heb; simp [ElemRep]; done)
  all_goals try exact scalar_join N P D hea heb (by simp [Elem.instDefs])
  · rename_i x X y Y
    obtain ⟨o,call,rep⟩ := typ_union_step N (x := x) (sx := X) (y := y) (sy := Y) hea heb
    refine ⟨o,call,?_⟩
    simpa [Typing.joinElems,Elem.instDefs,unionRes] using rep
  · rename_i x X d Y
    obtain ⟨y,hy,eq⟩ := one_definition d Y heb
    obtain ⟨o,call,rep⟩ := typ_union_step N (x := x) (sx := X) hea hy
    refine ⟨o,by simp only [lift,bind_ok,eq]; exact call,?_⟩
    simpa [Typing.joinElems,Elem.instDefs,unionRes] using rep
  · rename_i d X y Y
    obtain ⟨x,hx,eq⟩ := one_definition d X hea
    obtain ⟨o,call,rep⟩ := typ_union_step N (y := y) (sy := Y) hx heb
    refine ⟨o,by simp only [lift,bind_ok,eq]; exact call,?_⟩
    simpa [Typing.joinElems,Elem.instDefs,unionRes] using rep
  · rename_i d X e Y
    obtain ⟨x,hx,eqx⟩ := one_definition d X hea
    obtain ⟨y,hy,eqy⟩ := one_definition e Y heb
    obtain ⟨o,call,rep⟩ := typ_union_step N hx hy
    have same : d = e ↔ X = Y := typ_natrep_eq
      ⟨hea.1,lt_of_lt_of_le hea.2 nodeLimit_room.2⟩ ⟨heb.1,lt_of_lt_of_le heb.2 nodeLimit_room.2⟩
    by_cases h : d = e
    · have hxy := same.mp h
      subst e Y
      obtain ⟨valid,wf,iff⟩ := typ_wf_elem N self (.Row d) (E := .row X) hI hD hea
      cases valid with
      | false =>
        have bad : ¬ Elem.WF P D (.row X) := fun ok => Bool.false_ne_true (iff.mpr ok)
        refine ⟨o,?_,by simpa [Typing.joinElems,Elem.instDefs,bad,unionRes] using rep⟩
        have eq : x.deref = y.deref := eqx.symm.trans eqy
        rw [← eq] at call
        simp only [↓reduceIte,wf,bind_ok,Bool.false_eq_true,lift,eqx]
        exact call
      | true =>
        refine ⟨some (.Row d),?_,?_⟩
        · simp [wf]
        · simpa [Typing.joinElems,Elem.instDefs,iff.mp rfl,OptRep] using hea
    · have ne : Y ≠ X := fun eq => h (same.mpr eq.symm)
      refine ⟨o,?_,by simpa [Typing.joinElems,Elem.instDefs,ne,unionRes] using rep⟩
      simp only [h,↓reduceIte,lift,bind_ok,eqx,eqy]
      exact call

abbrev directAppend := plan.typing.forms.Typer.append_type
  (Lemma_irPlanPremisesTableBuffer Usize) (Lemma_irPlanPremisesTableBuffer (Usize × I64))

theorem typ_append_type (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {a b : ir.syntax.Ty}
    {KA KB : Ty} {D : Nat} (hI : PlanInputs rp ra P A) (hD : NatRep self.definition D)
    (ha : TyRep a KA) (hb : TyRep b KB) :
    ∃ o, directAppend self rp a b () = ok (.Ok o,()) ∧
      OptRep TyRep o (Typing.appendTy P D KA KB) := by
  unfold directAppend plan.typing.forms.Typer.append_type
  obtain ⟨oa, hoa, hora⟩ := typ_list_base N self hI hD ha
  unfold directBase at hoa
  rw [hoa]
  simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨ob, hob, horb⟩ := typ_list_base N self hI hD hb
  unfold directBase at hob
  rw [hob]
  simp only [bind_ok,uncurry]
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
      unfold directJoin at hj
      rw [hj]
      simp only [bind_ok,uncurry]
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
