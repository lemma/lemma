module
public import Proofs.Plan.OccLean
public import Proofs.Plan.Pl2Base
public import Proofs.CommonRust

/-! `children` of `engine/src/core/plan/occurrences.rs` is `Expr.children`: the parts of an occurrence with
their evidence and whether they are in the body of a list operator. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

theorem kidsOf_plain {b : Bool} {a : Ann} {e : Expr}
    (h : e.bodyOp? = none ∨ a.parts.length ≠ 2) :
    kidsOf b a e = (e.parts.zip a.parts).map fun p => (p.1, b, p.2) := by
  unfold kidsOf Expr.children
  rcases h with h | h
  · rw [h]
    simp [List.map_map, Function.comp_def]
  · cases hb : e.bodyOp? with
    | none => simp [List.map_map, Function.comp_def]
    | some _ =>
      simp only
      split
      · rename_i l body al ab hp hq
        exfalso
        apply h
        rw [hq]; rfl
      · simp [List.map_map, Function.comp_def]

theorem kidsOf_body {b : Bool} {a : Ann} {e l bd : Expr} {al ab : Ann}
    (hb : e.bodyOp? = some (l, bd)) (ha : a.parts = [al, ab]) :
    kidsOf b a e = [(l, b, al), (bd, true, ab)] := by
  have hp : e.parts = [l, bd] := Expr.parts_of_bodyOp hb
  unfold kidsOf Expr.children
  rw [hb]
  simp only
  rw [hp, ha]
  simp

theorem forall₂_ids_parts {nodes : List ir.program.Node} {v : alloc.vec.Vec Usize} {l : List Nat}
    {es : List Expr} (hids : ids v = l) (h : List.Forall₂ (ExprRep nodes) l es) :
    List.Forall₂ (fun (w : Usize) (e' : Expr) => ExprRep nodes w.val e') v.val es := by
  rw [← hids] at h
  simpa [ids, List.forall₂_map_left_iff] using h

theorem kidsOf_size (b : Bool) (x : Ann) (e : Expr) :
    (kidsOf b x e).length = min e.parts.length x.parts.length := by
  by_cases h : e.bodyOp? = none ∨ x.parts.length ≠ 2
  · simp [kidsOf_plain h]
  push Not at h
  obtain ⟨pair,hp⟩ := Option.ne_none_iff_exists'.mp h.1
  obtain ⟨al,ab,he⟩ := List.length_eq_two.mp h.2
  simp [kidsOf_body hp he,Expr.parts_of_bodyOp hp,he]

private theorem kidsOf_at (b : Bool) (x : Ann) (e : Expr) {i : Nat}
    (hi : i < e.parts.length) (hx : i < x.parts.length) :
    (kidsOf b x e)[i]? = some (e.parts[i],
      b || (decide (i = 1) && decide (x.parts.length = 2) && e.bodyOp?.isSome),x.parts[i]) := by
  by_cases h : e.bodyOp? = none ∨ x.parts.length ≠ 2
  · rw [kidsOf_plain h,List.getElem?_eq_getElem (by simp [hi,hx])]
    rcases h with h | h <;> simp [h]
  push Not at h
  obtain ⟨⟨l,body⟩,hp⟩ := Option.ne_none_iff_exists'.mp h.1
  obtain ⟨al,ab,he⟩ := List.length_eq_two.mp h.2
  rw [kidsOf_body hp he]
  have two := h.2
  have small : i = 0 ∨ i = 1 := by omega
  rcases small with rfl | rfl <;> simp [hp,Expr.parts_of_bodyOp hp,he]

open plan.occurrences

/-- The walk and the diagnostic routines see the same child at each
annotation position, including the absent suffix of a malformed node. -/
theorem child_at_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    (hwa : WfAnnotations ra) (o : Occurrence) (e : Expr) (x : Ann)
    (hE : ExprRep rp.exprs.nodes.val o.expr.val e) (hX : AnnRefRep ra o.ann x)
    {node} (hn : rp.exprs.nodes.val[o.expr.val]? = some node)
    {count i : Usize} (hc : count.val = x.parts.length) (hi : i.val < count.val) :
    let kids := kidsOf o.in_body x e
    ∃ r, child_at node ra o count i = ok r ∧
      match r with
      | none => kids.length ≤ i.val
      | some child => ∃ k, kids[i.val]? = some k ∧ OccurrenceRep rp ra child k := by
  dsimp only
  have rel := ExprRep.parts_rep hE hn
  obtain ⟨id,call,eq⟩ := part_at_spec node i
  unfold child_at
  rw [call,bind_ok]
  cases id with
  | none =>
    have bound : (nodeParts node).length ≤ i.val := List.getElem?_eq_none_iff.mp eq.symm
    rw [rel.length_eq] at bound
    exact ⟨none,rfl,le_trans (kidsOf_length_le ..) bound⟩
  | some val =>
    change some val.val = (nodeParts node)[i.val]? at eq
    have valid := List.getElem?_eq_some_iff.mp eq.symm
    have he : i.val < e.parts.length := rel.length_eq ▸ valid.1
    have expr := forall₂_getElem rel valid.1 he
    rw [valid.2] at expr
    obtain ⟨ar,part,ann⟩ := AnnRefRep.part hwa hX i (by omega)
    obtain ⟨bo,body,matchBody⟩ := ExprRep.body_op_rep hE hn
    have same : bo.isSome = e.bodyOp?.isSome := by
      cases bo <;> cases h : e.bodyOp? <;> simp_all only [Option.isSome_none,
        Option.isSome_some]
    let inBody := o.in_body || (decide (i.val = 1) && decide (x.parts.length = 2) &&
      e.bodyOp?.isSome)
    refine ⟨some ⟨val,inBody,ar⟩,?_,_,kidsOf_at _ _ _ he (by omega),expr,rfl,ann⟩
    simp [part,body,bind_ok,inBody,core.option.Option.is_some,same,← hc]
    have ieq : (i = 1#usize) = (i.val = 1) := by apply propext; scalar_tac
    have ceq : (count = 2#usize) = (count.val = 2) := by apply propext; scalar_tac
    simp only [ieq,ceq]
    cases o.in_body <;> by_cases h : i.val = 1 <;> by_cases t : count.val = 2 <;> simp [h,t,bind_ok]

def ChildView (node : ir.program.Node) (ra : ir.annotations.Annotations)
    (o : Occurrence) (count : Usize) (n : Nat) (children : alloc.vec.Vec Occurrence) : Prop :=
  ∀ i : Usize, i.val < n → child_at node ra o count i = ok children.val[i.val]?

theorem children_view {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    (hwa : WfAnnotations ra) (o : Occurrence) (e : Expr) (x : Ann)
    (hE : ExprRep rp.exprs.nodes.val o.expr.val e) (hX : AnnRefRep ra o.ann x) (hpl : e.parts.length ≤ Usize.max) :
    ∃ node count v, rp.exprs.nodes.val[o.expr.val]? = some node ∧
      plan.ann_parts_len ra o.ann = ok count ∧
      plan.occurrences.children rp ra o = ok v ∧
      List.Forall₂ (OccurrenceRep rp ra) v.val (kidsOf o.in_body x e) ∧
      v.val.length ≤ count.val ∧ ChildView node ra o count count.val v := by
  obtain ⟨node,get⟩ := ExprRep.node hE
  obtain ⟨count,call,hc⟩ := AnnRefRep.parts_len hX
  let kids := kidsOf o.in_body x e
  have limit : kids.length ≤ count.val := by simp [kids,kidsOf_size,hc]
  have loopSpec : children_loop ra o.expr o.in_body o.ann node count (alloc.vec.Vec.new Occurrence) 0#usize ⦃ r =>
      List.Forall₂ (OccurrenceRep rp ra) r.val kids ∧ ChildView node ra o count count.val r ⦄ := by
    unfold children_loop
    apply loop.spec_decr_nat
      (measure := fun (q : alloc.vec.Vec Occurrence × Usize) => count.val - q.2.val)
      (inv := fun q => q.2.val ≤ count.val ∧
        List.Forall₂ (OccurrenceRep rp ra) q.1.val (kids.take q.2.val) ∧
        ChildView node ra o count q.2.val q.1)
    · rintro ⟨v,i⟩ ⟨hi,rep,seen⟩
      simp only at hi rep seen ⊢
      unfold children_loop.body
      by_cases small : i < count
      · have lt : i.val < count.val := by scalar_tac
        obtain ⟨child,atChild,post⟩ := child_at_spec hwa o e x hE hX get hc lt
        simp only [small,ite_true,atChild,bind_ok]
        have len := rep.length_eq
        rw [List.length_take] at len
        cases child with
        | none =>
          change kids.length ≤ i.val at post
          step as ⟨j,hj⟩
          refine ⟨by omega,?_,?_,by omega⟩
          · rw [List.take_of_length_le post] at rep
            rwa [List.take_of_length_le (by omega : kids.length ≤ j.val)]
          intro k hk
          by_cases h : k.val < i.val
          · exact seen k h
          have same : k = i := UScalar.eq_of_val_eq (by omega)
          subst k
          rwa [List.getElem?_eq_none (by omega)]
        | some item =>
          obtain ⟨kid,found,matchKid⟩ := post
          change kids[i.val]? = some kid at found
          have valid := (List.getElem?_eq_some_iff.mp found).1
          have le : kids.length ≤ Usize.max := le_trans (kidsOf_length_le ..) hpl
          have vl : v.val.length = i.val := by omega
          step with alloc.vec.Vec.push_spec v item (by omega) as ⟨w,hw⟩
          step as ⟨j,hj⟩
          refine ⟨by omega,?_,?_,by omega⟩
          · rw [hw,hj,List.take_add_one,found]
            exact List.rel_append rep (List.Forall₂.cons matchKid List.Forall₂.nil)
          intro k hk
          rw [hw]
          by_cases h : k.val < i.val
          · rw [List.getElem?_append_left (by omega)]
            exact seen k h
          have same : k = i := UScalar.eq_of_val_eq (by omega)
          rw [same]
          rw [List.getElem?_append_right (le_of_eq vl),vl,Nat.sub_self]
          exact atChild
      · have eq : i.val = count.val := by scalar_tac
        simp only [small,ite_false,spec_ok]
        rw [eq,List.take_of_length_le limit] at rep
        exact ⟨rep,eq ▸ seen⟩
    · exact ⟨by simp,by simp [alloc.vec.Vec.new],by simp [ChildView]⟩
  obtain ⟨v,run,rep,seen⟩ := spec_imp_exists loopSpec
  refine ⟨node,count,v,get,call,?_,rep,rep.length_eq.trans_le limit,seen⟩
  simp only [plan.occurrences.children,alloc.vec.Vec.index_slice_index,vec_idx o.expr get,bind_ok,call,run]

theorem children_of_annotations {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    (hwa : WfAnnotations ra) (o : plan.occurrences.Occurrence) (e : Expr)
    (x : Ann) (hE : ExprRep rp.exprs.nodes.val o.expr.val e) (hX : AnnRefRep ra o.ann x)
    (hpl : e.parts.length ≤ Usize.max) :
    ∃ v, plan.occurrences.children rp ra o = ok v ∧
      List.Forall₂ (OccurrenceRep rp ra) v.val (kidsOf o.in_body x e) := by
  obtain ⟨_,_,v,_,_,run,rep,_,_⟩ := children_view (rp := rp) hwa o e x hE hX hpl
  exact ⟨v,run,rep⟩

theorem children_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hin : PlanInputs rp ra P A) (o : plan.occurrences.Occurrence) (e : Expr)
    (x : Ann) (hE : ExprRep rp.exprs.nodes.val o.expr.val e) (hX : AnnRefRep ra o.ann x)
    (hpl : e.parts.length ≤ Usize.max) :
    ∃ v, plan.occurrences.children rp ra o = ok v ∧
      List.Forall₂ (OccurrenceRep rp ra) v.val (kidsOf o.in_body x e) :=
  children_of_annotations hin.2.2.2.1 o e x hE hX hpl

end Lemma.Link
