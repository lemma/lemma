module
public import Proofs.Plan.OccLean
public import Proofs.Plan.Pl2Base

/-! `children` of `engine/src/core/plan/occurrences.rs` is `Expr.children`: the parts of an occurrence with
their evidence, the frames and whether they are in the body of a list operator. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

theorem forall₂_zip_rel {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} :
    ∀ {l1 : List α} {l2 : List β} {m1 : List γ} {m2 : List δ},
      List.Forall₂ R l1 l2 → List.Forall₂ S m1 m2 →
      List.Forall₂ (fun (p : α × γ) (q : β × δ) => R p.1 q.1 ∧ S p.2 q.2) (l1.zip m1) (l2.zip m2)
  | _, _, _, _, .nil, _ => by simp
  | _, _, _, _, .cons _ _, .nil => by simp
  | _, _, _, _, .cons h1 t1, .cons h2 t2 => by
    simp only [List.zip_cons_cons]
    exact .cons ⟨h1, h2⟩ (forall₂_zip_rel t1 t2)

theorem occ_exprrep_node {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    (h : ExprRep nodes i e) : ∃ n, nodes[i]? = some n := by
  cases h <;> exact ⟨_, by assumption⟩

/-- The occurrence of the Rust that a part and its evidence make. -/
def occMk (frames : U128) (b : Bool) (p : Usize × plan.AnnRef) : plan.occurrences.Occurrence :=
  { expr := p.1, frames := frames, in_body := b, ann := p.2 }

theorem kidsOf_plain {F : Nat} {b : Bool} {a : Ann} {e : Expr}
    (h : e.bodyOp? = none ∨ a.parts.length ≠ 2) :
    kidsOf F b a e = (e.parts.zip a.parts).map fun p => (p.1, F, b, p.2) := by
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

theorem kidsOf_body {F : Nat} {b : Bool} {a : Ann} {e l bd : Expr} {al ab : Ann}
    (hb : e.bodyOp? = some (l, bd)) (ha : a.parts = [al, ab]) :
    kidsOf F b a e = [(l, F, b, al), (bd, al.total + F, true, ab)] := by
  have hp : e.parts = [l, bd] := Expr.parts_of_bodyOp hb
  unfold kidsOf Expr.children
  rw [hb]
  simp only
  rw [hp, ha]
  simp

/-- The loop that makes the children when the parts are zipped with the evidence. -/
theorem children_loop_spec {ra : ir.annotations.Annotations} (hw : WfAnnotations ra)
    (frames : U128) (b : Bool) (ar : plan.AnnRef) (x : Ann) (hx : AnnRefRep ra ar x)
    (parts : alloc.vec.Vec Usize) (count : Usize) (hcount : count.val = x.parts.length)
    (hpl : parts.val.length ≤ Usize.max) :
    plan.occurrences.children_loop0 ra frames b ar parts count
        (alloc.vec.Vec.new plan.occurrences.Occurrence) 0#usize ⦃ r =>
      ∃ ps : List plan.AnnRef, ps.length = min parts.val.length x.parts.length ∧
        List.Forall₂ (AnnRefRep ra) ps (x.parts.take (min parts.val.length x.parts.length)) ∧
        r.val = ((parts.val.take (min parts.val.length x.parts.length)).zip ps).map
          (occMk frames b) ⦄ := by
  unfold plan.occurrences.children_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.occurrences.Occurrence × Usize) =>
      min parts.val.length x.parts.length - q.2.val)
    (inv := fun q => q.2.val ≤ min parts.val.length x.parts.length ∧
      ∃ ps : List plan.AnnRef, ps.length = q.2.val ∧
        List.Forall₂ (AnnRefRep ra) ps (x.parts.take q.2.val) ∧
        q.1.val = ((parts.val.take q.2.val).zip ps).map (occMk frames b))
  · rintro ⟨o, j⟩ ⟨hj, ps, hpl', hps, ho⟩
    simp only at hj ps hpl' hps ho ⊢
    unfold plan.occurrences.children_loop0.body
    simp only []
    split
    · rename_i hc
      have hj1 : j.val < parts.val.length := by simpa [alloc.vec.Vec.len] using hc
      split
      · rename_i hc2
        have hj2 : j.val < x.parts.length := by
          have : j.val < count.val := by simpa [UScalar.lt_equiv] using hc2
          omega
        step as ⟨p, hp⟩
        obtain ⟨ar1, har, hrep⟩ := AnnRefRep.part hw hx j hj2
        rw [har]
        simp only [bind_ok]
        have hol1 : o.val.length = j.val := by
          rw [ho, List.length_map, List.length_zip, List.length_take, hpl']; omega
        have hol : o.val.length < Usize.max := by omega
        step as ⟨o1, ho1⟩
        step as ⟨j1, hj1'⟩
        refine ⟨by scalar_tac, ⟨ps ++ [ar1], ?_, ?_, ?_⟩, by scalar_tac⟩
        · simp [hpl', hj1']
        · rw [hj1', List.take_add_one, List.getElem?_eq_getElem hj2]
          exact List.rel_append hps (List.Forall₂.cons hrep List.Forall₂.nil)
        · rw [ho1, ho, hj1', List.take_add_one, List.getElem?_eq_getElem hj1]
          simp only [Option.toList_some]
          rw [List.zip_append (by simp [hpl']; omega)]
          simp [occMk, hp]
      · rename_i hc2
        simp only [spec_ok]
        have h1 : x.parts.length ≤ j.val := by
          have : ¬ j.val < count.val := by simpa [UScalar.lt_equiv] using hc2
          omega
        have hjm : j.val = min parts.val.length x.parts.length := by omega
        refine ⟨ps, ?_, ?_, ?_⟩
        · rw [hpl']; exact hjm
        · rw [← hjm]; exact hps
        · rw [← hjm]; exact ho
    · rename_i hc
      simp only [spec_ok]
      have h1 : parts.val.length ≤ j.val := by simpa [alloc.vec.Vec.len] using hc
      have hjm : j.val = min parts.val.length x.parts.length := by omega
      refine ⟨ps, ?_, ?_, ?_⟩
      · rw [hpl']; exact hjm
      · rw [← hjm]; exact hps
      · rw [← hjm]; exact ho
  · refine ⟨by simp, [], by simp, by simp, by simp⟩


theorem children_loop1_eq : plan.occurrences.children_loop1 = plan.occurrences.children_loop0 := rfl

theorem children_loop2_eq : plan.occurrences.children_loop2 = plan.occurrences.children_loop0 := rfl

theorem forall₂_ids_parts {nodes : List ir.program.Node} {v : alloc.vec.Vec Usize} {l : List Nat}
    {es : List Expr} (hids : ids v = l) (h : List.Forall₂ (ExprRep nodes) l es) :
    List.Forall₂ (fun (w : Usize) (e' : Expr) => ExprRep nodes w.val e') v.val es := by
  rw [← hids] at h
  simpa [ids, List.forall₂_map_left_iff] using h

/-- The plain case: the parts zipped with the evidence of the parts. -/
theorem children_plain_rel {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {e : Expr} {x : Ann} {parts : alloc.vec.Vec Usize} {frames : U128} {b : Bool} {F : Nat}
    (hF : frames.val = Nat.min F planCap)
    (hrel : List.Forall₂ (fun (w : Usize) (e' : Expr) => ExprRep rp.exprs.nodes.val w.val e')
      parts.val e.parts) {ps : List plan.AnnRef}
    (hps : List.Forall₂ (AnnRefRep ra) ps
      (x.parts.take (min parts.val.length x.parts.length))) :
    List.Forall₂ (OccurrenceRep rp ra)
      (((parts.val.take (min parts.val.length x.parts.length)).zip ps).map (occMk frames b))
      ((e.parts.zip x.parts).map fun p => (p.1, F, b, p.2)) := by
  have hlen : parts.val.length = e.parts.length := hrel.length_eq
  have h1 := List.forall₂_take (min parts.val.length x.parts.length) hrel
  have h2 := forall₂_zip_rel h1 hps
  have hz : e.parts.zip x.parts =
      (e.parts.take (min parts.val.length x.parts.length)).zip
        (x.parts.take (min parts.val.length x.parts.length)) := by
    rw [List.zip_eq_zip_take_min]
    congr 2 <;> simp [hlen]
  rw [hz]
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.Forall₂.imp ?_ h2
  rintro ⟨w, ar⟩ ⟨e', a'⟩ ⟨hw, ha⟩
  exact ⟨hw, hF, rfl, ha⟩


theorem children_of_annotations {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    (hwa : WfAnnotations ra) (o : plan.occurrences.Occurrence) (e : Expr)
    (x : Ann) (hE : ExprRep rp.exprs.nodes.val o.expr.val e) (hX : AnnRefRep ra o.ann x)
    (hpl : e.parts.length ≤ Usize.max) (F : Nat) (hF : o.frames.val = Nat.min F planCap) :
    ∃ v, plan.occurrences.children rp ra o = ok v ∧
      List.Forall₂ (OccurrenceRep rp ra) v.val (kidsOf F o.in_body x e) := by
  obtain ⟨n, hn⟩ := occ_exprrep_node hE
  have hPR := ExprRep.parts_rep hE hn
  have hnl : (nodeParts n).length ≤ Usize.max := by rw [hPR.length_eq]; exact hpl
  obtain ⟨v, hv, hids⟩ := node_parts_ids n hnl
  obtain ⟨bo, hbo, hbm⟩ := ExprRep.body_op_rep hE hn
  obtain ⟨cnt, hcnt, hcv⟩ := AnnRefRep.parts_len hX
  have hrel := forall₂_ids_parts hids hPR
  have hvl : v.val.length = e.parts.length := hrel.length_eq
  have key : plan.occurrences.children rp ra o ⦃ r =>
      List.Forall₂ (OccurrenceRep rp ra) r.val (kidsOf F o.in_body x e) ⦄ := by
    have hn2 : rp.exprs.nodes[o.expr.val]? = some n := hn
    unfold plan.occurrences.children
    simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hn2, bind_ok, hv,
      hbo, hcnt]
    cases bo with
    | none =>
      cases hb : e.bodyOp? with
      | some _ => rw [hb] at hbm; exact absurd hbm (by simp)
      | none =>
        simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false]
        rw [children_loop2_eq]
        have hlp := children_loop_spec hwa o.frames o.in_body o.ann x hX v cnt hcv
          (by rw [hvl]; exact hpl)
        step with hlp as ⟨r, ps, hpl', hps, hr⟩
        rw [kidsOf_plain (Or.inl hb), hr]
        exact children_plain_rel hF hrel hps
    | some ab =>
      obtain ⟨a, b⟩ := ab
      obtain ⟨x1, y1, hb, hnp, hxa, hyb⟩ : ∃ x1 y1, e.bodyOp? = some (x1, y1) ∧
          nodeParts n = [a.val, b.val] ∧ ExprRep rp.exprs.nodes.val a.val x1 ∧
          ExprRep rp.exprs.nodes.val b.val y1 := by
        cases hb : e.bodyOp? with
        | none => rw [hb] at hbm; exact absurd hbm (by simp)
        | some p =>
          obtain ⟨x1, y1⟩ := p
          rw [hb] at hbm
          exact ⟨x1, y1, rfl, hbm⟩
      have hvl2 : v.val.length = 2 := by rw [hvl, Expr.parts_of_bodyOp hb]; rfl
      obtain ⟨u0, u1, hvv⟩ : ∃ u0 u1, v.val = [u0, u1] := by
        obtain ⟨u0, u1, h⟩ := List.length_eq_two.mp hvl2
        exact ⟨u0, u1, h⟩
      have hu : u0.val = a.val ∧ u1.val = b.val := by
        have := hids
        rw [hnp] at this
        simp [ids, hvv] at this
        exact this
      simp only [core.option.Option.is_some, Option.isSome_some, ite_true]
      have hlen2 : alloc.vec.Vec.len v = 2#usize := by
        apply UScalar.eq_of_val_eq
        exact hvl2
      simp only [hlen2, ite_true]
      by_cases hc : x.parts.length = 2
      · have hcnt2 : cnt = 2#usize := UScalar.eq_of_val_eq (by rw [hcv, hc]; rfl)
        simp only [hcnt2, ite_true]
        obtain ⟨al', ab', hxp⟩ := List.length_eq_two.mp hc
        obtain ⟨al, hal, hrepal⟩ := AnnRefRep.part hwa hX 0#usize (by simp [hc])
        obtain ⟨abr, hab, hrepab⟩ := AnnRefRep.part hwa hX 1#usize (by simp [hc])
        rw [hal]
        simp only [bind_ok]
        rw [hab]
        simp only [bind_ok]
        have h0 : v[(0#usize).val]? = some u0 := by
          show v.val[(0#usize).val]? = some u0
          simp [hvv]
        have h1 : v[(1#usize).val]? = some u1 := by
          show v.val[(1#usize).val]? = some u1
          simp [hvv]
        rw [h0]
        simp only [bind_ok]
        step as ⟨out, hout⟩
        rw [h1]
        simp only [bind_ok]
        obtain ⟨tot, htot, htv⟩ := AnnRefRep.total hrepal
        rw [htot]
        simp only [bind_ok, lift]
        obtain ⟨i5, hi5, hi5v⟩ := spec_imp_exists
          (sat_add_spec (UScalar.cast UScalarTy.U128 tot) o.frames (by rw [hF]; exact Nat.min_le_right _ _))
        rw [hi5]
        simp only [bind_ok]
        step as ⟨out2, hout2⟩
        rw [kidsOf_body hb hxp]
        simp only [alloc.vec.Vec.new] at hout hout2
        rw [hout2, hout]
        simp only [hxp] at hrepal hrepab htv
        have e0 : (0#usize).val = 0 := rfl
        have e1 : (1#usize).val = 1 := rfl
        simp only [e0, e1] at hrepal hrepab htv
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hrepal hrepab htv
        have hnil : ∀ pf, (alloc.vec.Vec.from ([] : List plan.occurrences.Occurrence) pf).val = [] :=
          fun _ => rfl
        rw [hnil]
        refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
        · exact ⟨by rw [hu.1]; exact hxa, hF, rfl, hrepal⟩
        · exact ⟨by rw [hu.2]; exact hyb, by
            rw [hi5v, cast_usize_u128, htv, hF]; simp only [natMin_eq]; omega, rfl,
            hrepab⟩
      · have hcnt2 : ¬ cnt = 2#usize := by
          intro h
          apply hc
          rw [← hcv, h]; rfl
        simp only [hcnt2, ite_false]
        have hlp := children_loop_spec hwa o.frames o.in_body o.ann x hX v cnt hcv
          (by rw [hvl]; exact hpl)
        step with hlp as ⟨r, ps, hpl', hps, hr⟩
        rw [kidsOf_plain (Or.inr hc), hr]
        exact children_plain_rel hF hrel hps
  exact spec_ex key

theorem children_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hin : PlanInputs rp ra P A) (o : plan.occurrences.Occurrence) (e : Expr)
    (x : Ann) (hE : ExprRep rp.exprs.nodes.val o.expr.val e) (hX : AnnRefRep ra o.ann x)
    (hpl : e.parts.length ≤ Usize.max) (F : Nat) (hF : o.frames.val = Nat.min F planCap) :
    ∃ v, plan.occurrences.children rp ra o = ok v ∧
      List.Forall₂ (OccurrenceRep rp ra) v.val (kidsOf F o.in_body x e) :=
  children_of_annotations hin.2.2.2.1 o e x hE hX hpl F hF

end Lemma.Link
