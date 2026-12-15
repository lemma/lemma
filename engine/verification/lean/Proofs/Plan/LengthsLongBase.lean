module
public import Specification.Link.Plan
public import Proofs.Plan.LengthsTotalOk
public import Proofs.Plan.BoundWithin

/-! The worklist of `Lengths::long`: the items, `binders_of_part`, and `Long` as a relation of an
item and its children. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open Classical

/-- An item of the Lean walk: the frames of the scope, whether a list operator's body holds it,
the lengths of the binders, the expression and its evidence. -/
abbrev LItem := Nat × Bool × List Nat × Expr × Ann

/-- An item of the Rust worklist stands for an item of the Lean walk. -/
def ItemRep (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (it : plan.lengths.Item) (li : LItem) : Prop :=
  ExprRep rp.exprs.nodes.val it.expr.val li.2.2.2.1 ∧ AnnRefRep ra it.ann li.2.2.2.2 ∧
    it.frames.val = min li.1 planCap ∧ it.in_body = li.2.1 ∧
    List.Forall₂ (fun (r : Usize) (n : Nat) => r.val = n) it.bl.val li.2.2.1

/-- The items of the parts of an item (the parts that the evidence has trees for). -/
def childrenOf (F : Nat) (b : Bool) (bl : List Nat) (e : Expr) (x : Ann) : List LItem :=
  ((e.parts.zip x.parts).zipIdx).map fun p =>
    ((Expr.frameAt F b x e p.2).1, (Expr.frameAt F b x e p.2).2, Expr.ctxAt bl x e p.2,
      p.1.1, p.1.2)

/-- The local checks of one item. -/
def LocOk (P : Program) (A : Annotations) (N d : Nat) (li : LItem) : Prop :=
  li.2.2.2.2.parts.length = li.2.2.2.1.parts.length ∧
    li.2.2.2.1.LongLocal P A N d li.1 li.2.1 li.2.2.1 li.2.2.2.2

/-- `Long` of an item. -/
def LongItem (P : Program) (A : Annotations) (N d : Nat) (li : LItem) : Prop :=
  Long P A N d li.1 li.2.1 li.2.2.1 li.2.2.2.1 li.2.2.2.2

theorem long_iff (P : Program) (A : Annotations) (N d : Nat) (li : LItem) :
    LongItem P A N d li ↔ LocOk P A N d li ∧
      ∀ c ∈ childrenOf li.1 li.2.1 li.2.2.1 li.2.2.2.1 li.2.2.2.2, LongItem P A N d c := by
  obtain ⟨F, b, bl, e, x⟩ := li
  unfold LongItem LocOk childrenOf
  constructor
  · intro h
    cases h with
    | node hl hloc h =>
      refine ⟨⟨hl, hloc⟩, ?_⟩
      intro c hc
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      exact h p hp
  · rintro ⟨⟨hl, hloc⟩, h⟩
    refine Long.node hl hloc ?_
    intro p hp
    exact h _ (List.mem_map.mpr ⟨p, hp, rfl⟩)

/-- `binders_of_part`: the binders of a part. -/
theorem lm_binders_of_part (bl : Slice Usize) (blL : List Nat)
    (hbl : List.Forall₂ (fun (r : Usize) (n : Nat) => r.val = n) bl.val blL) (body : Bool)
    (hb : bl.val.length + 1 ≤ Usize.max) :
    plan.lengths.binders_of_part bl body ⦃ r =>
      List.Forall₂ (fun (x : Usize) (n : Nat) => x.val = n) r.val
        (if body then 0 :: blL else blL) ⦄ := by
  unfold plan.lengths.binders_of_part
  have hlen : bl.val.length = blL.length := hbl.length_eq
  obtain ⟨out, hout, houtv⟩ : ∃ out : alloc.vec.Vec Usize, (if body = true then
        alloc.vec.Vec.push (alloc.vec.Vec.new Usize) 0#usize
        else ok (alloc.vec.Vec.new Usize) : Result (alloc.vec.Vec Usize)) = ok out ∧
      out.val = (if body then [0#usize] else []) := by
    by_cases hbd : body = true
    · simp only [hbd, ↓reduceIte]
      obtain ⟨o, ho, hov⟩ := Lemma.Proofs.spec_imp_exists
        (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) 0#usize (by simp; scalar_tac))
      exact ⟨o, ho, by simpa using hov⟩
    · simp only [hbd, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, by simp⟩
  rw [hout]
  simp only [bind_ok]
  unfold plan.lengths.binders_of_part_loop plan.lengths.binders_of_part_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => bl.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ bl.val.length ∧
      List.Forall₂ (fun (x : Usize) (n : Nat) => x.val = n) q.1.val
        ((if body then [0] else []) ++ blL.take q.2.val))
  · rintro ⟨cur, k⟩ ⟨hk, hcur⟩
    simp only at hk hcur ⊢
    by_cases hlt : k < Slice.len bl
    · simp only [hlt, ↓reduceIte]
      have hk' : k.val < bl.val.length := (slice_len_lt bl k).mp hlt
      obtain ⟨y, hy⟩ : ∃ y, bl.val[k.val]? = some y := ⟨bl.val[k.val], by simp [hk']⟩
      obtain ⟨nn, hnn, hyn⟩ := forall₂_getElem? hbl hy
      rw [slice_at k hy]
      simp only [bind_ok]
      have hl0 : (if body = true then [0] else ([] : List Nat)).length ≤ 1 := by split <;> simp
      have hcl : cur.val.length = (if body = true then [0] else ([] : List Nat)).length + k.val := by
        rw [hcur.length_eq, List.length_append, List.length_take]; omega
      have hpush : cur.val.length < Usize.max := by omega
      step with alloc.vec.Vec.push_spec cur y hpush as ⟨cur1, hcur1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hcur1, hk1, List.take_add_one, hnn]
      simp only [Option.toList_some, ← List.append_assoc]
      exact List.rel_append hcur (List.Forall₂.cons hyn List.Forall₂.nil)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : k.val = bl.val.length := by
        have : ¬ k.val < bl.val.length := fun h => hlt ((slice_len_lt bl k).mpr h)
        omega
      rw [this, hlen, List.take_length] at hcur
      by_cases hbd : body = true
      · simpa [hbd] using hcur
      · simpa [hbd] using hcur
  · refine ⟨by simp, ?_⟩
    rw [houtv]
    by_cases hbd : body = true
    · simp [hbd]
    · simp [hbd]

theorem childrenOf_length (F : Nat) (b : Bool) (bl : List Nat) (e : Expr) (x : Ann)
    (h : x.parts.length = e.parts.length) : (childrenOf F b bl e x).length = e.parts.length := by
  simp [childrenOf, h]

theorem childrenOf_get (F : Nat) (b : Bool) (bl : List Nat) (e : Expr) (x : Ann) (i : Nat)
    (ei : Expr) (xi : Ann) (he : e.parts[i]? = some ei) (hx : x.parts[i]? = some xi) :
    (childrenOf F b bl e x)[i]? = some ((Expr.frameAt F b x e i).1, (Expr.frameAt F b x e i).2,
      Expr.ctxAt bl x e i, ei, xi) := by
  unfold childrenOf
  have hz : (e.parts.zip x.parts)[i]? = some (ei, xi) := by
    simp [List.getElem?_zip_eq_some, he, hx]
  simp [List.getElem?_zipIdx, hz]

/-- The loop that pushes the items of the parts of an item. -/
theorem lm_long_push (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hw : WfAnnotations ra) (ar : plan.AnnRef) (xa : Ann) (hrep : AnnRefRep ra ar xa)
    (frames : U128) (F : Nat) (hF : frames.val = min F planCap) (in_body b : Bool)
    (hb : in_body = b) (v : alloc.vec.Vec Usize) (bl : List Nat)
    (hv : List.Forall₂ (fun (r : Usize) (n : Nat) => r.val = n) v.val bl)
    (parts : alloc.vec.Vec Usize) (e : Expr)
    (hparts : List.Forall₂ (ExprRep rp.exprs.nodes.val) (ids parts) e.parts) (is_body : Bool)
    (hbody : is_body = e.bodyOp?.isSome) (hlen : xa.parts.length = e.parts.length)
    (stack : alloc.vec.Vec plan.lengths.Item)
    (hs : stack.val.length + parts.val.length ≤ Usize.max) (hbl : v.val.length + 1 ≤ Usize.max) :
    plan.lengths.Lengths.long_loop0_loop0 ra stack ar frames in_body v parts is_body 0#usize ⦃ r =>
      ∃ cs, r.val = stack.val ++ cs ∧
        List.Forall₂ (ItemRep rp ra) cs (childrenOf F b bl e xa) ⦄ := by
  unfold plan.lengths.Lengths.long_loop0_loop0 plan.lengths.Lengths.long_loop0_loop0.body
  have hpl : parts.val.length = e.parts.length := by
    have := hparts.length_eq; simpa [ids] using this
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.lengths.Item × Usize) => parts.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ parts.val.length ∧ ∃ cs, q.1.val = stack.val ++ cs ∧
      List.Forall₂ (ItemRep rp ra) cs ((childrenOf F b bl e xa).take q.2.val))
  · rintro ⟨cur, i⟩ ⟨hi, cs, hcur, hcs⟩
    simp only at hi hcur hcs ⊢
    simp only [alloc.vec.Vec.index_slice_index]
    by_cases hlt : i < alloc.vec.Vec.len parts
    · simp only [hlt, ↓reduceIte]
      have hi' : i.val < parts.val.length := (vec_len_lt parts i).mp hlt
      have hix : i.val < xa.parts.length := by omega
      obtain ⟨pr, hpr, hprep⟩ := AnnRefRep.part hw hrep i hix
      rw [hpr]
      simp only [bind_ok]
      obtain ⟨ei, hei⟩ : ∃ ei, e.parts[i.val]? = some ei :=
        ⟨e.parts[i.val]'(by omega), by simp⟩
      obtain ⟨xi, hxi⟩ : ∃ xi, xa.parts[i.val]? = some xi := ⟨xa.parts[i.val], by simp [hix]⟩
      have hxiv : xa.parts[i.val] = xi := (List.getElem?_eq_some_iff.mp hxi).2
      obtain ⟨u, hu⟩ : ∃ u, parts.val[i.val]? = some u := ⟨parts.val[i.val], by simp [hi']⟩
      have hid : (ids parts)[i.val]? = some u.val := by simp [ids, hu]
      obtain ⟨a0, ha0, hereps⟩ := forall₂_getElem?' hparts hei
      rw [hid] at ha0
      cases ha0
      have hchild := childrenOf_get F b bl e xa i.val ei xi hei hxi
      have hbodyi : (is_body = true ∧ i = 1#usize) ↔ (e.bodyOp?.isSome = true ∧ i.val = 1) := by
        rw [hbody]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]; rfl⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, UScalar.eq_of_val_eq (by simpa using h2)⟩
      obtain ⟨body, hbodyv, hbodyiff⟩ : ∃ body : Bool,
          (if is_body = true then ok (decide (i = 1#usize)) else ok false : Result Bool) = ok body ∧
          (body = true ↔ (e.bodyOp?.isSome = true ∧ i.val = 1)) := by
        by_cases hib : is_body = true
        · refine ⟨decide (i = 1#usize), by simp [hib], ?_⟩
          rw [← hbodyi]; simp [hib]
        · refine ⟨false, by simp [hib], ?_⟩
          constructor
          · intro h; exact absurd h (by simp)
          · rintro ⟨h1, _⟩; rw [hbody] at hib; exact absurd h1 hib
      rw [hbodyv]
      simp only [bind_ok]
      have hv' : List.Forall₂ (fun (r : Usize) (n : Nat) => r.val = n) (alloc.vec.Vec.deref v).val bl := by
        simpa using hv
      step with lm_binders_of_part (alloc.vec.Vec.deref v) bl hv' body (by simpa using hbl)
        as ⟨bl', hbl'⟩
      obtain ⟨fr, hfr, hbfr⟩ : ∃ p : U128 × Bool,
          (if body = true then (do
              let ar1 ← plan.ann_part ra ar 0#usize
              let i2 ← plan.ann_total ra ar1
              let i3 ← lift (UScalar.cast UScalarTy.U128 i2)
              let frames2 ← plan.bound.sat_add i3 frames
              ok (frames2, true)) else ok (frames, in_body) : Result (U128 × Bool)) = ok p ∧
          (p.1.val = min (Expr.frameAt F b xa e i.val).1 planCap ∧ p.2 = (Expr.frameAt F b xa e i.val).2) := by
        by_cases hbd : body = true
        · simp only [hbd, ↓reduceIte]
          have h1 := hbodyiff.mp hbd
          have h0 : 0 < xa.parts.length := by omega
          obtain ⟨p0, hp0, hp0rep⟩ := AnnRefRep.part hw hrep 0#usize (by simpa using h0)
          rw [hp0]
          simp only [bind_ok]
          obtain ⟨t, ht, htv⟩ := hp0rep.total
          rw [ht]
          simp only [bind_ok, lift]
          obtain ⟨s5, hs5, hs5v⟩ := Lemma.Proofs.spec_imp_exists
            (sat_add_spec (UScalar.cast UScalarTy.U128 t) frames (by rw [hF]; omega))
          rw [hs5]
          simp only [bind_ok]
          refine ⟨(s5, true), rfl, ?_, ?_⟩
          · have hbo : (e.bodyOp?.isSome = true ∧ i.val = 1) := h1
            obtain ⟨hs1, hs2⟩ := hbo
            have hfa : Expr.frameAt F b xa e i.val = (xa.parts[0].total + F, true) := by
              unfold Expr.frameAt
              have : xa.parts[0]? = some xa.parts[0] := by simp [h0]
              simp [hs1, hs2, this]
            rw [hfa]
            simp only
            have hp0v : t.val = xa.parts[0].total := by simpa using htv
            rw [hs5v, cast_usize_u128, hp0v, hF]
            omega
          · have hbo : (e.bodyOp?.isSome = true ∧ i.val = 1) := h1
            obtain ⟨hs1, hs2⟩ := hbo
            have hfa : Expr.frameAt F b xa e i.val = (xa.parts[0].total + F, true) := by
              unfold Expr.frameAt
              have : xa.parts[0]? = some xa.parts[0] := by simp [h0]
              simp [hs1, hs2, this]
            rw [hfa]
        · simp only [hbd, Bool.false_eq_true, ↓reduceIte]
          refine ⟨(frames, in_body), rfl, ?_, ?_⟩
          · have hnb : ¬ (e.bodyOp?.isSome = true ∧ i.val = 1) := fun h => hbd (hbodyiff.mpr h)
            unfold Expr.frameAt
            simp only [hnb, ↓reduceIte]
            exact hF
          · have hnb : ¬ (e.bodyOp?.isSome = true ∧ i.val = 1) := fun h => hbd (hbodyiff.mpr h)
            unfold Expr.frameAt
            simp only [hnb, ↓reduceIte]
            exact hb
      rw [hfr]
      simp only [bind_ok]
      obtain ⟨fr1, fr2⟩ := fr
      simp only at hbfr
      rw [vec_idx i hu]
      simp only [bind_ok]
      have hpush : cur.val.length < Usize.max := by
        have := hcs.length_eq
        rw [hcur, List.length_append] at *
        simp only [List.length_take] at this
        omega
      step with alloc.vec.Vec.push_spec cur
        ({ expr := u, ann := pr, frames := fr1, in_body := fr2, bl := bl' } : plan.lengths.Item)
        hpush as ⟨cur1, hcur1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ⟨cs ++ [{ expr := u, ann := pr, frames := fr1, in_body := fr2, bl := bl' }],
        ?_, ?_⟩, by omega⟩
      · rw [hcur1, hcur, List.append_assoc]
      · rw [hi1, List.take_add_one, hchild]
        simp only [Option.toList_some]
        refine List.rel_append hcs (List.Forall₂.cons ?_ List.Forall₂.nil)
        refine ⟨hereps, ?_, hbfr.1, ?_, ?_⟩
        · rw [hxiv] at hprep; exact hprep
        · simp [hbfr.2]
        · have hctx : Expr.ctxAt bl xa e i.val = (if body = true then 0 :: bl else bl) := by
            unfold Expr.ctxAt
            by_cases hbd : body = true
            · simp [hbd, hbodyiff.mp hbd]
            · have hnb : ¬ (e.bodyOp?.isSome = true ∧ i.val = 1) := fun h => hbd (hbodyiff.mpr h)
              simp [hbd, hnb]
          rw [hctx]
          exact hbl'

    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = parts.val.length := by
        have : ¬ i.val < parts.val.length := fun h => hlt ((vec_len_lt parts i).mpr h)
        omega
      refine ⟨cs, hcur, ?_⟩
      have hcl := childrenOf_length F b bl e xa hlen
      rw [this, hpl, ← hcl, List.take_length] at hcs
      exact hcs
  · exact ⟨by simp, [], by simp, by simp⟩

end Lemma.Link
