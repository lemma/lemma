module
public import Specification.Link.Plan
public import Proofs.Reasons.LengthsJudged

/-! The inner loop of `lengths_reasons::walk`: the positions of the parts of one position. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open Classical

/-- The positions of the parts of the position `q` that is at `nx`: the parts that the expression
and the evidence both have. -/
def lenKidsOf (nx : Nat) (q : LPos) : List LPos :=
  ((childrenOf q.item.1 q.item.2.1 q.item.2.2.1 q.item.expr q.item.ann).zipIdx).map fun c =>
    ⟨c.1, q.path ++ [c.2], nx, c.2⟩

theorem kidsOf_length (nx : Nat) (q : LPos) :
    (lenKidsOf nx q).length = (childrenOf q.item.1 q.item.2.1 q.item.2.2.1 q.item.expr q.item.ann).length := by
  simp [lenKidsOf]

theorem kidsOf_get (nx : Nat) (q : LPos) (i : Nat) (ch : LItem)
    (h : (childrenOf q.item.1 q.item.2.1 q.item.2.2.1 q.item.expr q.item.ann)[i]? = some ch) :
    (lenKidsOf nx q)[i]? = some ⟨ch, q.path ++ [i], nx, i⟩ := by
  simp [lenKidsOf, List.getElem?_zipIdx, h]

theorem kidsOf_get_inv (nx : Nat) (q : LPos) (i : Nat) (p : LPos)
    (h : (lenKidsOf nx q)[i]? = some p) :
    ∃ ch, (childrenOf q.item.1 q.item.2.1 q.item.2.2.1 q.item.expr q.item.ann)[i]? = some ch ∧
      p = ⟨ch, q.path ++ [i], nx, i⟩ := by
  simp only [lenKidsOf, List.getElem?_map, List.getElem?_zipIdx, Option.map_eq_some_iff] at h
  obtain ⟨c, ⟨ch, hch, rfl⟩, rfl⟩ := h
  exact ⟨ch, hch, by simp⟩

/-- The loop that pushes the positions of the parts of a position. -/
theorem walk_inner_spec (s : Slice plan.occurrences.Application) (rows : Usize)
    (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program) (A : Annotations)
    (N : Nat) (hw : WfAnnotations ra) (hP : ProgramRep rp P) (hAll : AnnRepAll ra A)
    (hl : LengthsRep ⟨rp, ra, s, rows⟩ rp ra P A N)
    (d : Usize) (dl : Nat) (hd : NatRep d dl)
    (T : List LPos) (nodes : alloc.vec.Vec plan.lengths_reasons.Walked)
    (hT : List.Forall₂ (WalkedRep rp ra P A N dl) nodes.val T)
    (nx : Nat) (q : LPos) (hq : T[nx]? = some q) (next : Usize) (hnext : next.val = nx)
    (parts : alloc.vec.Vec Usize)
    (hparts : List.Forall₂ (ExprRep rp.exprs.nodes.val) (ids parts) q.item.expr.parts)
    (count : Usize) (hcount : count.val = q.item.ann.parts.length) (is_body : Bool)
    (hbody : is_body = q.item.expr.bodyOp?.isSome)
    (hkids : ∀ ch ∈ childrenOf q.item.1 q.item.2.1 q.item.2.2.1 q.item.expr q.item.ann,
      ch.expr.parts.length < nameLimit)
    (hidx : q.item.expr.parts.length < nameLimit)
    (hcap : T.length + (lenKidsOf nx q).length ≤ Usize.max)
    (hbl : q.item.2.2.1.length + 1 ≤ Usize.max) (hpath : q.path.length + 1 ≤ Usize.max) :
    plan.lengths_reasons.walk_loop0_loop0 rp ra s rows d ra nodes next parts count is_body 0#usize ⦃ r =>
      List.Forall₂ (WalkedRep rp ra P A N dl) r.val (T ++ lenKidsOf nx q) ⦄ := by
  have hl0 := hl
  obtain ⟨-, -, hxs, hrows⟩ := hl
  unfold plan.lengths_reasons.walk_loop0_loop0 plan.lengths_reasons.walk_loop0_loop0.body
  have hpl : parts.val.length = q.item.expr.parts.length := by
    have := hparts.length_eq; simpa [ids] using this
  have hkl := kidsOf_length nx q
  have hnxT : nx < T.length := (List.getElem?_eq_some_iff.mp hq).1
  apply loop.spec_decr_nat
    (measure := fun (qq : alloc.vec.Vec plan.lengths_reasons.Walked × Usize) =>
      (lenKidsOf nx q).length - qq.2.val)
    (inv := fun qq => qq.2.val ≤ (lenKidsOf nx q).length ∧
      List.Forall₂ (WalkedRep rp ra P A N dl) qq.1.val (T ++ (lenKidsOf nx q).take qq.2.val))
  · rintro ⟨cur, i⟩ ⟨hi, hcur⟩
    simp only at hi hcur ⊢
    have hcurlen := hcur.length_eq
    simp only [List.length_append, List.length_take] at hcurlen
    by_cases hlt : i < alloc.vec.Vec.len parts
    · by_cases hlc : i < count
      · simp only [hlt, hlc, ↓reduceIte, alloc.vec.Vec.index_slice_index]
        have hi' : i.val < parts.val.length := (vec_len_lt parts i).mp hlt
        have hic : i.val < q.item.ann.parts.length := by scalar_tac
        have hie : i.val < q.item.expr.parts.length := by omega
        have hchl : (childrenOf q.item.1 q.item.2.1 q.item.2.2.1 q.item.expr q.item.ann).length =
            (q.item.expr.parts.zip q.item.ann.parts).length := by simp [childrenOf]
        have hik : i.val < (lenKidsOf nx q).length := by
          rw [hkl, hchl]; simp only [List.length_zip]; omega
        have hqcur : (T ++ (lenKidsOf nx q).take i.val)[nx]? = some q := by
          rw [List.getElem?_append_left hnxT]; exact hq
        obtain ⟨w, hwcur, hwrep⟩ := forall₂_getElem?' hcur hqcur
        obtain ⟨ei, hei⟩ : ∃ ei, q.item.expr.parts[i.val]? = some ei :=
          ⟨q.item.expr.parts[i.val], by simp [hie]⟩
        obtain ⟨xi, hxi⟩ : ∃ xi, q.item.ann.parts[i.val]? = some xi :=
          ⟨q.item.ann.parts[i.val], by simp [hic]⟩
        have hxiv : q.item.ann.parts[i.val] = xi := (List.getElem?_eq_some_iff.mp hxi).2
        obtain ⟨u, hu⟩ : ∃ u, parts.val[i.val]? = some u := ⟨parts.val[i.val], by simp [hi']⟩
        have hid : (ids parts)[i.val]? = some u.val := by simp [ids, hu]
        obtain ⟨a0, ha0, hereps⟩ := forall₂_getElem?' hparts hei
        rw [hid] at ha0
        cases ha0
        have hchild := childrenOf_get q.item.1 q.item.2.1 q.item.2.2.1 q.item.expr q.item.ann i.val
          ei xi hei hxi
        have hbodyi : (is_body = true ∧ i = 1#usize) ↔
            (q.item.expr.bodyOp?.isSome = true ∧ i.val = 1) := by
          rw [hbody]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]; rfl⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, UScalar.eq_of_val_eq (by simpa using h2)⟩
        obtain ⟨body, hbodyv, hbodyiff⟩ : ∃ body : Bool,
            (if is_body = true then ok (decide (i = 1#usize)) else ok false : Result Bool) = ok body ∧
            (body = true ↔ (q.item.expr.bodyOp?.isSome = true ∧ i.val = 1)) := by
          by_cases hib : is_body = true
          · refine ⟨decide (i = 1#usize), by simp [hib], ?_⟩
            rw [← hbodyi]; simp [hib]
          · refine ⟨false, by simp [hib], ?_⟩
            constructor
            · intro h; exact absurd h (by simp)
            · rintro ⟨h1, _⟩; rw [hbody] at hib; exact absurd h1 hib
        rw [hbodyv]
        simp only [bind_ok]
        have hwcur' : cur.val[next.val]? = some w := by rw [hnext]; exact hwcur
        rw [vec_idx next hwcur']
        simp only [bind_ok]
        obtain ⟨fr, hfr, hbfr⟩ : ∃ pr : U128 × Bool,
            (if body = true then (do
                let ar1 ← plan.ann_part ra w.ann 0#usize
                let i2 ← plan.ann_total ra ar1
                let i3 ← lift (UScalar.cast UScalarTy.U128 i2)
                let frames2 ← plan.bound.sat_add i3 w.frames
                ok (frames2, true)) else ok (w.frames, w.in_body) : Result (U128 × Bool)) = ok pr ∧
            (pr.1.val = min (Expr.frameAt q.item.1 q.item.2.1 q.item.ann q.item.expr i.val).1 planCap ∧
              pr.2 = (Expr.frameAt q.item.1 q.item.2.1 q.item.ann q.item.expr i.val).2) := by
          by_cases hbd : body = true
          · simp only [hbd, ↓reduceIte]
            have h1 := hbodyiff.mp hbd
            have h0 : 0 < q.item.ann.parts.length := by omega
            obtain ⟨p0, hp0, hp0rep⟩ := AnnRefRep.part hw hwrep.ann 0#usize (by simpa using h0)
            rw [hp0]
            simp only [bind_ok]
            obtain ⟨t, ht, htv⟩ := hp0rep.total
            rw [ht]
            simp only [bind_ok, lift]
            have hwf := hwrep.frames
            obtain ⟨s5, hs5, hs5v⟩ := Lemma.Proofs.spec_imp_exists
              (sat_add_spec (UScalar.cast UScalarTy.U128 t) w.frames (by rw [hwf]; omega))
            rw [hs5]
            simp only [bind_ok]
            have hfa : Expr.frameAt q.item.1 q.item.2.1 q.item.ann q.item.expr i.val =
                (q.item.ann.parts[0].total + q.item.1, true) := by
              unfold Expr.frameAt
              obtain ⟨hs1, hs2⟩ := h1
              have : q.item.ann.parts[0]? = some q.item.ann.parts[0] := by simp [h0]
              simp [hs1, hs2, this]
            refine ⟨(s5, true), rfl, ?_, ?_⟩
            · rw [hfa]
              simp only
              have hp0v : t.val = q.item.ann.parts[0].total := by simpa using htv
              rw [hs5v, cast_usize_u128, hp0v, hwf]
              omega
            · rw [hfa]
          · simp only [hbd, Bool.false_eq_true, ↓reduceIte]
            have hnb : ¬ (q.item.expr.bodyOp?.isSome = true ∧ i.val = 1) :=
              fun h => hbd (hbodyiff.mpr h)
            refine ⟨(w.frames, w.in_body), rfl, ?_, ?_⟩
            · unfold Expr.frameAt
              simp only [hnb, ↓reduceIte]
              exact hwrep.frames
            · unfold Expr.frameAt
              simp only [hnb, ↓reduceIte]
              exact hwrep.in_body
        rw [hfr]
        simp only [bind_ok]
        obtain ⟨fr1, fr2⟩ := fr
        simp only at hbfr
        rw [vec_idx i hu]
        simp only [bind_ok]
        obtain ⟨pr, hpr, hprep⟩ := AnnRefRep.part hw hwrep.ann i (by omega)
        rw [hpr]
        simp only [bind_ok]
        have hblw := hwrep.bl.length_eq
        have hv' : List.Forall₂ (fun (r : Usize) (n : Nat) => r.val = n)
            (alloc.vec.Vec.deref w.bl).val q.item.2.2.1 := by simpa using hwrep.bl
        step with lm_binders_of_part (alloc.vec.Vec.deref w.bl) q.item.2.2.1 hv' body
          (by simp only [Lemma.Proofs.deref_val]; omega) as ⟨bl', hbl'⟩
        have hpw := hwrep.path.length_eq
        step with extended_spec (alloc.vec.Vec.deref w.path) i
          (by simp only [Lemma.Proofs.deref_val]; omega) as ⟨v1, hv1⟩
        have hchild_mem : ((Expr.frameAt q.item.1 q.item.2.1 q.item.ann q.item.expr i.val).1,
            (Expr.frameAt q.item.1 q.item.2.1 q.item.ann q.item.expr i.val).2,
            Expr.ctxAt q.item.2.2.1 q.item.ann q.item.expr i.val, ei, xi) ∈
            childrenOf q.item.1 q.item.2.1 q.item.2.2.1 q.item.expr q.item.ann :=
          List.mem_of_getElem? hchild
        have hctx : Expr.ctxAt q.item.2.2.1 q.item.ann q.item.expr i.val =
            (if body = true then 0 :: q.item.2.2.1 else q.item.2.2.1) := by
          unfold Expr.ctxAt
          by_cases hbd : body = true
          · simp [hbd, hbodyiff.mp hbd]
          · have hnb : ¬ (q.item.expr.bodyOp?.isSome = true ∧ i.val = 1) :=
              fun h => hbd (hbodyiff.mpr h)
            simp [hbd, hnb]
        have hjud := judged_spec ⟨rp, ra, s, rows⟩ rp ra P A N hw hP hAll hl0 d dl hd
          { expr := u, ann := pr, frames := fr1, in_body := fr2, bl := bl', path := v1,
            parent := next, index := i, failing := false, mismatch := false }
          ((Expr.frameAt q.item.1 q.item.2.1 q.item.ann q.item.expr i.val).1,
            (Expr.frameAt q.item.1 q.item.2.1 q.item.ann q.item.expr i.val).2,
            Expr.ctxAt q.item.2.2.1 q.item.ann q.item.expr i.val, ei, xi)
          hereps (by rw [hxiv] at hprep; exact hprep) hbfr.1 (by simp [hbfr.2]) 
          (by rw [hctx]; exact hbl') (hkids _ hchild_mem)
        step with hjud as ⟨w1, hw1e, hw1a, hw1f, hw1b, hw1l, hw1p, hw1par, hw1ind, hw1fail, hw1mis⟩
        have hpush : cur.val.length < Usize.max := by omega
        step with alloc.vec.Vec.push_spec cur w1 hpush as ⟨cur1, hcur1⟩
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ?_, by omega⟩
        have hkid := kidsOf_get nx q i.val _ hchild
        rw [hcur1, hi1, List.take_add_one, hkid, ← List.append_assoc]
        simp only [Option.toList_some]
        refine List.rel_append hcur (List.Forall₂.cons ?_ List.Forall₂.nil)
        have hnl : NatRep i i.val := ⟨rfl, by omega⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [hw1e]; exact hereps
        · simp only [hw1a]; rw [hxiv] at hprep; exact hprep
        · simp only [hw1f]; exact hbfr.1
        · simp only [hw1b]; simp [hbfr.2]
        · simp only [hw1l, hctx]; exact hbl'
        · simp only [hw1p]
          unfold IndexPathRep
          rw [hv1]
          have hpath' : List.Forall₂ NatRep (alloc.vec.Vec.deref w.path).val q.path := by
            have h0 : List.Forall₂ NatRep w.path.val q.path := hwrep.path
            simpa using h0
          exact List.rel_append hpath' (List.Forall₂.cons hnl List.Forall₂.nil)
        · simp only [hw1par]; exact hnext
        · simp only [hw1ind]
        · exact hw1fail
        · exact hw1mis
      · simp only [hlt, hlc, ↓reduceIte, spec_ok]
        have hge : (lenKidsOf nx q).length ≤ i.val := by
          have : ¬ i.val < count.val := fun h => hlc (by scalar_tac)
          rw [hkl]; simp only [childrenOf, List.length_map, List.length_zipIdx, List.length_zip]
          omega
        have : i.val = (lenKidsOf nx q).length := by omega
        rw [this, List.take_length] at hcur
        exact hcur
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : (lenKidsOf nx q).length ≤ i.val := by
        have : ¬ i.val < parts.val.length := fun h => hlt ((vec_len_lt parts i).mpr h)
        rw [hkl]; simp only [childrenOf, List.length_map, List.length_zipIdx, List.length_zip]
        omega
      have : i.val = (lenKidsOf nx q).length := by omega
      rw [this, List.take_length] at hcur
      exact hcur
  · refine ⟨by simp, ?_⟩
    simpa using hT

end Lemma.Link
