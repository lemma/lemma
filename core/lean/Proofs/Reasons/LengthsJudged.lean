module
public import Specification.Link.Plan
public import Proofs.Reasons.LengthsLocal
public import Proofs.Reasons.LengthsWalk
public import Proofs.Plan.OccParts
public import Proofs.Plan.BoundSize

/-! The Rust positions of the walk of `lengths_reasons`: what `extended` and `judged` do. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open Classical

/-- A position of the Rust worklist stands for a position of the Lean worklist. -/
structure WalkedRep (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (N d : Nat) (w : plan.lengths_reasons.Walked) (p : LPos) : Prop where
  expr : ExprRep rp.exprs.nodes.val w.expr.val p.item.expr
  ann : AnnRefRep ra w.ann p.item.ann
  frames : w.frames.val = min p.item.1 planCap
  in_body : w.in_body = p.item.2.1
  bl : List.Forall₂ (fun (r : Usize) (n : Nat) => r.val = n) w.bl.val p.item.2.2.1
  path : IndexPathRep w.path p.path
  parent : w.parent.val = p.parent
  index : w.index.val = p.idx
  failing : w.failing = true ↔ ¬ LocOk P A N d p.item
  mismatch : w.mismatch = true ↔ p.item.ann.parts.length ≠ p.item.expr.parts.length

/-- `extended`: the path with one more index. -/
theorem extended_spec (path : Slice Usize) (i : Usize) (hlen : path.val.length < Usize.max) :
    plan.lengths_reasons.extended path i ⦃ r => r.val = path.val ++ [i] ⦄ := by
  unfold plan.lengths_reasons.extended
  step with to_vec_usize_spec path as ⟨out, hout⟩
  have hpush : out.val.length < Usize.max := by rw [hout]; exact hlen
  step with alloc.vec.Vec.push_spec out i hpush as ⟨out1, hout1⟩
  rw [hout1, hout]

/-- `judged`: the fields of the position are kept, and the local checks are those of `LocOk`. -/
theorem judged_spec (lens : plan.lengths.Lengths) (rp : ir.program.Program)
    (ra : ir.annotations.Annotations) (P : Program) (A : Annotations) (N : Nat)
    (hw : WfAnnotations ra) (hP : ProgramRep rp P) (hAll : AnnRepAll ra A)
    (hl : LengthsRep lens rp ra P A N) (d : Usize) (dl : Nat) (hd : NatRep d dl)
    (w : plan.lengths_reasons.Walked) (li : LItem)
    (hexpr : ExprRep rp.exprs.nodes.val w.expr.val li.expr) (hann : AnnRefRep ra w.ann li.ann)
    (hF : w.frames.val = min li.1 planCap) (hb : w.in_body = li.2.1)
    (hbl : List.Forall₂ (fun (r : Usize) (n : Nat) => r.val = n) w.bl.val li.2.2.1)
    (hcnt : li.expr.parts.length < nameLimit) :
    plan.lengths_reasons.judged lens d w ⦃ w' =>
      w'.expr = w.expr ∧ w'.ann = w.ann ∧ w'.frames = w.frames ∧ w'.in_body = w.in_body ∧
      w'.bl = w.bl ∧ w'.path = w.path ∧ w'.parent = w.parent ∧ w'.index = w.index ∧
      (w'.failing = true ↔ ¬ LocOk P A N dl li) ∧
      (w'.mismatch = true ↔ li.ann.parts.length ≠ li.expr.parts.length) ⦄ := by
  have hp : lens.program = rp := hl.1
  have ha : lens.annotations = ra := hl.2.1
  unfold plan.lengths_reasons.judged
  rw [ha, hp]
  obtain ⟨n, hn⟩ := PremNode_of_rep hexpr
  simp only [alloc.vec.Vec.index_slice_index]
  rw [vec_idx w.expr hn]
  simp only [bind_ok]
  have hfit := nodeParts_fit_of_counted hexpr hn hcnt
  obtain ⟨parts, hparts, hids⟩ := node_parts_ids n hfit
  rw [hparts]
  simp only [bind_ok]
  obtain ⟨i4, hi4, hi4v⟩ := AnnRefRep.parts_len hann
  rw [hi4]
  simp only [bind_ok]
  have hpr := ExprRep.parts_rep hexpr hn
  have hparts_rep : List.Forall₂ (ExprRep rp.exprs.nodes.val) (ids parts) li.expr.parts := by
    rw [hids]; exact hpr
  have hplen : parts.val.length = li.expr.parts.length := by
    have := hparts_rep.length_eq; simpa [ids] using this
  have hlv : (alloc.vec.Vec.len parts).val = li.expr.parts.length := by
    rw [alloc.vec.Vec.len_val]; exact hplen
  have hmis : (alloc.vec.Vec.len parts != i4) = true ↔
      li.ann.parts.length ≠ li.expr.parts.length := by
    simp only [bne_iff_ne, ne_eq]
    constructor
    · intro h h2
      apply h
      apply UScalar.eq_of_val_eq
      rw [hlv, hi4v]
      exact h2.symm
    · intro h h2
      apply h
      have := congrArg (fun x : Usize => x.val) h2
      simp only [hlv, hi4v] at this
      exact this.symm
  by_cases hne : (alloc.vec.Vec.len parts != i4) = true
  · simp only [hne, ↓reduceIte]
    rw [spec_ok]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · constructor
      · intro _ h
        exact (hmis.mp hne) h.1
      · intro _; rfl
    · simp [hmis.mp hne]
  · simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hlen2 : li.ann.parts.length = li.expr.parts.length := by
      by_contra hc
      exact hne (hmis.mpr hc)
    have hbl' : List.Forall₂ (fun (r : Usize) (n : Nat) => r.val = n) (alloc.vec.Vec.deref w.bl).val
        li.2.2.1 := by simpa using hbl
    have htl := lr_total_local lens rp ra P A N hw hP hAll hl d dl hd w.frames li.1 hF w.in_body
      w.ann li.ann hann hexpr hn
    step with htl as ⟨b, hb2⟩
    rw [hb] at hb2
    by_cases hbt : b = true
    · simp only [hbt, ↓reduceIte]
      have hls := lr_long_self lens rp ra P A N hw hP hAll hl d dl hd
        (alloc.vec.Vec.deref w.bl) li.2.2.1 hbl' w.ann li.ann hann hexpr hn
      step with hls as ⟨b1, hb1⟩
      have hTL := hb2.mp hbt
      refine ⟨?_, ?_⟩
      · simp only [decide_eq_true_eq]
        constructor
        · intro h hloc
          exact h (hb1.mpr hloc.2.2)
        · intro h hb1t
          exact h ⟨hlen2, hTL, hb1.mp hb1t⟩
      · exact ⟨fun h => absurd h (by simp), fun h => absurd hlen2 h⟩
    · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
      rw [spec_ok]
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · simp only [LocOk, Expr.LongLocal, true_iff]
        intro h
        exact hbt (hb2.mpr h.2.1)
      · exact ⟨fun h => absurd h (by simp), fun h => absurd hlen2 h⟩

end Lemma.Link
