module
public import Specification.Link.Plan
public import Proofs.Plan.Pl2Base
public import Proofs.Plan.OccAnn
public import Proofs.Plan.MeasuresShapeParts

/-! The helpers of `plan::lengths`: what the types, the members and the evidence say. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

theorem lm_elem_inst_card {v : alloc.vec.Vec Usize} {s : Finset Nat} (h : SetRep v s) :
    v.val.length = 1 ↔ ∃ d, s = {d} := by
  obtain ⟨hp, -, rfl⟩ := h
  have hnd : (ids v).Nodup := hp.imp (fun {a b} h => ne_of_lt h)
  have hlen : (ids v).length = v.val.length := by simp [ids]
  rw [← hlen]
  constructor
  · intro h1
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
    exact ⟨x, by simp [hx]⟩
  · rintro ⟨d, hd⟩
    have hc : (ids v).toFinset.card = 1 := by rw [hd]; simp
    rw [List.toFinset_card_of_nodup hnd] at hc
    exact hc

theorem lm_is_seq (t : ir.syntax.Ty) (T : Ty) (h : TyRep t T) :
    plan.lengths.is_seq t ⦃ r => r = true ↔ T.IsSeq ⦄ := by
  cases t <;> cases T <;> simp_all [TyRep, plan.lengths.is_seq, Ty.IsSeq]

theorem lm_suppliable (t : ir.syntax.Ty) (T : Ty) (h : TyRep t T) :
    plan.lengths.suppliable t ⦃ r => r = true ↔ T.Suppliable ⦄ := by
  cases t with
  | Elem e =>
    cases T with
    | elem E =>
      cases e <;> cases E <;> simp_all [TyRep, ElemRep, plan.lengths.suppliable,
        plan.lengths.no_instance, Ty.Suppliable, Elem.NoInstance]
    | _ => simp [TyRep] at h
  | List e =>
    cases T with
    | list E =>
      cases e <;> cases E <;> simp_all [TyRep, ElemRep, plan.lengths.suppliable, Ty.Suppliable,
        Elem.NoInstance]
      rename_i v s
      rw [← lm_elem_inst_card h]
      constructor
      · intro h1; have := congrArg (fun x : Usize => x.val) h1; simpa using this
      · intro h1; apply UScalar.eq_of_val_eq; simpa using h1
    | _ => simp [TyRep] at h
  | Keyed v ps =>
    cases T with
    | keyed s qs => simp [plan.lengths.suppliable, Ty.Suppliable]
    | _ => simp [TyRep] at h

/-- `member_ty` is `Program.memberTy`. -/
theorem lm_member_ty (rp : ir.program.Program) (P : Program) (hP : ProgramRep rp P)
    (d label : Usize) (dl l : Nat) (hd : NatRep d dl) (hl : NatRep label l) :
    plan.measures.member_ty rp d label ⦃ r => match r with
      | none => P.memberTy dl l = none
      | some t => ∃ T, TyRep t T ∧ P.memberTy dl l = some T ⦄ := by
  unfold plan.measures.member_ty
  by_cases hlt : d < alloc.vec.Vec.len rp.definitions
  · simp only [hlt, ↓reduceIte]
    have hlt' : d.val < rp.definitions.val.length := (vec_len_lt rp.definitions d).mp hlt
    have hlen := hP.1.length_eq
    have hdP : dl < P.definitions.length := by rw [← hd.1]; omega
    obtain ⟨D, hD⟩ : ∃ D, P.definitions[dl]? = some D := ⟨P.definitions[dl], by simp [hdP]⟩
    obtain ⟨rd, hrd, hdr⟩ := forall₂_getElem?' hP.1 (i := dl) (b := D) hD
    have hrd' : rp.definitions.val[d.val]? = some rd := by rw [hd.1]; exact hrd
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hrd']
    simp only [bind_ok]
    step with Meas.find_member_rep hdr label as ⟨o, ho⟩
    cases o with
    | none =>
      have : D.member l = none := by rw [← hl.1]; exact ho
      simp [Program.memberTy, hD, this]
    | some k =>
      obtain ⟨mr, md, hmr, hmd, hrep⟩ := ho
      simp only []
      rw [vec_idx k hmr]
      simp only [bind_ok]
      have : D.member l = some md := by rw [← hl.1]; exact hmd
      rw [spec_ok]
      exact ⟨md.ty, hrep.2.1, by simp [Program.memberTy, hD, this]⟩
  · simp only [hlt, ↓reduceIte, spec_ok]
    have hlen := hP.1.length_eq
    have : ¬ d.val < rp.definitions.val.length := fun h => hlt ((vec_len_lt rp.definitions d).mpr h)
    have : P.definitions[dl]? = none := by
      apply List.getElem?_eq_none; rw [← hd.1]; omega
    simp [Program.memberTy, this]

theorem zip_get_ex {α β : Type} (xs : List α) (ys : List β) (j : Nat) (hj : j < (xs.zip ys).length) :
    ∃ x y, xs[j]? = some x ∧ ys[j]? = some y ∧ (xs.zip ys)[j]? = some (x, y) := by
  have hx : j < xs.length := by simp at hj; omega
  have hy : j < ys.length := by simp at hj; omega
  refine ⟨xs[j], ys[j], by simp [hx], by simp [hy], ?_⟩
  simp [hx, hy]

/-- The totals of the parts that the arguments bind to the label. -/
def boundSum (als : List (Nat × Expr)) (ps : List Ann) (l : Nat) : Nat :=
  (((als.zip ps).filter (fun p => p.1.1 = l)).map (·.2.total)).sum

theorem boundSum_take (als : List (Nat × Expr)) (ps : List Ann) (l j : Nat) (q : Nat × Expr)
    (p : Ann) (h : (als.zip ps)[j]? = some (q, p)) :
    (((als.zip ps).take (j + 1)).filter (fun p => p.1.1 = l)).map (·.2.total) =
      (((als.zip ps).take j).filter (fun p => p.1.1 = l)).map (·.2.total) ++
        (if q.1 = l then [p.total] else []) := by
  rw [List.take_add_one, h]
  simp only [Option.toList_some, List.filter_append, List.map_append]
  by_cases hq : q.1 = l <;> simp [hq]

/-- `bound_totals`: the totals of the parts of the evidence that the arguments bind to the label. -/
theorem lm_bound_totals (ra : ir.annotations.Annotations) (hw : WfAnnotations ra)
    (a : plan.AnnRef) (xa : Ann) (hrep : AnnRefRep ra a xa) (args : Slice ir.program.Argument)
    (als : List (Nat × Expr))
    (hl : List.Forall₂ (fun (r : ir.program.Argument) (q : Nat × Expr) => NatRep r.label q.1)
      args.val als) (l : Usize) (ln : Nat) (hln : NatRep l ln) :
    plan.lengths.bound_totals ra a args l ⦃ r =>
      r.val = min (boundSum als xa.parts ln) planCap ⦄ := by
  unfold plan.lengths.bound_totals
  obtain ⟨count, hcount, hcv⟩ := hrep.parts_len
  rw [hcount]
  simp only [bind_ok]
  unfold plan.lengths.bound_totals_loop plan.lengths.bound_totals_loop.body
  have hlen : args.val.length = als.length := hl.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : U128 × Usize) => (als.zip xa.parts).length - q.2.val)
    (inv := fun q => q.2.val ≤ (als.zip xa.parts).length ∧
      q.1.val = min ((((als.zip xa.parts).take q.2.val).filter (fun p => p.1.1 = ln)).map
        (·.2.total)).sum planCap)
  · rintro ⟨s, j⟩ ⟨hj, hs⟩
    simp only at hj hs ⊢
    by_cases hjl : j.val < (als.zip xa.parts).length
    · have h1 : j < Slice.len args := (slice_len_lt args j).mpr (by simp at hjl; omega)
      have h2 : j < count := by simp at hjl; scalar_tac
      simp only [h1, h2, ↓reduceIte]
      obtain ⟨q, p, hq, hp, hz⟩ := zip_get_ex als xa.parts j.val hjl
      obtain ⟨ar, har, hr⟩ := forall₂_getElem?' hl hq
      rw [slice_at j har]
      simp only [bind_ok]
      have hjp : j.val < xa.parts.length := by
        have := (List.getElem?_eq_some_iff.mp hp).1; exact this
      by_cases hlab : ar.label = l
      · simp only [hlab, ↓reduceIte]
        obtain ⟨pr, hpr, hprep⟩ := AnnRefRep.part hw hrep j hjp
        rw [hpr]
        simp only [bind_ok]
        obtain ⟨t, ht, htv⟩ := hprep.total
        rw [ht]
        simp only [bind_ok, lift]
        have hp' : xa.parts[j.val] = p := by
          have := (List.getElem?_eq_some_iff.mp hp).2; exact this
        have hq1 : q.1 = ln := by
          have : ar.label.val = q.1 := hr.1
          have h2 : l.val = ln := hln.1
          rw [← this, ← h2, hlab]
        have hc : (UScalar.cast UScalarTy.U128 t).val ≤ planCap := by
          rw [cast_usize_u128]; exact usize_le_cap _
        step with sat_add_spec s _ hc as ⟨s1, hs1⟩
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hs1, hs, cast_usize_u128, htv, hp', hj1, boundSum_take als xa.parts ln j.val q p hz]
        simp [hq1]
        omega
      · simp only [hlab, ↓reduceIte]
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        have hq1 : ¬ q.1 = ln := by
          intro h
          apply hlab
          apply UScalar.eq_of_val_eq
          rw [hr.1, hln.1]; exact h
        rw [hj1, boundSum_take als xa.parts ln j.val q p hz, hs]
        simp [hq1]
    · have : j.val = (als.zip xa.parts).length := by omega
      have hn : ¬ (j < Slice.len args ∧ j < count) := by
        rintro ⟨h1, h2⟩
        have := (slice_len_lt args j).mp h1
        simp at this hjl; scalar_tac
      by_cases h1 : j < Slice.len args
      · have h2 : ¬ j < count := fun h2 => hn ⟨h1, h2⟩
        simp only [h1, h2, ↓reduceIte, spec_ok]
        rw [hs, this, List.take_length]; rfl
      · simp only [h1, ↓reduceIte, spec_ok]
        rw [hs, this, List.take_length]; rfl
  · refine ⟨by simp, by simp⟩

end Lemma.Link
