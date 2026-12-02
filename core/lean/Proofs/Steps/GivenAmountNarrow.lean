module
public import Proofs.Steps.GivenAmountLoops

/-! Package F2-C2: `narrow_dimension` of a dimension in `i128` whose exponents fit an `i64`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem ga_cast_min : (IScalar.cast IScalarTy.I128 core.num.I64.MIN).val = -(2 ^ 63 : Int) := by
  rw [IScalar.val_mod_pow_greater_numBits _ _ (by decide)]
  unfold core.num.I64.MIN
  rw [IScalar.ofInt_val_eq (by simp [IScalarTy.numBits, I64.rMin])]
  simp [I64.rMin]

theorem ga_cast_max : (IScalar.cast IScalarTy.I128 core.num.I64.MAX).val = (2 ^ 63 : Int) - 1 := by
  rw [IScalar.val_mod_pow_greater_numBits _ _ (by decide)]
  unfold core.num.I64.MAX
  rw [IScalar.ofInt_val_eq (by simp [IScalarTy.numBits, I64.rMax])]
  simp [I64.rMax]

theorem ga_narrow_loop (d : Slice (Usize × I128)) (out : alloc.vec.Vec (Usize × I64)) (i : Usize)
    (hfit : ∀ p ∈ d.val, -(2 ^ 63 : Int) ≤ p.2.val ∧ p.2.val < 2 ^ 63)
    (hi : i.val ≤ d.val.length)
    (ho : out.val.map (fun p => (p.1, p.2.val)) = (d.val.take i.val).map (fun p => (p.1, p.2.val))) :
    eval.context.narrow_dimension_loop d out i ⦃ r =>
      r.val.map (fun p => (p.1, p.2.val)) = d.val.map (fun p => (p.1, p.2.val)) ⦄ := by
  unfold eval.context.narrow_dimension_loop eval.context.narrow_dimension_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × I64) × Usize) => d.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ d.val.length ∧
      q.1.val.map (fun p => (p.1, p.2.val)) = (d.val.take q.2.val).map (fun p => (p.1, p.2.val)))
  · rintro ⟨ou, j⟩ ⟨hj, hou⟩
    simp only at hj hou ⊢
    have hlen : d.val.length ≤ Usize.max := by
      have := Slice.len_val d
      scalar_tac
    by_cases hlt : j.val < d.val.length
    · have hcmp : j < Slice.len d := by
        have := Slice.len_val d
        scalar_tac
      simp only [hcmp, ↓reduceIte]
      have hx : d.val[j.val]? = some d.val[j.val] := List.getElem?_eq_getElem hlt
      have hidx : Slice.index_usize d j = ok d.val[j.val] := by
        simp [Slice.index_usize, hx]
      rw [hidx]
      simp only [bind_ok]
      have hf := hfit _ (List.getElem_mem hlt)
      generalize hxd : d.val[j.val] = xd at hf
      obtain ⟨xa, xb⟩ := xd
      have hf : -(2 ^ 63 : Int) ≤ xb.val ∧ xb.val < 2 ^ 63 := hf
      simp only [lift, bind_ok]
      have h1 : ¬ xb < IScalar.cast IScalarTy.I128 core.num.I64.MIN := by
        rw [IScalar.lt_equiv, ga_cast_min]; omega
      have h2 : ¬ xb > IScalar.cast IScalarTy.I128 core.num.I64.MAX := by
        rw [gt_iff_lt, IScalar.lt_equiv, ga_cast_max]; omega
      show (do
        massert ¬xb < IScalar.cast IScalarTy.I128 core.num.I64.MIN
        massert ¬xb > IScalar.cast IScalarTy.I128 core.num.I64.MAX
        let out1 ← alloc.vec.Vec.push ou (xa, IScalar.cast IScalarTy.I64 xb)
        let i7 ← j + 1#usize
        ok (cont (out1, i7)) : Result (ControlFlow _ _)) ⦃ _ ⦄
      simp only [massert, h1, h2, not_false_eq_true, ↓reduceIte, bind_ok]
      have hc : (IScalar.cast IScalarTy.I64 xb).val = xb.val :=
        IScalar.val_mod_pow_inBounds _ _ (by simpa [IScalarTy.numBits] using hf.1)
          (by simpa [IScalarTy.numBits] using hf.2)
      have hnl : ou.val.length < Usize.max := by
        have := congrArg List.length hou
        simp at this
        omega
      step as ⟨ou', hou'⟩
      step as ⟨j', hj'⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hou', hj', ← List.take_append_getElem hlt, List.map_append, List.map_append, hou]
      simp only [List.map_cons, List.map_nil, hc, List.append_cancel_left_eq, List.cons.injEq, and_true, Prod.mk.injEq]
      exact ⟨(congrArg Prod.fst hxd).symm, congrArg (fun p : Usize × I128 => p.2.val) hxd.symm⟩
    · have hcmp : ¬ (j < Slice.len d) := by
        have := Slice.len_val d
        scalar_tac
      simp only [hcmp, ↓reduceIte, spec_ok]
      have : j.val = d.val.length := by omega
      rw [hou, this]
      simp
  · exact ⟨hi, ho⟩

theorem ga_narrow (d : Slice (Usize × I128))
    (hfit : ∀ p ∈ d.val, -(2 ^ 63 : Int) ≤ p.2.val ∧ p.2.val < 2 ^ 63) :
    eval.context.narrow_dimension d ⦃ r =>
      r.val.map (fun p => (p.1, p.2.val)) = d.val.map (fun p => (p.1, p.2.val)) ⦄ :=
  ga_narrow_loop d _ 0#usize hfit (by simp) (by simp [alloc.vec.Vec.new])

end Lemma.Link

namespace Lemma.Link

open Lemma.Ir

theorem ga_find_map (n : List (Usize × I64)) (m : Nat) :
    (((n.map fun p => (p.1, p.2.val)).find? fun q => q.1.val == m).map Prod.snd) =
      (n.find? fun p => p.1.val == m).map fun p => p.2.val := by
  induction n with
  | nil => simp
  | cons p n ih =>
    by_cases h : p.1.val == m
    · simp [h]
    · simpa [List.find?_cons, h] using ih

theorem ga_find_unique (w : List (Usize × Int)) (hw : (w.map (·.1.val)).Pairwise (· < ·))
    {p : Usize × Int} (hp : p ∈ w) : (w.find? fun q => q.1.val == p.1.val) = some p := by
  induction w with
  | nil => simp at hp
  | cons q w ih =>
    rw [List.map_cons, List.pairwise_cons] at hw
    rcases List.mem_cons.mp hp with rfl | hp
    · simp
    · have hne : ¬ (q.1.val == p.1.val) = true := by
        have := hw.1 p.1.val (List.mem_map.mpr ⟨p, hp, rfl⟩)
        simp only [beq_iff_eq]; omega
      simp only [List.find?_cons, hne]
      exact ih hw.2 hp

/-- `factors_dimension_narrow` gives the dimension of the factors when it fits an `i64`. -/
theorem ga_factors_narrow (hFD : GvFactorsDim)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (fs : Slice (Usize × I64))
    (fl : List (Key × Nat × Nat × Int)) (hE : StepEnvCore ctx heap c L memo es)
    (hfl : fl.length < nameLimit)
    (hf : List.Forall₂ (fun (p : Usize × I64) (f : Key × Nat × Nat × Int) =>
      NatRep p.1 f.2.1 ∧ IntRep p.2 f.2.2.2) fs.val fl)
    (hFit : (c.prog.factorsDim fl).Fits64) :
    eval.context.Ctx.factors_dimension_narrow ctx fs ⦃ r => DimListRep r.val (c.prog.factorsDim fl) ⦄ := by
  unfold eval.context.Ctx.factors_dimension_narrow
  have hwide := hFD ctx heap c L memo es fs fl hE hfl hf
  step with hwide as ⟨v, hv⟩
  obtain ⟨hpw, hnm, hd⟩ := hv
  have hfit : ∀ p ∈ (alloc.vec.Vec.deref v).val, -(2 ^ 63 : Int) ≤ p.2.val ∧ p.2.val < 2 ^ 63 := by
    intro p hp
    have hp' : (p.1, (p.2 : Int)) ∈ v.val.map (fun p => (p.1, (p.2 : Int))) :=
      List.mem_map.mpr ⟨p, by simpa [alloc.vec.Vec.deref] using hp, rfl⟩
    have h1 := ga_find_unique _ hpw hp'
    have h2 := hd p.1.val
    rw [h1] at h2
    have h3 := hFit p.1.val
    simp only [Option.map_some, Option.getD_some] at h2
    rw [h2] at h3
    exact h3
  step with ga_narrow (alloc.vec.Vec.deref v) hfit as ⟨nv, hnv⟩
  have hmap : nv.val.map (fun p => (p.1, p.2.val)) = v.val.map (fun p => (p.1, p.2.val)) := by
    simpa [alloc.vec.Vec.deref] using hnv
  refine ⟨?_, ?_, ?_⟩
  · have := hpw
    have e1 : nv.val.map (·.1.val) = v.val.map (·.1.val) := by
      have := congrArg (List.map Prod.fst) hmap
      simpa [List.map_map, Function.comp_def, Prod.fst] using congrArg (List.map (fun p : Usize × Int => p.1.val)) hmap
    rw [e1]
    simpa [List.map_map, Function.comp_def] using hpw
  · intro p hp
    have hp' : (p.1, p.2.val) ∈ v.val.map (fun p => (p.1, p.2.val)) := by
      rw [← hmap]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp'
    have hq' : (q.1, (q.2 : Int)) ∈ v.val.map (fun p => (p.1, (p.2 : Int))) :=
      List.mem_map.mpr ⟨q, hq, rfl⟩
    obtain ⟨hq1, hq2⟩ := hnm _ hq'
    simp only [Prod.mk.injEq] at hqe
    rw [← hqe.1, ← hqe.2]
    exact ⟨hq1, hq2⟩
  · intro m
    rw [hd m]
    have := ga_find_map nv.val m
    rw [hmap] at this
    exact congrArg (fun o => o.getD 0) this

end Lemma.Link
