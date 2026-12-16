module
public import Proofs.F1.DimMerge
public import Proofs.F1.Operands
public import Specification.Link.Dimensions
public import Proofs.Plan.MeasuresDimDecide
public import Proofs.Plan.TypesDim1
public import Proofs.Dimension
public import Proofs.Reports.PrimaryChain
public import Proofs.Steps.PureHas

/-! `Ctx::dimension_of_measure`, `Ctx::factors_dimension` and
`Ctx::factors_dimension_narrow` against `Program.dim` and `Program.factorsDim`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.F1

open Lemma.Ir

/-- The widening of a dimension, the loop of `dimension_of_measure`. -/
theorem dim_of_measure_loop_spec (d : alloc.vec.Vec (Usize × I64))
    (wide : alloc.vec.Vec (Usize × I128)) (i : Usize) (hi : i.val ≤ d.val.length)
    (hw : wide.val.map (fun p => (p.1, p.2.val)) = (d.val.take i.val).map (fun p => (p.1, p.2.val))) :
    eval.context.Ctx.dimension_of_measure_loop d wide i ⦃ r =>
      r.val.map (fun p => (p.1, p.2.val)) = d.val.map (fun p => (p.1, p.2.val)) ⦄ := by
  unfold eval.context.Ctx.dimension_of_measure_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × I128) × Usize) => d.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ d.val.length ∧
      q.1.val.map (fun p => (p.1, p.2.val)) = (d.val.take q.2.val).map (fun p => (p.1, p.2.val)))
  · rintro ⟨w, j⟩ ⟨hj, hq⟩
    simp only at hj hq ⊢
    unfold eval.context.Ctx.dimension_of_measure_loop.body
    have hl := alloc.vec.Vec.len_val d
    by_cases hlt : j < alloc.vec.Vec.len d
    · have hjl : j.val < d.val.length := by scalar_tac
      obtain ⟨⟨x1, x2⟩, hx⟩ : ∃ x, d.val[j.val]? = some x := ⟨_, List.getElem?_eq_getElem hjl⟩
      have hid : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Usize × I64)) d j =
          ok (x1, x2) := by
        simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hx]
      simp only [hlt, ↓reduceIte, hid, bind_ok]
      have hcast : (IScalar.cast .I128 x2).val = x2.val :=
        IScalar.val_mod_pow_greater_numBits _ _ (by simp [IScalarTy.numBits])
      have hwl : w.val.length = j.val := by
        have := congrArg List.length hq
        simpa [Nat.min_eq_left hj] using this
      have hdp : d.val.length ≤ Usize.max := d.property
      have hbd : w.val.length < Usize.max := by omega
      simp only [lift, bind_ok]
      step as ⟨w1, hw1⟩
      step as ⟨j1, hj1⟩
      have hj1v : j1.val = j.val + 1 := by scalar_tac
      refine ⟨by omega, ?_, by omega⟩
      rw [hj1v, hw1, List.take_add_one, hx]
      simp [hq, hcast]
    · have hjv : j.val = d.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte, spec_ok]
      rw [hjv, List.take_length] at hq
      exact hq
  · exact ⟨hi, hw⟩

/-- The exponent of a measure in a vector, as `DimWide` reads it. -/
def wideVal (v : List (Usize × I128)) (m : Nat) : Int :=
  ((v.map fun p => (p.1, p.2.val)).find? (fun p => p.1.val == m) |>.map fun p => p.2).getD 0

theorem wideVal_find (v : List (Usize × I128)) (m : Nat) :
    wideVal v m = ((v.find? fun x => x.1.val == m).map fun p => p.2.val).getD 0 := by
  simp [wideVal, List.find?_map, Function.comp_def, Option.map_map]

theorem valOf_conv (v : List (Usize × I128)) (m : Nat) :
    valOf (conv v) m = ((v.find? fun x => x.1.val == m).map fun p => p.2.val).getD 0 := by
  simp [valOf, conv, List.find?_map, Function.comp_def, Option.map_map]

theorem wideVal_eq (v : List (Usize × I128)) (m : Nat) : wideVal v m = valOf (conv v) m := by
  rw [wideVal_find, valOf_conv]

theorem dimWide_of_conv {v : List (Usize × I128)} {d : Dimension} (hs : KSorted (conv v))
    (hv : ∀ p ∈ v, p.1.val < nameLimit ∧ p.2.val ≠ 0) (hd : ∀ m, d m = valOf (conv v) m) :
    DimWide (v.map fun p => (p.1, p.2.val)) d := by
  refine ⟨?_, ?_, fun m => ?_⟩
  · simpa [KSorted, conv, List.map_map, Function.comp_def] using hs
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hv q hq
  · rw [hd m, ← wideVal_eq]
    rfl

/-- The measure of a dimension of the heap and the exponent of it are what `Program.dim` says: the
dimension of a measure of a planned program. -/
theorem dimension_of_measure_spec {ctx : eval.context.Ctx} {c : Ctx}
    (hrep : ProgramRep ctx.program c.prog) (hP : c.prog.Encodable) (space : Meas.DimRoom c.prog.measures.length) (m : Usize) :
    eval.context.Ctx.dimension_of_measure ctx m ⦃ r =>
      DimWide (r.val.map fun p => (p.1, p.2.val)) (c.prog.dim m.val) ⦄ := by
  unfold eval.context.Ctx.dimension_of_measure
  step with Meas.dim_spec_of_room hrep space hP m as ⟨o, ho⟩
  cases o with
  | none =>
    exact absurd (hP.2.2 m.val) ho
  | some v =>
    simp only
    have hl : v.val.length ≤ Usize.max := v.property
    have := dim_of_measure_loop_spec v (alloc.vec.Vec.new (Usize × I128)) 0#usize (by simp) (by simp [alloc.vec.Vec.new])
    step with this as ⟨r, hr⟩
    rw [hr]
    obtain ⟨hsh, hlt, hvd⟩ := ho
    refine ⟨?_, ?_, fun m' => ?_⟩
    · simpa [List.map_map, Function.comp_def] using hsh
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact hlt q hq
    · rw [hvd m']
      simp [List.find?_map, Function.comp_def, Option.map_map]

/-- The dimension of a measure of a well formed program has exponents within 1,024. -/
theorem dim_bound {P : Program} (hM : ∀ i, P.MeasureOk i) (m k : Nat) :
    ((P.dim m) k).natAbs ≤ 1024 := by
  cases hm : P.measures[m]? with
  | none =>
    have : P.dim m = 0 := by
      unfold Program.dim
      exact P.dimFuel_none hm _
    simp [this]
  | some md =>
    cases md with
    | own =>
      rw [Program.dim_own hm]
      by_cases h : m = k <;> simp [h]
    | derived fs =>
      exact (hM m).1 fs hm |>.2.2.2 k

/-- The number of entries of a dimension of the heap. -/
theorem dim_length {n : Nat} {v : List (Usize × I128)} (hs : KSorted (conv v))
    (hv : ∀ p ∈ v, p.1.val < n) : v.length ≤ n := by
  have := HeapSpec.pairwise_lt_length_le (n := n) hs (by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q, hq, e⟩ := List.mem_map.mp hp
    rw [← e]
    exact hv q hq)
  simpa [conv] using this

theorem mem_conv {v : List (Usize × I128)} {p : Usize × I128} (h : p ∈ v) :
    (p.1.val, p.2.val) ∈ conv v := List.mem_map.mpr ⟨p, h, rfl⟩

theorem exists_of_mem_conv {v : List (Usize × I128)} {q : Nat × Int} (h : q ∈ conv v) :
    ∃ p ∈ v, (p.1.val, p.2.val) = q := List.mem_map.mp h

theorem conv_of_dimWide {v : List (Usize × I128)} {d : Dimension}
    (h : DimWide (v.map fun p => (p.1, p.2.val)) d) :
    KSorted (conv v) ∧ (∀ p ∈ v, p.1.val < nameLimit ∧ p.2.val ≠ 0) ∧ ∀ m, d m = valOf (conv v) m := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun p hp => h2 _ (List.mem_map.mpr ⟨p, hp, rfl⟩), fun m => ?_⟩
  · simpa [KSorted, conv, List.map_map, Function.comp_def] using h1
  · rw [h3 m, ← wideVal_eq]
    rfl

theorem valOf_of_mem {l : List (Nat × Int)} (hs : KSorted l) {p : Nat × Int} (hp : p ∈ l) :
    valOf l p.1 = p.2 := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    obtain ⟨h1, h2⟩ := kSorted_cons.mp hs
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [valOf_cons]
    · rw [valOf_cons, ite_eq_right_iff.mpr (fun he => absurd he (by have := h1 p hp; omega))]
      exact ih h2 hp

theorem factorsDim_take_succ (P : Program) (fl : List (Key × Nat × Nat × Int)) (i : Nat)
    {f : Key × Nat × Nat × Int} (hf : fl[i]? = some f) :
    P.factorsDim (fl.take (i + 1)) = P.factorsDim (fl.take i) + f.2.2.2 • P.dim f.2.1 := by
  unfold Program.factorsDim
  rw [List.take_add_one, hf]
  simp [List.map_append, List.sum_append]

/-- Partial sums of supplied factors can only contain measures declared by the program. -/
theorem factor_prefix_support {P : Program} {m : Nat} (fl : List (Key × Nat × Nat × Int))
    (h : P.factorsDim fl m ≠ 0) : m < P.measures.length := by
  induction fl with
  | nil => simp [Program.factorsDim] at h
  | cons f fs ih =>
    by_cases hz : P.dim f.2.1 m = 0
    · apply ih
      simpa [Program.factorsDim, hz] using h
    · exact (List.getElem?_eq_some_iff.mp
        (Primary.support_dimFuel P P.measures.length f.2.1 m (Finsupp.mem_support_iff.mpr hz))).1

/-- The loop of `factors_dimension`. -/
theorem factors_loop_spec {ctx : eval.context.Ctx} {c : Ctx} (hrep : ProgramRep ctx.program c.prog)
    (hP : c.prog.Encodable) (space : Meas.DimRoom c.prog.measures.length) (hM : ∀ i, c.prog.MeasureOk i) (fs : Slice (Usize × I64))
    (fl : List (Key × Nat × Nat × Int)) (hlen : fs.val.length < nameLimit)
    (hfl : List.Forall₂ (fun (p : Usize × I64) (f : Key × Nat × Nat × Int) =>
      NatRep p.1 f.2.1 ∧ IntRep p.2 f.2.2.2) fs.val fl)
    (sum : alloc.vec.Vec (Usize × I128)) (i : Usize) (hi : i.val ≤ fs.val.length)
    (hs : KSorted (conv sum.val)) (hv : ∀ p ∈ sum.val, p.1.val < nameLimit ∧ p.2.val ≠ 0)
    (hb : ∀ p ∈ sum.val, p.2.val.natAbs ≤ i.val * (2 ^ 63 * 1024))
    (hd : ∀ m, valOf (conv sum.val) m = c.prog.factorsDim (fl.take i.val) m) :
    eval.context.Ctx.factors_dimension_loop ctx.program ctx.annotations ctx.tables ctx.request fs
      sum i ⦃ r =>
      KSorted (conv r.val) ∧ (∀ p ∈ r.val, p.1.val < nameLimit ∧ p.2.val ≠ 0) ∧
        ∀ m, valOf (conv r.val) m = c.prog.factorsDim fl m ⦄ := by
  have hfll := hfl.length_eq
  have hmax := space.1
  unfold eval.context.Ctx.factors_dimension_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × I128) × Usize) => fs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ fs.val.length ∧ KSorted (conv q.1.val) ∧
      (∀ p ∈ q.1.val, p.1.val < nameLimit ∧ p.2.val ≠ 0) ∧
      (∀ p ∈ q.1.val, p.2.val.natAbs ≤ q.2.val * (2 ^ 63 * 1024)) ∧
      ∀ m, valOf (conv q.1.val) m = c.prog.factorsDim (fl.take q.2.val) m)
  · rintro ⟨w, j⟩ ⟨hj, hws, hwv, hwb, hwd⟩
    simp only at hj hws hwv hwb hwd ⊢
    unfold eval.context.Ctx.factors_dimension_loop.body
    have hl := Slice.len_val fs
    by_cases hlt : j < Slice.len fs
    · have hjl : j.val < fs.val.length := by scalar_tac
      obtain ⟨⟨x1, x2⟩, hx⟩ : ∃ x, fs.val[j.val]? = some x := ⟨_, List.getElem?_eq_getElem hjl⟩
      obtain ⟨f, hf, hfx⟩ : ∃ f, fl[j.val]? = some f ∧ NatRep x1 f.2.1 ∧ IntRep x2 f.2.2.2 := by
        have hjf : j.val < fl.length := by omega
        obtain ⟨f, hf⟩ : ∃ f, fl[j.val]? = some f := ⟨_, List.getElem?_eq_getElem hjf⟩
        exact ⟨f, hf, forall₂_getElem?' hfl hx hf⟩
      have ix : Slice.index_usize fs j = ok (x1, x2) := by simp [Slice.index_usize, hx]
      simp only [hlt, ↓reduceIte, ix, bind_ok]
      step with dimension_of_measure_spec hrep hP space x1 as ⟨d, hdw⟩
      obtain ⟨hds, hdv, hdd⟩ := conv_of_dimWide hdw
      have hmx : x1.val = f.2.1 := hfx.1.1
      have hkx : x2.val = f.2.2.2 := hfx.2.1
      have hdb : ∀ p ∈ d.val, p.2.val.natAbs ≤ 1024 := by
        intro p hp
        have h1 := valOf_of_mem hds (mem_conv hp)
        have h2 := hdd p.1.val
        simp only at h1
        rw [← h1, ← h2]
        exact dim_bound hM _ _
      have hk63 : x2.val.natAbs ≤ 2 ^ 63 := by
        have h1 : -2 ^ 63 ≤ x2.val := by scalar_tac
        have h2 : x2.val ≤ 2 ^ 63 := by scalar_tac
        omega
      have hjn : j.val < nameLimit := by omega
      have hwlen : w.val.length ≤ c.prog.measures.length := by
        apply dim_length hws
        intro p hp
        apply factor_prefix_support (fl.take j.val)
        rw [← hwd p.1.val, valOf_of_mem hws (mem_conv hp)]
        exact (hwv p hp).2
      have hdlen : d.val.length ≤ c.prog.measures.length := by
        apply dim_length hds
        intro p hp
        have hnz : c.prog.dim x1.val p.1.val ≠ 0 := by
          rw [hdd p.1.val, valOf_of_mem hds (mem_conv hp)]
          exact (hdv p hp).2
        exact (List.getElem?_eq_some_iff.mp
          (Primary.support_dimFuel c.prog c.prog.measures.length x1.val p.1.val
            (Finsupp.mem_support_iff.mpr hnz))).1
      have hn32 : nameLimit = 2 ^ 32 := rfl
      have hmerge := dimension_plus_multiple_spec
        (alloc.vec.Vec.deref w) (alloc.vec.Vec.deref d) x2 (j.val * (2 ^ 63 * 1024)) 1024
        (by simpa [s1_deref_val] using hwb) (by simpa [s1_deref_val] using hdb)
        (by
          have : x2.val.natAbs * 1024 ≤ 2 ^ 63 * 1024 := Nat.mul_le_mul_right _ hk63
          have : j.val * (2 ^ 63 * 1024) ≤ 2 ^ 32 * (2 ^ 63 * 1024) :=
            Nat.mul_le_mul_right _ (by omega)
          omega)
        (by simp only [s1_deref_val]; omega)
      step with hmerge as ⟨sum1, hsum1⟩
      step as ⟨i4, hi4⟩
      have hi4v : i4.val = j.val + 1 := by scalar_tac
      simp only [s1_deref_val] at hsum1
      have hwn : ∀ p ∈ conv w.val, p.2 ≠ 0 := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := exists_of_mem_conv hq
        exact (hwv p hp).2
      have hsn := mergeD_nozero x2.val (conv w.val) (conv d.val) hwn
      refine ⟨by omega, ?_, ?_, ?_, ?_, by omega⟩
      · rw [hsum1]; exact mergeD_sorted _ _ _ hws hds
      · intro p hp
        have hq : (p.1.val, p.2.val) ∈ conv sum1.val := mem_conv hp
        rw [hsum1] at hq
        refine ⟨?_, hsn _ hq⟩
        rcases mergeD_keys _ _ _ _ hq with ⟨q, hq', e⟩ | ⟨q, hq', e⟩
        · obtain ⟨r, hr, rfl⟩ := exists_of_mem_conv hq'
          have e' : r.1.val = p.1.val := e
          rw [← e']; exact (hwv r hr).1
        · obtain ⟨r, hr, rfl⟩ := exists_of_mem_conv hq'
          have e' : r.1.val = p.1.val := e
          rw [← e']; exact (hdv r hr).1
      · intro p hp
        have hq : (p.1.val, p.2.val) ∈ conv sum1.val := mem_conv hp
        rw [hsum1] at hq
        have := mergeD_bound x2.val (j.val * (2 ^ 63 * 1024)) 1024 (conv w.val) (conv d.val)
          (fun q hq' => by
            obtain ⟨r, hr, rfl⟩ := exists_of_mem_conv hq'
            exact hwb r hr)
          (fun q hq' => by
            obtain ⟨r, hr, rfl⟩ := exists_of_mem_conv hq'
            exact hdb r hr) _ hq
        simp only at this
        rw [hi4v]
        have h3 : x2.val.natAbs * 1024 ≤ 2 ^ 63 * 1024 := Nat.mul_le_mul_right _ hk63
        calc p.2.val.natAbs ≤ j.val * (2 ^ 63 * 1024) + x2.val.natAbs * 1024 := this
          _ ≤ (j.val + 1) * (2 ^ 63 * 1024) := by nlinarith
      · intro m
        rw [hsum1, mergeD_val _ _ _ hws hds, hwd m, hi4v,
          factorsDim_take_succ c.prog fl j.val hf, ← hdd m, hkx, hmx]
        simp
    · have hjv : j.val = fs.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte, spec_ok]
      rw [hjv] at hwd
      refine ⟨hws, hwv, fun m => ?_⟩
      rw [hwd m, hfll, List.take_length]
  · exact ⟨hi, hs, hv, hb, hd⟩

/-- `Ctx::factors_dimension` is `Program.factorsDim`. -/
theorem factors_dimension_spec {ctx : eval.context.Ctx} {c : Ctx}
    (hrep : ProgramRep ctx.program c.prog) (hP : c.prog.Encodable) (space : Meas.DimRoom c.prog.measures.length)
    (hM : ∀ i, c.prog.MeasureOk i) (fs : Slice (Usize × I64)) (fl : List (Key × Nat × Nat × Int))
    (hlen : fs.val.length < nameLimit)
    (hfl : List.Forall₂ (fun (p : Usize × I64) (f : Key × Nat × Nat × Int) =>
      NatRep p.1 f.2.1 ∧ IntRep p.2 f.2.2.2) fs.val fl) :
    eval.context.Ctx.factors_dimension ctx fs ⦃ r =>
      DimWide (r.val.map fun p => (p.1, p.2.val)) (c.prog.factorsDim fl) ⦄ := by
  unfold eval.context.Ctx.factors_dimension
  have := factors_loop_spec hrep hP space hM fs fl hlen hfl (alloc.vec.Vec.new (Usize × I128)) 0#usize
    (by simp) (by simp [conv, alloc.vec.Vec.new, KSorted]) (by simp [alloc.vec.Vec.new])
    (by simp [alloc.vec.Vec.new]) (by
      intro m
      simp [alloc.vec.Vec.new, valOf_nil, Program.factorsDim, conv])
  refine spec_mono this ?_
  intro r ⟨h1, h2, h3⟩
  exact dimWide_of_conv h1 h2 (fun m => (h3 m).symm)

/-- The loop of `narrow_dimension`. -/
theorem narrow_loop_spec (d : Slice (Usize × I128)) (out : alloc.vec.Vec (Usize × I64)) (i : Usize)
    (hfit : ∀ p ∈ d.val, -2 ^ 63 ≤ p.2.val ∧ p.2.val < 2 ^ 63) (hi : i.val ≤ d.val.length)
    (ho : out.val.map (fun p => (p.1, p.2.val)) = (d.val.take i.val).map (fun p => (p.1, p.2.val))) :
    eval.context.narrow_dimension_loop d out i ⦃ r =>
      r.val.map (fun p => (p.1, p.2.val)) = d.val.map (fun p => (p.1, p.2.val)) ⦄ := by
  unfold eval.context.narrow_dimension_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × I64) × Usize) => d.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ d.val.length ∧
      q.1.val.map (fun p => (p.1, p.2.val)) = (d.val.take q.2.val).map (fun p => (p.1, p.2.val)))
  · rintro ⟨w, j⟩ ⟨hj, hq⟩
    simp only at hj hq ⊢
    unfold eval.context.narrow_dimension_loop.body
    have hl := Slice.len_val d
    by_cases hlt : j < Slice.len d
    · have hjl : j.val < d.val.length := by scalar_tac
      obtain ⟨⟨x1, x2⟩, hx⟩ : ∃ x, d.val[j.val]? = some x := ⟨_, List.getElem?_eq_getElem hjl⟩
      have ix : Slice.index_usize d j = ok (x1, x2) := by simp [Slice.index_usize, hx]
      simp only [hlt, ↓reduceIte, ix, bind_ok]
      have hf := hfit _ (List.mem_of_getElem? hx)
      simp only at hf
      have hmin : (IScalar.cast .I128 core.num.I64.MIN).val = -2 ^ 63 := by
        rw [IScalar.val_mod_pow_greater_numBits _ _ (by simp [IScalarTy.numBits])]
        simp [core.num.I64.MIN, I64.rMin]
      have hmax : (IScalar.cast .I128 core.num.I64.MAX).val = 2 ^ 63 - 1 := by
        rw [IScalar.val_mod_pow_greater_numBits _ _ (by simp [IScalarTy.numBits])]
        simp [core.num.I64.MAX, I64.rMax]
      have hw : w.val.length = j.val := by
        have := congrArg List.length hq
        simpa [Nat.min_eq_left hj] using this
      have hdp : d.val.length ≤ Usize.max := d.property
      step*
      · have hc : i6.val = x2.val := by
          rw [i6_post, IScalar.cast_val_eq]
          simp only [IScalarTy.numBits]
          have h64 : min 64 128 = 64 := rfl
          simp only [h64]
          apply Int.bmod_eq_of_le <;> omega
        refine ⟨by omega, ?_, by omega⟩
        have hv : (x1, i6).2.val = x2.val := hc
        rw [out1_post, i7_post, List.take_add_one, hx]
        simp [hq, hc]
    · have hjv : j.val = d.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte, spec_ok]
      rw [hjv, List.take_length] at hq
      exact hq
  · exact ⟨hi, ho⟩

theorem dimListRep_of_wide {v : List (Usize × I64)} {d : Dimension}
    (h : DimWide (v.map fun p => (p.1, p.2.val)) d) : DimListRep v d := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun m => ?_⟩
  · simpa [List.map_map, Function.comp_def] using h1
  · intro p hp
    exact h2 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  · rw [h3 m]
    simp [List.find?_map, Function.comp_def, Option.map_map]

theorem narrow_dimension_spec (s : Slice (Usize × I128)) (d : Dimension)
    (hw : DimWide (s.val.map fun p => (p.1, p.2.val)) d) (hfit : d.Fits64) :
    eval.context.narrow_dimension s ⦃ r => DimListRep r.val d ⦄ := by
  obtain ⟨hs, hv, hd⟩ := conv_of_dimWide hw
  have hf : ∀ p ∈ s.val, -2 ^ 63 ≤ p.2.val ∧ p.2.val < 2 ^ 63 := by
    intro p hp
    have h1 := valOf_of_mem hs (mem_conv hp)
    have h2 := hd p.1.val
    simp only at h1
    rw [h1] at h2
    have := hfit p.1.val
    rw [h2] at this
    exact this
  unfold eval.context.narrow_dimension
  have := narrow_loop_spec s (alloc.vec.Vec.new (Usize × I64)) 0#usize hf (by simp)
    (by simp [alloc.vec.Vec.new])
  refine spec_mono this ?_
  intro r hr
  apply dimListRep_of_wide
  rw [hr]
  exact hw

theorem envParts {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (h : StepEnvCore ctx heap c L memo es) :
    ProgramRep ctx.program c.prog ∧ c.prog.Encodable ∧
      Meas.DimRoom c.prog.measures.length ∧ ∀ i, c.prog.MeasureOk i := by
  have plan := h.2.2.2.2.1.planned
  exact ⟨h.1.1, h.2.2.1.1, .of_small (Nat.le_of_not_gt fun lt =>
    plan.hsmall (Or.inr (Or.inl lt))), plan.haccepted.htyped.2.1⟩

end Lemma.Link.F1

namespace Lemma.Link

open Lemma.Ir Lemma.Link.F1

theorem Helper.dimOfMeasure_proof : Helper.dimOfMeasure := by
  intro ctx heap c L memo es m h
  obtain ⟨hrep, hP, space, _⟩ := envParts h
  exact s1_spec_exists (dimension_of_measure_spec hrep hP space m)

theorem Helper.factorsDim_proof : Helper.factorsDim := by
  intro ctx heap c L memo es fs fl h hlen hfl
  obtain ⟨hrep, hP, space, hM⟩ := envParts h
  exact s1_spec_exists (factors_dimension_spec hrep hP space hM fs fl hlen hfl)

theorem Helper.factorsDimNarrow_proof : Helper.factorsDimNarrow := by
  intro ctx heap c L memo es fs fl h hlen hfl hfit
  obtain ⟨hrep, hP, space, hM⟩ := envParts h
  obtain ⟨v, hv, hw⟩ := s1_spec_exists (factors_dimension_spec hrep hP space hM fs fl hlen hfl)
  unfold eval.context.Ctx.factors_dimension_narrow
  rw [hv]
  simp only [bind_ok]
  obtain ⟨r, hr, hrr⟩ := s1_spec_exists (narrow_dimension_spec (alloc.vec.Vec.deref v) _
    (by simpa [s1_deref_val] using hw) hfit)
  exact ⟨r, hr, hrr⟩

end Lemma.Link
