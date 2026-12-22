module
public import Proofs.F1.DimMerge
public import Proofs.F1.Operands
public import Specification.Link.Dimensions
public import Proofs.F1.DimStorage
public import Proofs.Plan.TypesDim1
public import Proofs.Dimension
public import Proofs.Steps.PureHas
public import Proofs.CommonRust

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
    (hv : ∀ p ∈ v, p.1.val < measureLimit ∧ p.2.val ≠ 0) (hd : ∀ m, d m = valOf (conv v) m) :
    DimWide (v.map fun p => (p.1, p.2.val)) d := by
  refine ⟨?_, ?_, fun m => ?_⟩
  · simpa [KSorted, conv, List.map_map, Function.comp_def] using hs
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hv q hq
  · rw [hd m, ← wideVal_eq]
    rfl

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
    KSorted (conv v) ∧ (∀ p ∈ v, p.1.val < measureLimit ∧ p.2.val ≠ 0) ∧ ∀ m, d m = valOf (conv v) m := by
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

/-- The measure of a dimension of the heap and the exponent of it are what `Program.dim` says: the
dimension of a measure of a planned program. -/
theorem dimension_of_measure_checked {ctx : eval.context.Ctx} {c : Ctx}
    (hrep : ProgramRep ctx.program c.prog) (hP : c.prog.Representable) (space : Meas.DimRoom c.prog.measures.length) (m : Usize) :
    ∃ r, DimCall c.prog (fun inst state => eval.context.Ctx.dimension_of_measure inst ctx m state) r ∧
      DimWide (r.val.map fun p => (p.1, p.2.val)) (c.prog.dim m.val) ∧
      r.val.length ≤ c.prog.measures.length := by
  obtain ⟨o,checked,ho⟩ := Meas.dim_checked hrep space hP m
  cases o with
  | none => exact absurd (hP.2.2 m.val) ho
  | some v =>
    obtain ⟨r,loopRun,hr⟩ := s1_spec_exists (dim_of_measure_loop_spec v
      (alloc.vec.Vec.new (Usize × I128)) 0#usize (by simp) (by simp [alloc.vec.Vec.new]))
    have wide : DimWide (r.val.map fun p => (p.1, p.2.val)) (c.prog.dim m.val) := by
      rw [hr]
      obtain ⟨hsh, hlt, hvd⟩ := ho
      refine ⟨?_, ?_, fun m' => ?_⟩
      · simpa [List.map_map, Function.comp_def] using hsh
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact hlt q hq
      · rw [hvd m']
        simp [List.find?_map, Function.comp_def, Option.map_map]
    have width : r.val.length ≤ c.prog.measures.length := by
      obtain ⟨sorted,terms,val⟩ := conv_of_dimWide wide
      apply dim_length sorted
      intro p hp
      have nz : c.prog.dim m.val p.1.val ≠ 0 := by
        rw [val p.1.val,valOf_of_mem sorted (mem_conv hp)]
        exact (terms p hp).2
      exact (List.getElem?_eq_some_iff.mp
        (Primary.support_dimFuel c.prog c.prog.measures.length m.val p.1.val
          (Finsupp.mem_support_iff.mpr nz))).1
    have length : v.len.val ≤ c.prog.measures.length := by
      have eq := congrArg List.length hr
      simp only [List.length_map] at eq
      rw [alloc.vec.Vec.len_val]
      change v.val.length ≤ c.prog.measures.length
      rw [← eq]
      exact width
    refine ⟨r,(DimCall.measure m _ checked).pair (DimCall.wide v.len (.widen length))
      (DimCall.pure r) ?_ ?_ ?_,wide,width⟩
    · intro M inst state mid final call fresh
      simp [eval.context.Ctx.dimension_of_measure,call,fresh,loopRun,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    · intro M inst state reason mid call
      simp [eval.context.Ctx.dimension_of_measure,call,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    · intro M inst state mid reason final call denied
      simp [eval.context.Ctx.dimension_of_measure,call,denied,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

/-- The loop of `factors_dimension`. -/
theorem factors_loop_spec {ctx : eval.context.Ctx} {c : Ctx} (hrep : ProgramRep ctx.program c.prog)
    (hP : c.prog.Representable) (space : Meas.DimRoom c.prog.measures.length) (hM : ∀ i, c.prog.MeasureOk i) (fs : Slice (Usize × I64))
    (fl : List (Key × Nat × Nat × Int))
    (hfl : List.Forall₂ (fun (p : Usize × I64) (f : Key × Nat × Nat × Int) =>
      NatRep p.1 f.2.1 ∧ IntRep p.2 f.2.2.2) fs.val fl)
    (w : alloc.vec.Vec (Usize × I128)) (j : Usize) (hj : j.val ≤ fs.val.length)
    (hws : KSorted (conv w.val)) (hwv : ∀ p ∈ w.val, p.1.val < measureLimit ∧ p.2.val ≠ 0)
    (hwb : ∀ p ∈ w.val, p.2.val.natAbs ≤ j.val * (2 ^ 31 * 1024))
    (hwd : ∀ m, valOf (conv w.val) m = c.prog.factorsDim (fl.take j.val) m) :
    ∃ r, DimCall c.prog (fun inst state => eval.context.Ctx.try_factors_dimension_loop
      inst ctx.program ctx.annotations ctx.tables ctx.request fs state w j) r ∧
      KSorted (conv r.val) ∧ (∀ p ∈ r.val, p.1.val < measureLimit ∧ p.2.val ≠ 0) ∧
        ∀ m, valOf (conv r.val) m = c.prog.factorsDim fl m := by
  have hfll := hfl.length_eq
  have hmax := space.1
  have hl := Slice.len_val fs
  by_cases hlt : j < Slice.len fs
  · have hjl : j.val < fs.val.length := by scalar_tac
    obtain ⟨⟨x1, x2⟩, hx⟩ : ∃ x, fs.val[j.val]? = some x := ⟨_, List.getElem?_eq_getElem hjl⟩
    obtain ⟨f, hf, hfx⟩ : ∃ f, fl[j.val]? = some f ∧ NatRep x1 f.2.1 ∧ IntRep x2 f.2.2.2 := by
      have hjf : j.val < fl.length := by omega
      obtain ⟨f, hf⟩ : ∃ f, fl[j.val]? = some f := ⟨_, List.getElem?_eq_getElem hjf⟩
      exact ⟨f, hf, forall₂_getElem?' hfl hx hf⟩
    have ix : Slice.index_usize fs j = ok (x1, x2) := by simp [Slice.index_usize, hx]
    obtain ⟨d,derive,hdw,hdlen⟩ := dimension_of_measure_checked hrep hP space x1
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
    have hk31 : x2.val.natAbs ≤ 2 ^ 31 := by
      have h1 := hfx.2.2
      simp only [Exponent, exponentLimit] at h1
      omega
    have hjn : j.val < 2 ^ 64 := by
      have h1 := fs.property
      have h2 : Usize.max < 2 ^ 64 := by
        rcases System.Platform.numBits_eq with h | h <;>
          simp [Usize.max, Usize.numBits, UScalarTy.numBits, h]
      omega
    have hwlen : w.val.length ≤ c.prog.measures.length := by
      apply dim_length hws
      intro p hp
      apply factor_prefix_support (fl.take j.val)
      rw [← hwd p.1.val, valOf_of_mem hws (mem_conv hp)]
      exact (hwv p hp).2
    have hmerge := dimension_plus_multiple_spec
      (alloc.vec.Vec.deref w) (alloc.vec.Vec.deref d) x2 (j.val * (2 ^ 31 * 1024)) 1024
      (by simpa [Lemma.Proofs.deref_val] using hwb) (by simpa [Lemma.Proofs.deref_val] using hdb)
      (by
        have : x2.val.natAbs * 1024 ≤ 2 ^ 31 * 1024 := Nat.mul_le_mul_right _ hk31
        have : j.val * (2 ^ 31 * 1024) ≤ 2 ^ 64 * (2 ^ 31 * 1024) :=
          Nat.mul_le_mul_right _ (by omega)
        omega)
      (by simp only [Lemma.Proofs.deref_val]; omega)
    obtain ⟨sum1,merge,hsum1,stored⟩ := s1_spec_exists hmerge
    obtain ⟨count,added,total⟩ := spec_imp_exists (Usize.add_spec (x := w.len) (y := d.len)
      (by rw [alloc.vec.Vec.len_val,alloc.vec.Vec.len_val]; exact Nat.le_of_lt (show w.val.length + d.val.length < Usize.max by omega)))
    simp only [alloc.vec.Vec.len_val] at total
    have storage : DimensionWrite c.prog.measures.length count.val 32 := by
      rw [total]
      exact .merge hwlen hdlen
    obtain ⟨i4,inc,hi4⟩ := spec_imp_exists (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
    have hi4v : i4.val = j.val + 1 := by simpa using hi4
    simp only [Lemma.Proofs.deref_val] at hsum1
    have hwn : ∀ p ∈ conv w.val, p.2 ≠ 0 := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := exists_of_mem_conv hq
      exact (hwv p hp).2
    have hsn := mergeD_nozero x2.val (conv w.val) (conv d.val) hwn
    have next : KSorted (conv sum1.val) ∧
        (∀ p ∈ sum1.val, p.1.val < measureLimit ∧ p.2.val ≠ 0) ∧
        (∀ p ∈ sum1.val, p.2.val.natAbs ≤ i4.val * (2 ^ 31 * 1024)) ∧
        ∀ m, valOf (conv sum1.val) m = c.prog.factorsDim (fl.take i4.val) m := by
      refine ⟨?_, ?_, ?_, ?_⟩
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
        have := mergeD_bound x2.val (j.val * (2 ^ 31 * 1024)) 1024 (conv w.val) (conv d.val)
          (fun q hq' => by
            obtain ⟨r, hr, rfl⟩ := exists_of_mem_conv hq'
            exact hwb r hr)
          (fun q hq' => by
            obtain ⟨r, hr, rfl⟩ := exists_of_mem_conv hq'
            exact hdb r hr) _ hq
        simp only at this
        rw [hi4v]
        have h3 : x2.val.natAbs * 1024 ≤ 2 ^ 31 * 1024 := Nat.mul_le_mul_right _ hk31
        calc p.2.val.natAbs ≤ j.val * (2 ^ 31 * 1024) + x2.val.natAbs * 1024 := this
          _ ≤ (j.val + 1) * (2 ^ 31 * 1024) := by nlinarith
      · intro m
        rw [hsum1, mergeD_val _ _ _ hws hds, hwd m, hi4v,
          factorsDim_take_succ c.prog fl j.val hf, ← hdd m, hkx, hmx]
        simp
    obtain ⟨r,tail,post⟩ := factors_loop_spec hrep hP space hM fs fl hfl sum1 i4
      (by omega) next.1 next.2.1 next.2.2.1 next.2.2.2
    refine ⟨r,derive.pair (DimCall.wide count storage) tail ?_ ?_ ?_,post⟩
    · intro M inst state mid final call fresh
      unfold eval.context.Ctx.try_factors_dimension_loop
      rw [loop.eq_def]
      simp [eval.context.Ctx.try_factors_dimension_loop.body,hlt,ix,call,fresh,merge,inc,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,added]
    · intro M inst state reason mid call
      unfold eval.context.Ctx.try_factors_dimension_loop
      rw [loop.eq_def]
      simp [eval.context.Ctx.try_factors_dimension_loop.body,hlt,ix,call,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    · intro M inst state mid reason final call denied
      unfold eval.context.Ctx.try_factors_dimension_loop
      rw [loop.eq_def]
      simp [eval.context.Ctx.try_factors_dimension_loop.body,hlt,ix,call,denied,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,added]
  · have hjv : j.val = fs.val.length := by scalar_tac
    rw [hjv] at hwd
    refine ⟨w,DimCall.constant w ?_,hws,hwv,fun m => ?_⟩
    · intro M inst state
      unfold eval.context.Ctx.try_factors_dimension_loop
      rw [loop.eq_def]
      simp only [eval.context.Ctx.try_factors_dimension_loop.body,hlt,↓reduceIte,bind_ok]
    · rw [hwd m,hfll,List.take_length]
termination_by fs.val.length - j.val
decreasing_by omega

theorem factors_dimension_checked {ctx : eval.context.Ctx} {c : Ctx}
    (hrep : ProgramRep ctx.program c.prog) (hP : c.prog.Representable) (space : Meas.DimRoom c.prog.measures.length)
    (hM : ∀ i, c.prog.MeasureOk i) (fs : Slice (Usize × I64)) (fl : List (Key × Nat × Nat × Int))
    (hfl : List.Forall₂ (fun (p : Usize × I64) (f : Key × Nat × Nat × Int) =>
      NatRep p.1 f.2.1 ∧ IntRep p.2 f.2.2.2) fs.val fl) :
    ∃ r, DimCall c.prog (fun inst state =>
      eval.context.Ctx.try_factors_dimension inst ctx fs state) r ∧
      DimWide (r.val.map fun p => (p.1, p.2.val)) (c.prog.factorsDim fl) ∧
      r.val.length ≤ c.prog.measures.length := by
  obtain ⟨r,check,h1,h2,h3⟩ := factors_loop_spec hrep hP space hM fs fl hfl (alloc.vec.Vec.new (Usize × I128)) 0#usize
    (by simp) (by simp [conv, alloc.vec.Vec.new, KSorted]) (by simp [alloc.vec.Vec.new])
    (by simp [alloc.vec.Vec.new]) (by
      intro m
      simp [alloc.vec.Vec.new, valOf_nil, Program.factorsDim, conv])
  refine ⟨r,check,dimWide_of_conv h1 h2 (fun m => (h3 m).symm),?_⟩
  apply dim_length h1
  intro p hp
  apply factor_prefix_support fl
  rw [← h3 p.1.val,valOf_of_mem h1 (mem_conv hp)]
  exact (h2 p hp).2

theorem factors_dimension_spec {ctx : eval.context.Ctx} {c : Ctx}
    (hrep : ProgramRep ctx.program c.prog) (hP : c.prog.Representable) (space : Meas.DimRoom c.prog.measures.length)
    (hM : ∀ i, c.prog.MeasureOk i) (fs : Slice (Usize × I64)) (fl : List (Key × Nat × Nat × Int))
    (hfl : List.Forall₂ (fun (p : Usize × I64) (f : Key × Nat × Nat × Int) =>
      NatRep p.1 f.2.1 ∧ IntRep p.2 f.2.2.2) fs.val fl) :
    eval.context.Ctx.factors_dimension ctx fs ⦃ r =>
      DimWide (r.val.map fun p => (p.1, p.2.val)) (c.prog.factorsDim fl) ⦄ := by
  obtain ⟨r,check,wide,length⟩ := factors_dimension_checked hrep hP space hM fs fl hfl
  simpa only [eval.context.Ctx.factors_dimension,check.direct,bind_ok,uncurry,spec_ok] using wide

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
    eval.context.narrow_dimension s (alloc.vec.Vec.new _) ⦃ r => DimListRep r.val d ∧ r.val.length = s.val.length ⦄ := by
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
  refine ⟨?_,by simpa only [List.length_map] using congrArg List.length hr⟩
  apply dimListRep_of_wide
  rw [hr]
  exact hw

theorem factors_dimension_narrow_checked {ctx : eval.context.Ctx} {c : Ctx}
    (hrep : ProgramRep ctx.program c.prog) (hP : c.prog.Representable) (space : Meas.DimRoom c.prog.measures.length)
    (hM : ∀ i, c.prog.MeasureOk i) (fs : Slice (Usize × I64)) (fl : List (Key × Nat × Nat × Int))
    (hfl : List.Forall₂ (fun (p : Usize × I64) (f : Key × Nat × Nat × Int) =>
      NatRep p.1 f.2.1 ∧ IntRep p.2 f.2.2.2) fs.val fl)
    (fit : (c.prog.factorsDim fl).Fits64) :
    ∃ r, DimCall c.prog (fun inst state =>
      eval.context.Ctx.try_factors_dimension_narrow inst ctx fs state) r ∧
      DimListRep r.val (c.prog.factorsDim fl) ∧ r.val.length ≤ c.prog.measures.length := by
  obtain ⟨v,check,wide,len⟩ := factors_dimension_checked hrep hP space hM fs fl hfl
  obtain ⟨r,narrow,post,rlen⟩ := s1_spec_exists (narrow_dimension_spec (alloc.vec.Vec.deref v) _
    (by simpa [Lemma.Proofs.deref_val] using wide) fit)
  have length : v.len.val ≤ c.prog.measures.length := by rw [alloc.vec.Vec.len_val]; exact len
  refine ⟨r,check.pair (DimCall.coefficients v.len (fun _ => .narrow length)) (DimCall.pure r) ?_ ?_ ?_,post,by rw [rlen,deref_val]; exact len⟩
  · intro M inst state mid final call fresh
    simp [eval.context.Ctx.try_factors_dimension_narrow,call,fresh,narrow,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]
  · intro M inst state reason mid call
    simp [eval.context.Ctx.try_factors_dimension_narrow,call,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]
  · intro M inst state mid reason final call denied
    simp [eval.context.Ctx.try_factors_dimension_narrow,call,denied,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

theorem envParts {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (h : StepEnvCore ctx heap c memo es) :
    ProgramRep ctx.program c.prog ∧ c.prog.Representable ∧
      Meas.DimRoom c.prog.measures.length ∧ ∀ i, c.prog.MeasureOk i := by
  have plan := h.2.2.2.2.1.planned
  exact ⟨h.1.1, h.2.2.1.1, .of_room h.2.2.1.1.2.1.2.1 h.2.2.1.2.2.2.1, plan.htyped.2.1⟩

end Lemma.Link.F1

namespace Lemma.Link

open Lemma.Ir Lemma.Link.F1

theorem Helper.dimOfMeasure_proof : Helper.dimOfMeasure := by
  intro ctx heap c memo es m h
  obtain ⟨hrep,hP,space,hM⟩ := envParts h
  obtain ⟨v,checked,wide,length⟩ := dimension_of_measure_checked hrep hP space m
  exact ⟨v,checked.direct,wide⟩

theorem Helper.factorsDim_proof : Helper.factorsDim := by
  intro ctx heap c memo es fs fl h hfl
  obtain ⟨hrep, hP, space, hM⟩ := envParts h
  exact s1_spec_exists (factors_dimension_spec hrep hP space hM fs fl hfl)

theorem Helper.factorsDimNarrow_proof : Helper.factorsDimNarrow := by
  intro ctx heap c memo es fs fl h hfl hfit
  obtain ⟨hrep, hP, space, hM⟩ := envParts h
  obtain ⟨r,checked,post,_⟩ := factors_dimension_narrow_checked hrep hP space hM fs fl hfl hfit
  exact ⟨r,by simp only [eval.context.Ctx.factors_dimension_narrow,checked.direct,uncurry,bind_ok],post⟩

end Lemma.Link
