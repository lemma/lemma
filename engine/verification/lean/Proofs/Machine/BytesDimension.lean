module
public import Proofs.Machine.BytesDimensionMerge

/-! The sum is replaced, not extended. Retain the old sum, a private
measure and a fresh merge for each position, including repeated measures. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Link.F1
open Lemma.Proofs Lemma.Ir

namespace Lemma.Machine.GlobalBytes

abbrev DimensionCursor := RawCursor (Usize × I128)
abbrev Factors := Slice (Usize × I64)

abbrev dimensionBody (ctx : eval.context.Ctx) (fs : Factors) (z : DimensionCursor) :=
  eval.context.Ctx.factors_dimension_loop.body ctx.program ctx.annotations ctx.tables ctx.request
    fs z.1 z.2

def DimensionEdge (ctx : eval.context.Ctx) (fs : Factors) (z : DimensionCursor)
    (step : ControlFlow DimensionCursor Expanded) : Prop :=
  GraphRoom z.1.val.length 32 ∧ match step with
  | .done v => v = z.1 ∧ z.2.val = fs.val.length
  | .cont t => ∃ m k d, fs.val[z.2.val]? = some (m,k) ∧ t.2.val = z.2.val+1 ∧
      ctx.dimension_of_measure m = ok d ∧ MeasurePath ctx m d ∧ CombinePath z.1 d k t.1

def DimensionPath (ctx : eval.context.Ctx) (fs : Factors) (v : Expanded) :=
  History (dimensionBody ctx fs) (DimensionEdge ctx fs) (alloc.vec.Vec.new _,0#usize) v ∧
  v.val.length ≤ nameLimit ∧ GraphRoom v.val.length 32

/-- Only the structural and magnitude parts of the semantic invariant
are needed here. In particular a rejected shape need not match its type. -/
def Accum (count : Nat) (v : Expanded) (i : Nat) :=
  KSorted (conv v.val) ∧ (∀ p ∈ v.val, p.1.val < count) ∧
    ∀ p ∈ v.val, p.2.val.natAbs ≤ i * (2^63 * 1024)

theorem accumNext {ctx : eval.context.Ctx} {c : Ctx} {m d a k v i}
    (rep : ProgramRep ctx.program c.prog) (good : c.prog.Encodable)
    (space : Meas.DimRoom c.prog.measures.length)
    (checks : ∀ j, c.prog.MeasureOk j) (before : Accum c.prog.measures.length a i) (lt : i < nameLimit)
    (dim : ctx.dimension_of_measure m = ok d)
    (sum : eval.context.dimension_plus_multiple a.deref d.deref k = ok v) :
    Accum c.prog.measures.length v (i+1) ∧ CombinePath a d k v := by
  have info := dimension_of_measure_spec rep good space m
  rw [dim,spec_ok] at info
  obtain ⟨ds,keys,values⟩ := conv_of_dimWide info
  have da := dim_length before.1 before.2.1
  have support : ∀ p ∈ d.val, p.1.val < c.prog.measures.length := by
    intro p hp
    have nonzero : c.prog.dim m.val p.1.val ≠ 0 := by
      rw [values, valOf_of_mem ds (mem_conv hp)]
      exact (keys p hp).2
    exact (List.getElem?_eq_some_iff.mp
      (Primary.support_dimFuel c.prog c.prog.measures.length m.val p.1.val
        (Finsupp.mem_support_iff.mpr nonzero))).1
  have dd := dim_length ds support
  have bound : ∀ p ∈ d.val, p.2.val.natAbs ≤ 1024 := by
    intro p hp
    have eq : valOf (conv d.val) p.1.val = p.2.val := valOf_of_mem ds (mem_conv hp)
    rw [← eq,← values]
    exact dim_bound checks _ _
  have factor : k.val.natAbs ≤ 2^63 := by
    have : -2^63 ≤ k.val := by scalar_tac
    have : k.val ≤ 2^63 := by scalar_tac
    omega
  have prod := Nat.mul_le_mul_right 1024 factor
  have room := space.1
  have names := good.2.1.2.1.le
  have sem := dimension_plus_multiple_spec a.deref d.deref k (i * (2^63 * 1024)) 1024
    (by simpa using before.2.2) (by simpa using bound)
    (by unfold nameLimit at lt; omega)
    (by simp only [deref_val]; omega)
  rw [sum,spec_ok,deref_val,deref_val] at sem
  have sorted : KSorted (conv v.val) := by rw [sem]; exact mergeD_sorted _ _ _ before.1 ds
  have limit : ∀ p ∈ v.val, p.1.val < c.prog.measures.length := by
    intro p hp
    have mem := mem_conv hp
    rw [sem] at mem
    rcases mergeD_keys _ _ _ _ mem with ⟨q,hq,e⟩ | ⟨q,hq,e⟩
    · obtain ⟨r,hr,rfl⟩ := exists_of_mem_conv hq
      exact (show r.1.val = p.1.val from e) ▸ before.2.1 r hr
    · obtain ⟨r,hr,rfl⟩ := exists_of_mem_conv hq
      exact (show r.1.val = p.1.val from e) ▸ support r hr
  refine ⟨⟨sorted,limit,?_⟩,combinePath (da.trans names) (dd.trans names) sum
    ((dim_length sorted limit).trans names)⟩
  intro p hp
  have mem := mem_conv hp
  rw [sem] at mem
  have le := mergeD_bound k.val (i * (2^63 * 1024)) 1024 (conv a.val) (conv d.val)
    (fun q h => by obtain ⟨r,hr,rfl⟩ := exists_of_mem_conv h; exact before.2.2 r hr)
    (fun q h => by obtain ⟨r,hr,rfl⟩ := exists_of_mem_conv h; exact bound r hr) _ mem
  rw [Nat.succ_mul]
  exact le.trans (Nat.add_le_add_left prod _)

theorem dimensionPath {ctx : eval.context.Ctx} {fs : Factors} {v}
    (env : DimensionEnv ctx) (size : fs.val.length ≤ 2^28)
    (call : ctx.factors_dimension fs = ok v) : DimensionPath ctx fs v := by
  obtain ⟨c,rep,good,space,checks⟩ := env
  refine historyOfCall (body := dimensionBody ctx fs) (s := (alloc.vec.Vec.new _,0#usize)) (t := v)
    (fun z => z.2.val ≤ fs.val.length ∧ Accum c.prog.measures.length z.1 z.2.val)
    (fun y => y.val.length ≤ nameLimit ∧ GraphRoom y.val.length 32) call
    (by simp [Accum,KSorted,conv]) ?_
  rintro ⟨a,i⟩ ⟨hi,inv⟩ r body
  dsimp only at hi inv
  have le := (dim_length inv.1 inv.2.1).trans good.2.1.2.1.le
  have room := nameRoom le (show 32 ≤ 40 by decide)
  dsimp only [dimensionBody,eval.context.Ctx.factors_dimension_loop.body] at body
  split at body
  · have lt : i.val < fs.val.length := by scalar_tac
    obtain ⟨⟨m,k⟩,get,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨d,dim,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨w,sum,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have step : j.val = i.val+1 := by simpa using (usize_add_eq_ok.mp inc).2
    obtain ⟨next,paid⟩ := accumNext (ctx := ctx) (c := c) (a := a) rep good space checks inv
      (by unfold nameLimit; omega) dim sum
    exact ⟨⟨room,m,k,d,QueryCanon.slice_index_eq_ok get,step,dim,
      measurePath (ctx := ctx) (c := c) rep good space dim,paid⟩,by dsimp only; omega,step.symm ▸ next⟩
  cases Result.ok_injective body
  exact ⟨⟨room,rfl,by dsimp only; scalar_tac⟩,le,room⟩

abbrev narrowBody (v : Expanded) (z : RawCursor (Usize × I64)) :=
  eval.context.narrow_dimension_loop.body v.deref z.1 z.2

def NarrowPath (ctx : eval.context.Ctx) (fs : Factors) (d : Narrow) :=
  ∃ v, ctx.factors_dimension fs = ok v ∧ DimensionPath ctx fs v ∧
    eval.context.narrow_dimension v.deref = ok d ∧
    CountedPushPath (narrowBody v) v.val.length 16 (alloc.vec.Vec.new _) d

theorem narrowPath {ctx : eval.context.Ctx} {fs : Factors} {d}
    (env : DimensionEnv ctx) (size : fs.val.length ≤ 2^28)
    (call : ctx.factors_dimension_narrow fs = ok d) : NarrowPath ctx fs d := by
  unfold eval.context.Ctx.factors_dimension_narrow at call
  obtain ⟨v,sum,run⟩ := (bind_eq_ok ..).mp call
  have path := dimensionPath env size sum
  refine ⟨v,sum,path,run,pushPathWide (body := narrowBody v)
    (by simpa [nameLimit] using path.2.1) (by decide) run ?_⟩
  intro u i r body
  dsimp only [narrowBody,eval.context.narrow_dimension_loop.body] at body
  split at body
  · have lt : i.val < v.val.length := by simpa using (show i.val < v.deref.val.length by scalar_tac)
    obtain ⟨⟨m,x⟩,-,body⟩ := (bind_eq_ok ..).mp body
    simp only [Std.uncurry_apply_pair,lift,bind_ok] at body
    obtain ⟨-,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨-,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨y,push,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    exact ⟨lt,by simpa using (usize_add_eq_ok.mp inc).2,_,push⟩
  cases Result.ok_injective body
  exact ⟨by simpa using (show v.deref.val.length ≤ i.val by scalar_tac),rfl⟩

end Lemma.Machine.GlobalBytes
