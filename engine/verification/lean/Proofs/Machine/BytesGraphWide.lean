module
public import Proofs.Plan.MeasuresDimDecide
public import Proofs.Machine.BytesDigits

/-! Storage of the sparse dimensions computed for a unit. The fuel loop
keeps the previous generation alive while it builds the next one.
The merge may discard a zero sum after computing both temporaries. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Link Lemma.Link.Meas

namespace Lemma.Machine

abbrev Sparse := alloc.vec.Vec (Usize × plan.measures.Wide)
abbrev Generation := alloc.vec.Vec Sparse

theorem nameRoom {n width} (le : n ≤ nameLimit) (small : width ≤ 40) : GraphRoom n width :=
  graphRoomOf (le.trans (by decide)) small

def MagnitudeRoom (m : math.naturals.Natural) : Prop :=
  m.limbs.val.length ≤ wideLimbs ∧ GraphRoom m.limbs.val.length 4

theorem magnitudeRoom {m : math.naturals.Natural} (wf : Natural.Wf m)
    (bound : Small (Natural.value m)) : MagnitudeRoom m :=
  have le := wide_len_le wf bound
  ⟨le,graphRoomOf (le.trans (wideLimbs_bounds.2.1.trans (by decide))) (by decide)⟩

theorem wideRoom {w : plan.measures.Wide} {B : Nat} (wf : Natural.Wf w.magnitude)
    (le : (wint w).natAbs ≤ B) (small : Small B) : MagnitudeRoom w.magnitude := by
  apply magnitudeRoom wf
  rw [← wint_natAbs]
  exact small_le small le

def SparseRoom (n : Nat) (v : List (Usize × plan.measures.Wide)) : Prop :=
  v.length ≤ n ∧ GraphRoom v.length 40 ∧ ∀ p ∈ v, MagnitudeRoom p.2.magnitude

theorem sparseRoom {n B v} (limit : n ≤ nameLimit) (ok : WDimOk n B v) (small : Small B) :
    SparseRoom n v := by
  have le := Srt.length_le ok.1 (fun p hp => (ok.2 p hp).1)
  exact ⟨le,nameRoom (le.trans limit) (by decide),fun p hp =>
    wideRoom (ok.2 p hp).2.1 (ok.2 p hp).2.2.2 small⟩

/-- Machine exponents in both the target and the measure factors.
The two pushes precede normalization, even for zero. -/
def WideInput (x : I64) (w : plan.measures.Wide) : Prop :=
  plan.measures.wide_of x = ok w ∧ ∃ n lo hi first raw,
    math.rationals.magnitude x = ok n ∧ math.naturals.from_u64 n = ok w.magnitude ∧
    math.vectors.pushed (alloc.vec.Vec.new _) lo = ok first ∧ first.val.length = 1 ∧
    LimbBytes.Space first ∧ math.vectors.pushed first hi = ok raw ∧ raw.val.length = 2 ∧
    LimbBytes.NormalSpace raw w.magnitude

theorem wideInput (x : I64) : ∃ w, WideInput x w := by
  obtain ⟨w,call,-⟩ := spec_imp_exists (wide_of_spec x)
  refine ⟨w,call,?_⟩
  unfold plan.measures.wide_of at call
  obtain ⟨n,mag,h⟩ := (HeapSpec.bind_eq_ok _ _ _).mp call
  obtain ⟨a,fromN,eq⟩ := (HeapSpec.bind_eq_ok _ _ _).mp h
  rw [Result.ok.injEq] at eq
  subst w
  obtain ⟨first,raw,⟨⟨lo,push⟩,l1,room⟩,⟨⟨hi,push2⟩,l2,-⟩,normal⟩ := GlobalBytes.twoWordPush fromN
  exact ⟨n,lo,hi,first,raw,mag,fromN,push,l1,room,push2,l2,
    LimbBytes.normalSpace (l2.le.trans (by decide)) normal⟩

theorem wideProduct {a b r : plan.measures.Wide}
    (la : MagnitudeRoom a.magnitude) (lb : MagnitudeRoom b.magnitude)
    (call : plan.measures.wide_mul a b = ok r) :
    LimbBytes.ProductSpace a.magnitude b.magnitude r.magnitude := by
  have limit := wideLimbs_bounds.2.2
  have cap := wideLimbs_bounds.2.1
  have count := Nat.add_le_add la.1 lb.1
  unfold plan.measures.wide_mul at call
  obtain ⟨m,mul,tail⟩ := (HeapSpec.bind_eq_ok _ _ _).mp call
  have space := LimbBytes.productSpace (count.trans ((Nat.add_le_add cap cap).trans (by decide))) (by omega) mul
  split_ifs at tail
  · obtain ⟨z,-,eq⟩ := (HeapSpec.bind_eq_ok _ _ _).mp tail
    rw [Result.ok.injEq] at eq
    subst r
    exact space
  rw [Result.ok.injEq] at tail
  subst r
  exact space

theorem wideSum {a b r : plan.measures.Wide}
    (la : MagnitudeRoom a.magnitude) (lb : MagnitudeRoom b.magnitude)
    (call : plan.measures.wide_add a b = ok r) :
    LimbBytes.SumSpace a.negative b.negative a.magnitude b.magnitude r.magnitude := by
  have limit := wideLimbs_bounds.2.2
  have cap := wideLimbs_bounds.2.1
  have ma := la.1
  have mb := lb.1
  have hi : 2^34 + 1 ≤ graphLimit := by decide
  unfold plan.measures.wide_add at call
  unfold LimbBytes.SumSpace
  split_ifs at call ⊢
  · obtain ⟨m,sum,eq⟩ := (HeapSpec.bind_eq_ok _ _ _).mp call
    rw [Result.ok.injEq] at eq
    subst r
    exact (LimbBytes.addSpace (by omega) (by omega) (by omega) (by omega) sum)
  obtain ⟨o,cmp,branch⟩ := (HeapSpec.bind_eq_ok _ _ _).mp call
  cases o with
  | Less =>
    obtain ⟨m,sub,eq⟩ := (HeapSpec.bind_eq_ok _ _ _).mp branch
    rw [Result.ok.injEq] at eq
    subst r
    exact .inr (.inl ⟨cmp,LimbBytes.subSpace (by omega) sub⟩)
  | Greater =>
    obtain ⟨m,sub,eq⟩ := (HeapSpec.bind_eq_ok _ _ _).mp branch
    rw [Result.ok.injEq] at eq
    subst r
    exact .inl ⟨cmp,LimbBytes.subSpace (by omega) sub⟩
  | Equal =>
    obtain ⟨m,cz,eq⟩ := (HeapSpec.bind_eq_ok _ _ _).mp branch
    rw [Result.ok.injEq] at eq
    subst r
    exact .inr (.inr ⟨cmp,cz,LimbBytes.zeroSpace cz⟩)

/-- At each merge position the partial sum is zero or an entry of d.
Retain the product and sum even when cancellation skips the push. -/
def MergeWork (n Bd Be K : Nat) (d e : Slice (Usize × plan.measures.Wide))
    (k : plan.measures.Wide) (r : Sparse) : Prop :=
  plan.measures.wide_dim_axpy d k e = ok r ∧ SparseRoom n d.val ∧ SparseRoom n e.val ∧
  MagnitudeRoom k.magnitude ∧ SparseRoom n r.val ∧
  (∀ out i j, AxInv n (Bd + K * Be) d.val e.val k out i j → SparseRoom n out) ∧
  (∃ z, math.naturals.zero = ok z ∧ MagnitudeRoom z ∧
    ∀ i : Usize, ∀ fromD : Bool, (fromD = true → i.val < d.val.length) →
      ∃ a, axpy_stage1 d i fromD z = ok a ∧ Natural.Wf a.2.magnitude ∧
        (wint a.2).natAbs ≤ Bd ∧ MagnitudeRoom a.2.magnitude ∧
        (fromD = true → ∃ p, d.val[i.val]? = some p ∧
          plan.measures.wide_add {negative := false, magnitude := z} p.2 = ok a.2 ∧
          LimbBytes.SumSpace false p.2.negative z p.2.magnitude a.2.magnitude)) ∧
  ∀ p ∈ e.val, ∃ prod, plan.measures.wide_mul k p.2 = ok prod ∧ MagnitudeRoom prod.magnitude ∧
    LimbBytes.ProductSpace k.magnitude p.2.magnitude prod.magnitude ∧
    ∀ a : plan.measures.Wide, Natural.Wf a.magnitude → (wint a).natAbs ≤ Bd →
      ∃ sum, plan.measures.wide_add a prod = ok sum ∧ MagnitudeRoom sum.magnitude ∧
        LimbBytes.SumSpace a.negative prod.negative a.magnitude prod.magnitude sum.magnitude

theorem mergeWork {n Bd Be K : Nat} {d e : Slice (Usize × plan.measures.Wide)}
    {k : plan.measures.Wide} (space : DimRoom n) (limit : n ≤ nameLimit)
    (hd : WDimOk n Bd d.val) (he : WDimOk n Be e.val)
    (hk : Natural.Wf k.magnitude) (le : (wint k).natAbs ≤ K)
    (sk : Small K) (se : Small Be) (s : Small (Bd + K * Be)) :
    ∃ r, MergeWork n Bd Be K d e k r := by
  have sd := small_le s (Nat.le_add_right ..)
  obtain ⟨r,call,ok,-⟩ := spec_imp_exists
    (wide_dim_axpy_spec d e k n Bd Be K
      space.1 hd he hk le sd sk se s)
  refine ⟨r,call,sparseRoom limit hd sd,sparseRoom limit he se,wideRoom hk le sk,
    sparseRoom limit ok s,fun _ _ _ inv => sparseRoom limit inv.2.2.2.1 s,?_,?_⟩
  · obtain ⟨z,zero,wz,eq⟩ := spec_imp_exists zero_spec
    refine ⟨z,zero,magnitudeRoom wz (by rw [eq]; exact small_le sd (Nat.zero_le _)),?_⟩
    intro i fromD valid
    obtain ⟨a,step,-,wa,-,la⟩ := spec_imp_exists (axpy_stage1_spec d i fromD z wz eq Bd sd
      valid (fun p h => ⟨(hd.2 p h).2.1,(hd.2 p h).2.2.2⟩))
    refine ⟨a,step,wa,la,wideRoom wa la sd,?_⟩
    intro active
    subst fromD
    have mem := List.getElem_mem (valid rfl)
    have get := List.getElem?_eq_getElem (valid rfl)
    unfold axpy_stage1 at step
    simp only [↓reduceIte,HeapSpec.slice_index_ok get,bind_ok] at step
    obtain ⟨first,add,tail⟩ := (HeapSpec.bind_eq_ok _ _ _).mp step
    obtain ⟨j,-,ea⟩ := (HeapSpec.bind_eq_ok _ _ _).mp tail
    rw [Result.ok.injEq] at ea
    subst a
    exact ⟨_,get,add,wideSum (magnitudeRoom wz (by rw [eq]; exact small_le sd (Nat.zero_le _)))
      (wideRoom (hd.2 _ mem).2.1 (hd.2 _ mem).2.2.2 sd) add⟩
  intro p mem
  obtain ⟨-,wf,-,bound⟩ := he.2 p mem
  obtain ⟨prod,mul,wp,-,eq⟩ := spec_imp_exists (wide_mul_spec k p.2 hk wf
    (by rw [← wint_natAbs]; exact small_le sk le)
    (by rw [← wint_natAbs]; exact small_le se bound))
  have lp := eq.le.trans (Nat.mul_le_mul le bound)
  have sp := small_le s (lp.trans (Nat.le_add_left ..))
  have sm := wideRoom wp le_rfl sp
  refine ⟨prod,mul,sm,wideProduct (wideRoom hk le sk) (wideRoom wf bound se) mul,?_⟩
  intro a wa la
  obtain ⟨sum,add,ws,-,ls⟩ := spec_imp_exists (wide_add_spec a prod wa wp
    (by rw [← wint_natAbs]; exact small_le sd la) (by rw [← wint_natAbs]; exact sp))
  exact ⟨sum,add,wideRoom ws (ls.trans (Nat.add_le_add la lp)) s,
    wideSum (wideRoom wa la sd) sm add⟩

def GenerationRoom (n : Nat) (ids : alloc.vec.Vec Usize) (cur : Generation) : Prop :=
  cur.val.length = ids.val.length ∧ GraphRoom cur.val.length 24 ∧
    ∀ v ∈ cur.val, SparseRoom n v.val

variable {P : Program} {rp : ir.program.Program} {ids : alloc.vec.Vec Usize}
  {cur : Generation} {fuel : Nat}

theorem fuelSmall {n k : Nat} (space : DimRoom n) (bound : k ≤ n) :
    Small (2 ^ (63 * k)) :=
  small_of_le (e := 63 * k) le_rfl (by have := space.2; omega)

theorem generationRoom (space : DimRoom P.measures.length) (limit : P.measures.length < nameLimit) (bound : fuel ≤ P.measures.length)
    (count : ids.val.length ≤ P.measures.length)
    (inv : CurOk P P.measures.length fuel ids.val cur.val) :
    GenerationRoom P.measures.length ids cur := by
  refine ⟨inv.1,nameRoom (inv.1.le.trans (count.trans limit.le)) (by decide),?_⟩
  intro v hv
  obtain ⟨i,eq⟩ := List.getElem?_of_mem hv
  have lt : i < ids.val.length := by rw [← inv.1]; exact (List.getElem?_eq_some_iff.mp eq).1
  exact sparseRoom limit.le (inv.2 i _ v (List.getElem?_eq_getElem lt) eq).1
    (fuelSmall space bound)

/-- All prefixes of the factor loop, with precisely the accumulator bound
from Meas.step_inner. The coefficient is a represented factor exponent. -/
def FactorMerges (n fuel : Nat) (cur : Generation) : Prop :=
  ∀ v ∈ cur.val, ∀ (d : Sparse) (j : Nat), j < nameLimit →
    WDimOk n (j * (2 ^ 31 * 2 ^ (63 * fuel))) d.val →
    ∀ z : I64, z.val.natAbs ≤ 2 ^ 31 →
      ∃ k r, plan.measures.wide_of z = ok k ∧ MergeWork n (j * (2 ^ 31 * 2 ^ (63 * fuel))) (2 ^ (63 * fuel)) (2 ^ 31)
        d.deref v.deref k r

theorem factorMerges (space : DimRoom P.measures.length) (limit : P.measures.length < nameLimit)
    (bound : fuel < P.measures.length) (inv : CurOk P P.measures.length fuel ids.val cur.val) :
    FactorMerges P.measures.length fuel cur := by
  intro v hv d j hj hd z hz
  obtain ⟨k,call,wk,val⟩ := spec_imp_exists (wide_of_spec z)
  have lk : (wint k).natAbs ≤ 2 ^ 31 := by rw [val]; exact hz
  obtain ⟨i,eq⟩ := List.getElem?_of_mem hv
  have lt : i < ids.val.length := by rw [← inv.1]; exact (List.getElem?_eq_some_iff.mp eq).1
  have he := (inv.2 i _ v (List.getElem?_eq_getElem lt) eq).1
  suffices run : ∃ r, MergeWork P.measures.length (j * (2 ^ 31 * 2 ^ (63 * fuel)))
      (2 ^ (63 * fuel)) (2 ^ 31) d.deref v.deref k r by
    obtain ⟨r,work⟩ := run
    exact ⟨k,r,call,work⟩
  refine mergeWork space limit.le (by simpa using hd) (by simpa using he) wk lk
    (small_of_le (e := 31) le_rfl (by have := wideLimbs_bounds.1; omega)) (fuelSmall space bound.le) ?_
  rw [← Nat.succ_mul]
  apply small_le (fuelSmall space (show fuel + 1 ≤ P.measures.length from bound))
  refine (Nat.mul_le_mul_right _ (show j + 1 ≤ 2 ^ 32 from hj)).trans ?_
  rw [← pow_add, ← pow_add, Nat.mul_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The generations on both sides of any iteration of the fuel loop.
Early stability just shortens the sequence of calls. -/
def FuelWork (rp : ir.program.Program) (P : Program) (ids : alloc.vec.Vec Usize) : Prop :=
  ∀ (k : Nat) (old : Generation), k < P.measures.length →
    CurOk P P.measures.length k ids.val old.val →
    GenerationRoom P.measures.length ids old ∧ FactorMerges P.measures.length k old ∧
    ∃ next, plan.measures.dim_step rp ids.deref old.deref = ok next ∧
      CurOk P P.measures.length (k + 1) ids.val next.val ∧
      GenerationRoom P.measures.length ids next

def WideWork (rp : ir.program.Program) (P : Program) (m : Usize) (r : Sparse) : Prop :=
  plan.measures.dim_wide rp m = ok r ∧ SparseRoom P.measures.length r.val ∧
  ((P.measures.length ≤ m.val ∧ r.val = []) ∨
    (∃ one, plan.measures.is_own rp m = ok true ∧
      WideInput 1#i64 one ∧
      (alloc.vec.Vec.new _).push (m,one) = ok r) ∨
    ∃ ids init last fuel p v one,
      plan.measures.reachable_measures rp m = ok ids ∧
      ids.val.length ≤ P.measures.length ∧ GraphRoom ids.val.length 8 ∧
      plan.measures.dim_wide_loop0 ids (alloc.vec.Vec.new _) 0#usize = ok init ∧
      CurOk P P.measures.length 0 ids.val init.val ∧ GenerationRoom P.measures.length ids init ∧
      FuelWork rp P ids ∧
      plan.measures.dim_wide_loop1 rp.exprs rp.definitions rp.measures rp.root
        ids init 0#usize false = ok last ∧
      fuel ≤ P.measures.length ∧ CurOk P P.measures.length fuel ids.val last.val ∧
      GenerationRoom P.measures.length ids last ∧
      plan.measures.position ids.deref m = ok (some p) ∧ last.val[p.val]? = some v ∧
      plan.measures.wide_of 1#i64 = ok one ∧
      MergeWork P.measures.length 0 (2 ^ (63 * fuel)) 1
        (Std.Array.empty (Usize × plan.measures.Wide)).to_slice v.deref one r)

theorem wideWork (rep : ProgramRep rp P) (counted : P.Encodable) (space : DimRoom P.measures.length)
    {m : Usize} {r : Sparse} (call : plan.measures.dim_wide rp m = ok r)
    (ok : WDimOk P.measures.length (2 ^ (63 * P.measures.length)) r.val) :
    WideWork rp P m r := by
  have limit := counted.2.1.2.1
  have hc := counted.2.1.2.2.1
  refine ⟨call,sparseRoom limit.le ok (fuelSmall space le_rfl),?_⟩
  unfold plan.measures.dim_wide at call
  dsimp only at call
  split at call
  · have := meas_len rep
    cases Result.ok_injective call
    exact .inl ⟨by scalar_tac,rfl⟩
  · have hm : m.val < P.measures.length := by have := meas_len rep; scalar_tac
    obtain ⟨own,check,-⟩ := spec_imp_exists (is_own_spec rep m)
    rw [check,bind_ok] at call
    refine .inr ?_
    by_cases direct : own = true
    · subst own
      obtain ⟨one,input⟩ := wideInput 1#i64
      have oneEq := input.1
      simp only [↓reduceIte,oneEq,bind_ok] at call
      exact .inl ⟨one,check,input,call⟩
    simp only [direct,Bool.false_eq_true,↓reduceIte] at call
    obtain ⟨ids,reach,head,nd,closed⟩ := spec_imp_exists (reachable_spec rep space limit m hm)
    have size := nd_len nd.1 nd.2
    obtain ⟨init,start,initial⟩ := spec_imp_exists (init_spec P ids)
    obtain ⟨last,loop,fuel,bound,final,-⟩ := spec_imp_exists
      (Meas.loop1_spec rep space hc ids closed nd.2 init 0#usize false initial
        (by simp) (by simp))
    obtain ⟨o,pos,found⟩ := spec_imp_exists (position_spec ids.deref m)
    rw [reach,bind_ok,start,bind_ok,loop,bind_ok,pos,bind_ok] at call
    cases o with
    | none =>
      have mem : m ∈ ids.val := by
        cases eq : ids.val <;> simp [eq] at head ⊢
        exact .inl head.symm
      exact (found m (by simpa using mem) rfl).elim
    | some p =>
      have hit : ids.val[p.val]? = some m := by simpa using found
      have lt : p.val < last.val.length := by rw [final.1]; exact (List.getElem?_eq_some_iff.mp hit).1
      let v := last.val[p.val]
      have hv : last.val[p.val]? = some v := List.getElem?_eq_getElem lt
      obtain ⟨one,oneEq,wf,val⟩ := spec_imp_exists (wide_of_spec 1#i64)
      have vi : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Sparse) last p =
          Result.ok v := HeapSpec.vec_index_ok hv
      simp only [lift,bind_ok,oneEq] at call
      rw [vi,bind_ok] at call
      have empty : WDimOk P.measures.length 0
          (Std.Array.empty (Usize × plan.measures.Wide)).to_slice.val := by
        simp [WDimOk,Array.to_slice,Std.Array.empty]
      have se := fuelSmall space bound
      obtain ⟨out,merge⟩ := mergeWork (e := v.deref) (K := 1) space limit.le empty
        (by rw [deref_val]; exact (final.2 _ _ _ hit hv).1) wf (by rw [val]; simp)
        (small_of_le (e := 0) (by simp) (by have := wideLimbs_bounds.1; omega)) se (by simpa using se)
      rw [merge.1,Result.ok.injEq] at call
      subst out
      refine .inr ⟨ids,init,last,fuel,p,v,one,reach,size,nameRoom (size.trans limit.le) (by decide),
        start,initial,generationRoom space limit (Nat.zero_le _) size initial,?_,loop,bound,final,
        generationRoom space limit bound size final,pos,hv,oneEq,merge⟩
      intro k old hk inv
      obtain ⟨next,step,after⟩ := spec_imp_exists (dim_step_spec rep space hc k hk.le
        ids.deref old.deref (by simpa using closed) (by simpa using nd.2) (by simpa using inv))
      rw [deref_val] at after
      exact ⟨generationRoom space limit hk.le size inv, factorMerges space limit hk inv,
        next,step,after,generationRoom space limit hk size after⟩

end Lemma.Machine
