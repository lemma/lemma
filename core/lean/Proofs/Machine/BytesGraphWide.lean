module
public import Proofs.Machine.BytesGraphSites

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
  m.limbs.val.length ≤ 2 ^ 34 ∧ GraphRoom m.limbs.val.length 4

theorem magnitudeRoom {m : math.naturals.Natural} (wf : Natural.Wf m)
    (bound : Small (Natural.value m)) : MagnitudeRoom m :=
  have le := wide_len_le wf bound
  ⟨le,graphRoomOf (le.trans (by decide)) (by decide)⟩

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
        (wint a.2).natAbs ≤ Bd ∧ MagnitudeRoom a.2.magnitude) ∧
  ∀ p ∈ e.val, ∃ prod, plan.measures.wide_mul k p.2 = ok prod ∧ MagnitudeRoom prod.magnitude ∧
    ∀ a : plan.measures.Wide, Natural.Wf a.magnitude → (wint a).natAbs ≤ Bd →
      ∃ sum, plan.measures.wide_add a prod = ok sum ∧ MagnitudeRoom sum.magnitude

theorem mergeWork {n Bd Be K : Nat} {d e : Slice (Usize × plan.measures.Wide)}
    {k : plan.measures.Wide} (hp : Platform64) (limit : n ≤ nameLimit)
    (hd : WDimOk n Bd d.val) (he : WDimOk n Be e.val)
    (hk : Natural.Wf k.magnitude) (le : (wint k).natAbs ≤ K)
    (sk : Small K) (se : Small Be) (s : Small (Bd + K * Be)) :
    ∃ r, MergeWork n Bd Be K d e k r := by
  have sd := small_le s (Nat.le_add_right ..)
  obtain ⟨r,call,ok,-⟩ := spec_imp_exists
    (wide_dim_axpy_spec d e k hp n Bd Be K limit hd he hk le sd sk se s)
  refine ⟨r,call,sparseRoom limit hd sd,sparseRoom limit he se,wideRoom hk le sk,
    sparseRoom limit ok s,fun _ _ _ inv => sparseRoom limit inv.2.2.2.1 s,?_,?_⟩
  · obtain ⟨z,zero,wz,eq⟩ := spec_imp_exists zero_spec
    refine ⟨z,zero,magnitudeRoom wz (by rw [eq]; exact small_le sd (Nat.zero_le _)),?_⟩
    intro i fromD valid
    obtain ⟨a,step,-,wa,-,la⟩ := spec_imp_exists (axpy_stage1_spec hp d i fromD z wz eq Bd sd
      valid (fun p h => ⟨(hd.2 p h).2.1,(hd.2 p h).2.2.2⟩))
    exact ⟨a,step,wa,la,wideRoom wa la sd⟩
  intro p mem
  obtain ⟨-,wf,-,bound⟩ := he.2 p mem
  obtain ⟨prod,mul,wp,-,eq⟩ := spec_imp_exists (wide_mul_spec hp k p.2 hk wf
    (by rw [← wint_natAbs]; exact small_le sk le)
    (by rw [← wint_natAbs]; exact small_le se bound))
  have lp := eq.le.trans (Nat.mul_le_mul le bound)
  have sp := small_le s (lp.trans (Nat.le_add_left ..))
  refine ⟨prod,mul,wideRoom wp le_rfl sp,?_⟩
  intro a wa la
  obtain ⟨sum,add,ws,-,ls⟩ := spec_imp_exists (wide_add_spec hp a prod wa wp
    (by rw [← wint_natAbs]; exact small_le sd la) (by rw [← wint_natAbs]; exact sp))
  exact ⟨sum,add,wideRoom ws (ls.trans (Nat.add_le_add la lp)) s⟩

def GenerationRoom (n : Nat) (ids : alloc.vec.Vec Usize) (cur : Generation) : Prop :=
  cur.val.length = ids.val.length ∧ GraphRoom cur.val.length 24 ∧
    ∀ v ∈ cur.val, SparseRoom n v.val

variable {P : Program} {rp : ir.program.Program} {ids : alloc.vec.Vec Usize}
  {cur : Generation} {fuel : Nat}

theorem fuelSmall {n k : Nat} (limit : n < nameLimit) (bound : k ≤ n) :
    Small (2 ^ (63 * k)) :=
  small_of_le (e := 63 * k) le_rfl (by unfold nameLimit at limit; omega)

theorem generationRoom (limit : P.measures.length < nameLimit) (bound : fuel ≤ P.measures.length)
    (count : ids.val.length ≤ P.measures.length)
    (inv : CurOk P P.measures.length fuel ids.val cur.val) :
    GenerationRoom P.measures.length ids cur := by
  refine ⟨inv.1,nameRoom (inv.1.le.trans (count.trans limit.le)) (by decide),?_⟩
  intro v hv
  obtain ⟨i,eq⟩ := List.getElem?_of_mem hv
  have lt : i < ids.val.length := by rw [← inv.1]; exact (List.getElem?_eq_some_iff.mp eq).1
  exact sparseRoom limit.le (inv.2 i _ v (List.getElem?_eq_getElem lt) eq).1
    (fuelSmall limit bound)

/-- All prefixes of the factor loop, with precisely the accumulator bound
from Meas.step_inner. The coefficient is a represented factor exponent. -/
def FactorMerges (n fuel : Nat) (cur : Generation) : Prop :=
  ∀ v ∈ cur.val, ∀ (d : Sparse) (j : Nat), j < nameLimit →
    WDimOk n (j * (2 ^ 31 * 2 ^ (63 * fuel))) d.val →
    ∀ z : I64, z.val.natAbs ≤ 2 ^ 31 →
      ∃ k r, plan.measures.wide_of z = ok k ∧ MergeWork n (j * (2 ^ 31 * 2 ^ (63 * fuel))) (2 ^ (63 * fuel)) (2 ^ 31)
        d.deref v.deref k r

theorem factorMerges (hp : Platform64) (limit : P.measures.length < nameLimit)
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
  refine mergeWork hp limit.le (by simpa using hd) (by simpa using he) wk lk
    (small_of_le (e := 31) le_rfl (by decide)) (fuelSmall limit bound.le) ?_
  rw [← Nat.succ_mul]
  apply small_le (fuelSmall limit (show fuel + 1 ≤ P.measures.length from bound))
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

theorem wideWork (rep : ProgramRep rp P) (counted : P.Representable)
    {m : Usize} {r : Sparse} (call : plan.measures.dim_wide rp m = ok r)
    (ok : WDimOk P.measures.length (2 ^ (63 * P.measures.length)) r.val) :
    WideWork rp P m r := by
  have hp := counted.1
  have limit := counted.2.2.1.2.1
  have hc := counted.2.2.1.2.2.1
  refine ⟨call,sparseRoom limit.le ok (fuelSmall limit le_rfl),?_⟩
  unfold plan.measures.dim_wide at call
  dsimp only at call
  split at call
  · have := meas_len rep
    cases Result.ok_injective call
    exact .inl ⟨by scalar_tac,rfl⟩
  · have hm : m.val < P.measures.length := by have := meas_len rep; scalar_tac
    obtain ⟨ids,reach,head,nd,closed⟩ := spec_imp_exists (reachable_spec rep hp limit m hm)
    have size := nd_len nd.1 nd.2
    obtain ⟨init,start,initial⟩ := spec_imp_exists (init_spec P ids)
    obtain ⟨last,loop,fuel,bound,final,-⟩ := spec_imp_exists
      (Meas.loop1_spec rep hp limit hc ids closed nd.2 init 0#usize false initial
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
      have se := fuelSmall limit bound
      obtain ⟨out,merge⟩ := mergeWork (e := v.deref) (K := 1) hp limit.le empty
        (by rw [deref_val]; exact (final.2 _ _ _ hit hv).1) wf (by rw [val]; simp)
        (small_of_le (e := 0) (by simp) (by decide)) se (by simpa using se)
      rw [merge.1,Result.ok.injEq] at call
      subst out
      refine .inr ⟨ids,init,last,fuel,p,v,one,reach,size,nameRoom (size.trans limit.le) (by decide),
        start,initial,generationRoom limit (Nat.zero_le _) size initial,?_,loop,bound,final,
        generationRoom limit bound size final,pos,hv,oneEq,merge⟩
      intro k old hk inv
      obtain ⟨next,step,after⟩ := spec_imp_exists (dim_step_spec rep hp limit hc k hk.le
        ids.deref old.deref (by simpa using closed) (by simpa using nd.2) (by simpa using inv))
      rw [deref_val] at after
      exact ⟨generationRoom limit hk.le size inv, factorMerges hp limit hk inv,
        next,step,after,generationRoom limit hk size after⟩

end Lemma.Machine
