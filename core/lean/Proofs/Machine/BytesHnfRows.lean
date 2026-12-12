module
public import Proofs.Machine.BytesGraphWide
public import Proofs.Machine.BytesHnfArithmetic

/-! Storage along the generated HNF loops. The planner checks rows which
are read. Newly reduced pivots can be discarded before a subsequent read,
so their storage follows instead from the operands of minus_multiple. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.Link.QueryHnf Lemma.Link.RoomUnit Lemma.Ir.Hnf

namespace Lemma.Machine.HnfBytes

abbrev Z := eval.query.hnf.Integer
abbrev Row := alloc.vec.Vec Z
abbrev Matrix := alloc.vec.Vec Row
abbrev Basis := alloc.vec.Vec eval.query.hnf.Pivot

def EntrySpace (k : Nat) (x : Z) : Prop :=
  x.magnitude.limbs.val.length ≤ k ∧ GraphRoom x.magnitude.limbs.val.length 4 ∧
  eval.query.hnf.Integer.Insts.CoreCloneClone.clone x = ok x

def RowSpace (n k : Nat) (v : Row) : Prop :=
  v.val.length = n ∧ GraphRoom v.val.length 32 ∧
  alloc.vec.CloneVec.clone eval.query.hnf.Integer.Insts.CoreCloneClone v = ok v ∧
  ∀ x ∈ v.val, EntrySpace k x

theorem limbRoom {n} (le : n ≤ 2 * roomLimbs + 2) : GraphRoom n 4 := by
  exact graphRoomOf (LimbBytes.hnfLimit le) (by decide)

theorem entrySpace {x z} (rep : QueryHnf.IntRep x z) (room : Roomy z) : EntrySpace roomLimbs x :=
  have h := (roomy_iff_limbs rep).mpr room
  ⟨h,limbRoom (by omega),integer_clone_eq x⟩

theorem rowSpace {v : Row} {n} {a : List Int} (le : n ≤ nameLimit) (len : a.length = n)
    (rep : RowRep v.val a) (room : RowRoomy a) : RowSpace n roomLimbs v := by
  have l := (rowRep_length rep).trans len
  refine ⟨l,nameRoom (l.le.trans le) (by decide),row_clone_eq v,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := List.getElem?_of_mem hx
  obtain ⟨z,hz,h⟩ := Lemma.Link.forall₂_getElem? rep hi
  exact entrySpace h (room z (List.mem_of_getElem? hz))

theorem atRoom {a i} (room : RowRoomy a) (lt : i < a.length) : Roomy (entry a i) := by
  rw [entry_eq lt]
  exact room _ (List.getElem_mem _)

/-- Both operands, the signed division, and the actual unsigned division.
Its quotient and remainder also bound the inputs to the negative correction. -/
def DivideSpace (a b : Row) (i : Nat) (d : eval.query.hnf.Division) : Prop :=
  ∃ x y, a.val[i]? = some x ∧ b.val[i]? = some y ∧
    EntrySpace roomLimbs x ∧ EntrySpace roomLimbs y ∧
    eval.query.hnf.divide x y = ok d ∧ EntrySpace roomLimbs d.quotient ∧
    EntrySpace roomLimbs d.remainder ∧
    ∃ u, math.naturals.divide x.magnitude y.magnitude = ok u ∧
      Natural.Wf u.quotient ∧ Natural.Wf u.remainder ∧
      u.quotient.limbs.val.length ≤ roomLimbs ∧ u.remainder.limbs.val.length ≤ roomLimbs ∧
      GraphRoom u.quotient.limbs.val.length 4 ∧ GraphRoom u.remainder.limbs.val.length 4 ∧
      LimbBytes.DivisionSpace x.magnitude y.magnitude u ∧ LimbBytes.Correction x y u d

theorem divideSpace {a b : Row} {A B i} (ha : RowRep a.val A) (hb : RowRep b.val B)
    (ia : i < A.length) (ib : i < B.length) (ra : RowRoomy A) (rb : RowRoomy B)
    (nz : entry B i ≠ 0) :
    ∃ d, DivideSpace a b i d ∧ QueryHnf.IntRep d.quotient (entry A i / entry B i) ∧
      QueryHnf.IntRep d.remainder (entry A i % entry B i) := by
  obtain ⟨x,hx,rx⟩ := rowRep_get ha ia
  obtain ⟨y,hy,ry⟩ := rowRep_get hb ib
  have sx := entrySpace rx (atRoom ra ia)
  have sy := entrySpace ry (atRoom rb ib)
  have max := roomLimbs_lt
  have cap : x.magnitude.limbs.val.length + 1 < Usize.max := by have := sx.1; omega
  obtain ⟨d,call,hq,hr⟩ := spec_imp_exists (QueryHnf.divide_spec rx ry nz cap)
  have pos : 0 < Natural.value y.magnitude := by rw [← ry.natAbs]; omega
  obtain ⟨u,div,wq,wr,eq,er⟩ := spec_imp_exists (divide_natural_spec rx.1 ry.1 pos cap)
  have lq : u.quotient.limbs.val.length ≤ roomLimbs := by
    rw [Natural.length_iff wq,eq]
    exact lt_of_le_of_lt (Nat.div_le_self ..) ((Natural.length_iff rx.1).mp sx.1)
  have lr : u.remainder.limbs.val.length ≤ roomLimbs := by
    rw [Natural.length_iff wr,er]
    exact lt_trans (Nat.mod_lt _ pos) ((Natural.length_iff ry.1).mp sy.1)
  have rem : Roomy (entry A i % entry B i) := by
    have := Int.emod_nonneg (entry A i) nz
    have := Int.emod_lt (entry A i) nz
    exact lt_of_le_of_lt (by omega : (entry A i % entry B i).natAbs ≤ (entry B i).natAbs)
      (atRoom rb ib)
  exact ⟨d,⟨x,y,hx,hy,sx,sy,call,entrySpace hq (roomy_ediv (atRoom ra ia)),entrySpace hr rem,
    u,div,wq,wr,lq,lr,limbRoom (by omega),limbRoom (by omega),
    LimbBytes.divisionSpace rx.1 ry.1 pos (LimbBytes.hnfLimit (by have := sx.1; omega)) cap div,
    LimbBytes.correction call div wr lq sy.1⟩,hq,hr⟩

def DifferenceSpace (x q y r : Z) : Prop :=
  EntrySpace roomLimbs x ∧ EntrySpace roomLimbs q ∧ EntrySpace roomLimbs y ∧
  ∃ p neg, eval.query.hnf.multiply q y = ok p ∧ EntrySpace (2 * roomLimbs) p ∧
    eval.query.hnf.negate p = ok neg ∧ neg.magnitude = p.magnitude ∧
    eval.query.hnf.subtract x p = ok r ∧
    LimbBytes.ProductSpace q.magnitude y.magnitude p.magnitude ∧
    LimbBytes.SumSpace x.negative neg.negative x.magnitude neg.magnitude r.magnitude ∧ EntrySpace (2 * roomLimbs + 1) r

theorem differenceSpace {x q y a z b} (hx : QueryHnf.IntRep x a) (hq : QueryHnf.IntRep q z) (hy : QueryHnf.IntRep y b)
    (ha : Roomy a) (hz : Roomy z) (hb : Roomy b) :
    ∃ r, QueryHnf.IntRep r (a - z * b) ∧ DifferenceSpace x q y r := by
  have sx := entrySpace hx ha
  have sq := entrySpace hq hz
  have sy := entrySpace hy hb
  have max := roomLimbs_lt
  have lx := sx.1
  have lq := sq.1
  have ly := sy.1
  obtain ⟨p,mul,hp⟩ := spec_imp_exists (QueryHnf.multiply_spec hq hy (by omega))
  have lp : p.magnitude.limbs.val.length ≤ 2 * roomLimbs := by
    rw [hp.length_le,Int.natAbs_mul,two_mul,pow_add]
    exact Nat.mul_lt_mul'' hz hb
  obtain ⟨neg,sign,-,mag⟩ := spec_imp_exists (negate_spec hp)
  obtain ⟨r,sub,hr⟩ := spec_imp_exists (QueryHnf.subtract_spec hx hp (by omega) (by omega))
  have lr : r.magnitude.limbs.val.length ≤ 2 * roomLimbs + 1 := by
    have h1 := (hx.length_le (k := 2 * roomLimbs)).mp (by omega)
    have h2 := hp.length_le.mp lp
    rw [hr.length_le,pow_succ]
    have le := Int.natAbs_sub_le a (z * b)
    have bound := Nat.mul_le_mul_left (base ^ (2 * roomLimbs)) (by decide : 2 ≤ base)
    omega
  exact ⟨r,hr,sx,sq,sy,p,neg,mul,⟨lp,limbRoom (by omega),integer_clone_eq p⟩,
    sign,mag,sub,LimbBytes.signedProduct (by omega) mul,
    LimbBytes.signedSum lx (by rw [mag]; exact lp) (by
      unfold eval.query.hnf.subtract at sub
      rwa [sign,bind_ok] at sub),lr,limbRoom (by omega),integer_clone_eq r⟩

theorem sameEntry {x y z} (hx : QueryHnf.IntRep x z) (hy : QueryHnf.IntRep y z) : x = y := by
  obtain ⟨s,m⟩ := (hx.eq_iff hy).mp rfl
  have eq := (Natural.eq_iff hx.1 hy.1).mpr m
  cases x
  cases y
  congr

def MinusSpace (w : Usize) (a : Row) (q : Z) (b r : Row) : Prop :=
  eval.query.hnf.minus_multiple a.deref q b.deref w = ok r ∧
  RowSpace w.val (2 * roomLimbs + 1) r ∧
  ∀ i < w.val, ∃ x y z, a.val[i]? = some x ∧ b.val[i]? = some y ∧
    r.val[i]? = some z ∧ DifferenceSpace x q y z

theorem minusSpace {w : Usize} {a b : Row} {A B q z}
    (le : w.val ≤ nameLimit) (ha : RowRep a.val A) (hb : RowRep b.val B)
    (la : A.length = w.val) (lb : B.length = w.val)
    (ra : RowRoomy A) (rb : RowRoomy B) (hq : QueryHnf.IntRep q z) (rz : Roomy z) :
    ∃ r, MinusSpace w a q b r ∧ RowRep r.val (minusMultiple w.val A z B) := by
  obtain ⟨r,call,rep⟩ := spec_imp_exists (minus_multiple_spec a.deref q b.deref w
    (by simpa using ha) hq (by simpa using hb) la.ge lb.ge ra rz rb)
  have len := (rowRep_length rep).trans (minusMultiple_length ..)
  have each : ∀ i < w.val, ∃ x y t, a.val[i]? = some x ∧ b.val[i]? = some y ∧
      r.val[i]? = some t ∧ DifferenceSpace x q y t := by
    intro i hi
    obtain ⟨x,ix,hx⟩ := rowRep_get ha (i := i) (by omega)
    obtain ⟨y,iy,hy⟩ := rowRep_get hb (i := i) (by omega)
    obtain ⟨t,it,ht⟩ := rowRep_get rep (i := i) (by rw [minusMultiple_length]; exact hi)
    rw [entry_minusMultiple,ite_eq_left hi] at ht
    obtain ⟨s,hs,cost⟩ := differenceSpace hx hq hy (atRoom (i := i) ra (by omega)) rz (atRoom (i := i) rb (by omega))
    exact ⟨x,y,t,ix,iy,it,sameEntry hs ht ▸ cost⟩
  refine ⟨r,⟨call,⟨len,nameRoom (len.le.trans le) (by decide),row_clone_eq r,?_⟩,each⟩,rep⟩
  intro t ht
  obtain ⟨i,get⟩ := List.getElem?_of_mem ht
  obtain ⟨x,y,t',-,-,it,-,-,-,p,neg,-,-,-,-,-,-,-,cost⟩ :=
    each i (len ▸ (List.getElem?_eq_some_iff.mp get).1)
  rw [get,Option.some.injEq] at it
  exact it.symm ▸ cost

end Lemma.Machine.HnfBytes
