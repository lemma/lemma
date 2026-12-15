module
public import Proofs.Machine.BytesGraphSites
public import Proofs.Machine.BytesNatural

/-! Division scratch. Scaling can grow the dividend by one limb before
the separate zero push. Digit correction updates that same work array. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.math.naturals

namespace Lemma.Machine.LimbBytes

def ShortDivision (a : Slice U32) (d : U32) (q : Natural) (r : U32) : Prop :=
  divide_small a d = ok (q,r) ∧ ∃ copy raw,
    first a a.len = ok copy ∧ copy.val = a.val ∧ Space copy ∧
    divide_small_loop d copy 0#u32 a.len = ok (raw,r) ∧ raw.val.length = a.val.length ∧
    NormalSpace raw q

theorem shortDivision {a : Slice U32} {d : U32} (bound : a.val.length ≤ graphLimit)
    (pos : 0 < d.val) : ∃ q r, ShortDivision a d q r := by
  obtain ⟨copy,get,val⟩ := spec_imp_exists (first_spec a a.len (by simp))
  have eq : copy.val = a.val := by simpa using val
  have work : divide_small_loop d copy 0#u32 a.len ⦃ raw r =>
      raw.val.length = a.val.length ∧ r.val < d.val ⦄ := by
    unfold divide_small_loop
    apply loop.spec_decr_nat (measure := fun s : Digits × U32 × Usize => s.2.2.val)
      (inv := fun s => s.2.2.val ≤ a.val.length ∧ s.1.val.length = a.val.length ∧ s.2.1.val < d.val)
    · rintro ⟨v,r,i⟩ ⟨hi,hv,hr⟩
      unfold divide_small_loop.body
      dsimp only at hi hv hr ⊢
      split_ifs with h
      · have lt : 0 < i.val := by scalar_tac
        step as ⟨j,hj⟩
        step as ⟨x,hx⟩
        step as ⟨q,left,_,hl⟩
        step as ⟨y,back,_,hb⟩
        rw [hb]
        simp only [alloc.vec.Vec.set_val_eq,List.length_set]
        exact ⟨by omega,hv,hl,by omega⟩
      · rw [spec_ok]; exact ⟨hv,hr⟩
    simp [eq,pos]
  obtain ⟨⟨raw,r⟩,run,len,-⟩ := spec_imp_exists work
  obtain ⟨q,normalCall,-⟩ := spec_imp_exists (normal_spec raw)
  refine ⟨q,r,?_,copy,raw,get,eq,graphRoomOf (by rw [eq]; exact bound) (by decide),run,len,
    normalSpace (len.le.trans bound) normalCall⟩
  have final : divide_small a d ⦃ t => t = (q,r) ⦄ := by
    unfold divide_small
    simp only [get,run,bind_ok]
    step with (QueryWorld.spec_eq_ok normalCall) as ⟨n,hn⟩
    rw [hn]
  obtain ⟨t,eqt,et⟩ := spec_imp_exists final
  exact et ▸ eqt

def DigitSpace (w : Digits) (v : Slice U32) (q r : Digits) : Prop :=
  divide_digits w v = ok (q,r) ∧ Space w ∧ Space q ∧ Space r ∧
    q.val.length = w.val.length - v.val.length ∧ r.val.length = w.val.length ∧
    ∃ offset z, w.len - v.len = ok offset ∧ zeros offset = ok z ∧
      z.val.length = q.val.length ∧ Space z ∧ divide_digits_loop w v offset z = ok (q,r)

theorem digitSpace {w : Digits} {v : Slice U32} {m : Nat}
    (bound : w.val.length ≤ graphLimit) (pos : 0 < v.val.length)
    (len : w.val.length = m + v.val.length)
    (mag : nat w.val < base ^ m * nat v.val)
    (top : 0 < limbAt v.val (v.val.length - 1)) :
    ∃ q r, DigitSpace w v q r := by
  obtain ⟨offset,sub,lo,-⟩ := spec_imp_exists (UScalar.sub_spec (x := w.len) (y := v.len)
    (by simp [len]))
  have om : offset.val = m := by simpa [len] using lo
  obtain ⟨z,init,hz⟩ := spec_imp_exists (zeros_spec offset)
  have lz : z.val.length = m := by simp [hz,om]
  have work : divide_digits_loop w v offset z ⦃ q r =>
      q.val.length = m ∧ r.val.length = w.val.length ⦄ := by
    unfold divide_digits_loop
    apply loop.spec_decr_nat (measure := fun s : Digits × Usize × Digits => s.2.1.val)
      (inv := fun s => s.2.1.val ≤ m ∧ s.1.val.length = w.val.length ∧ s.2.2.val.length = m ∧
        nat s.1.val < base ^ s.2.1.val * nat v.val)
    · rintro ⟨u,i,t⟩ ⟨hi,lu,lt,hu⟩
      unfold divide_digits_loop.body
      dsimp only at hi lu lt hu ⊢
      split_ifs with h
      · have gt : 0 < i.val := by scalar_tac
        step as ⟨j,hj⟩
        have ij : i.val = j.val + 1 := by omega
        step with divide_digit_spec u v j pos (by omega) (by rw [← ij]; exact hu) top
          as ⟨left,digit,ll,_,hl⟩
        step as ⟨y,back,_,hb⟩
        rw [hb]
        simp only [alloc.vec.Vec.set_val_eq,List.length_set]
        exact ⟨by omega,ll.trans lu,lt,hl,by omega⟩
      · rw [spec_ok]; exact ⟨lt,lu⟩
    simp [om,lz,mag]
  obtain ⟨⟨q,r⟩,run,lq,lr⟩ := spec_imp_exists work
  refine ⟨q,r,?_,graphRoomOf bound (by decide),graphRoomOf (by omega) (by decide),
    graphRoomOf (lr.le.trans bound) (by decide),by omega,lr,offset,z,sub,init,lz.trans lq.symm,
    graphRoomOf (by omega) (by decide),run⟩
  unfold divide_digits
  simp only [sub,init,bind_ok,run]

def LongDivision (a b : Natural) (d : Division) : Prop :=
  divide_long a b = ok d ∧ ∃ f u v w q left rest,
    normalizer b.limbs.deref = ok f ∧
    ScaleSpace a.limbs.deref f 0#u32 u ∧ ScaleSpace b.limbs.deref f 0#u32 v ∧
    math.vectors.pushed u.limbs 0#u32 = ok w ∧
    w.val.length = u.limbs.val.length + 1 ∧ w.val.length ≤ a.limbs.val.length + 2 ∧
    DigitSpace w v.limbs.deref q left ∧ NormalSpace q d.quotient ∧
    ShortDivision left.deref f d.remainder rest

theorem longDivision {a b : Natural} (wb : Natural.Wf b)
    (pos : 0 < Natural.value b) (le : Natural.value b ≤ Natural.value a)
    (bound : a.limbs.val.length + 2 ≤ graphLimit) (cap : a.limbs.val.length + 1 < Usize.max) :
    ∃ d, LongDivision a b d := by
  have lb : b.limbs.val.length ≤ a.limbs.val.length := wb.length_le (lt_of_le_of_lt le (nat_lt _))
  have bn := Natural.length_pos pos
  obtain ⟨f,norm,hf⟩ := spec_imp_exists (normalizer_spec b.limbs.deref
    (by simpa using bn) (by simpa using wb.top bn))
  obtain ⟨u,cu,wu,eu⟩ := spec_imp_exists (scale_spec a.limbs.deref f 0#u32 (by simp; omega))
  obtain ⟨v,cv,wv,ev⟩ := spec_imp_exists (scale_spec b.limbs.deref f 0#u32 (by simp; omega))
  have su := scaleSpace (by simp; omega) (by simp; omega) cu
  have sv := scaleSpace (by simp; omega) (by simp; omega) cv
  have lu : u.limbs.val.length ≤ a.limbs.val.length + 1 := by simpa using su.2.1
  have uv : Natural.value u = f.val * Natural.value a := by simpa [Natural.value] using eu
  have vv : Natural.value v = f.val * Natural.value b := by simpa [Natural.value] using ev
  have vp : 0 < Natural.value v := by rw [vv]; exact Nat.mul_pos hf pos
  have vl : Natural.value v ≤ Natural.value u := by rw [uv,vv]; exact Nat.mul_le_mul_left _ le
  have lv : v.limbs.val.length ≤ u.limbs.val.length := wv.length_le (lt_of_le_of_lt vl (nat_lt _))
  have vn := Natural.length_pos vp
  obtain ⟨w,push,val⟩ := spec_imp_exists (with_spec u.limbs 0#u32 (by omega))
  have lw : w.val.length = u.limbs.val.length + 1 := by simp [val]
  let m := w.val.length - v.limbs.val.length
  have mag : nat w.val < base ^ m * nat v.limbs.val := by
    have eq : nat w.val = nat u.limbs.val := by simp [val,nat_concat]
    rw [eq]
    refine lt_of_lt_of_le (nat_lt u.limbs.val) ?_
    have split : base ^ u.limbs.val.length = base ^ m * base ^ (v.limbs.val.length - 1) := by
      rw [← Nat.pow_add]; congr 1; unfold m; omega
    rw [split]
    exact Nat.mul_le_mul_left _ (wv.le (List.ne_nil_of_length_pos vn))
  obtain ⟨q,left,ds⟩ := digitSpace (w := w) (v := v.limbs.deref) (m := m) (by omega)
    (by simpa using vn) (by rw [deref_val]; unfold m; omega)
    (by simpa using mag) (by simpa using wv.top vn)
  have lq := ds.2.2.2.2.1
  have ll := ds.2.2.2.2.2.1
  obtain ⟨quo,cq,-⟩ := spec_imp_exists (normal_spec q)
  obtain ⟨rem,rest,short⟩ := shortDivision (a := left.deref) (by rw [deref_val]; omega) hf
  refine ⟨⟨quo,rem⟩,?_,f,u,v,w,q,left,rest,norm,su,sv,push,lw,by omega,ds,
    normalSpace (by omega) cq,short⟩
  have final : divide_long a b ⦃ d => d = ⟨quo,rem⟩ ⦄ := by
    unfold divide_long
    simp only [norm,cu,cv,push,ds.1,bind_ok]
    step with (QueryWorld.spec_eq_ok cq) as ⟨n,hn⟩
    step with (QueryWorld.spec_eq_ok short.1) as ⟨r,s,hr⟩
    rw [hn,hr]
  obtain ⟨d,call,eq⟩ := spec_imp_exists final
  exact eq ▸ call

def DivisionSpace (a b : Natural) (d : Division) : Prop :=
  divide a b = ok d ∧
    ((∃ x r v, b.limbs.val = [x] ∧ ShortDivision a.limbs.deref x d.quotient r ∧
      small r = ok d.remainder ∧ v.val.length = 1 ∧ NormalSpace v d.remainder) ∨
    (b.limbs.len ≠ 1#usize ∧ ((compare a b = ok .Less ∧ zero = ok d.quotient ∧
      Natural.Insts.CoreCloneClone.clone a = ok d.remainder ∧ Space a.limbs) ∨
    (compare a b = ok .Equal ∧ one = ok d.quotient ∧ zero = ok d.remainder ∧
      ∃ v, NormalSpace v d.quotient ∧ v.val.length = 1) ∨
    (compare a b = ok .Greater ∧ LongDivision a b d))))

theorem divisionSpace {a b : Natural} {d} (wa : Natural.Wf a) (wb : Natural.Wf b)
    (pos : 0 < Natural.value b) (bound : a.limbs.val.length + 2 ≤ graphLimit)
    (cap : a.limbs.val.length + 1 < Usize.max) (call : divide a b = ok d) :
    DivisionSpace a b d := by
  refine ⟨call,?_⟩
  unfold divide at call
  dsimp only at call
  split_ifs at call with h
  · have size : b.limbs.val.length = 1 := by scalar_tac
    obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp size
    have xp : 0 < x.val := by simpa [Natural.value,hx] using pos
    obtain ⟨q,r,sd⟩ := shortDivision (a := a.limbs.deref) (by rw [deref_val]; omega) xp
    obtain ⟨n,v,sm,-,len,ns⟩ := smallSpace r
    have get : b.limbs.val[(0#usize : Usize).val]? = some x := by simp [hx]
    rw [HeapSpec.vec_index_ok get,bind_ok,sd.1,bind_ok] at call
    obtain ⟨t,ct,eq⟩ := (HeapSpec.bind_eq_ok _ _ _).mp call
    rw [sm,Result.ok.injEq] at ct
    subst t
    rw [Result.ok.injEq] at eq
    subst d
    exact .inl ⟨x,r,v,hx,sd,sm,len,ns⟩
  refine .inr ⟨h,?_⟩
  obtain ⟨o,cmp,ord⟩ := spec_imp_exists (compare_natural_spec wa wb)
  rw [cmp,bind_ok] at call
  cases o with
  | Less =>
    obtain ⟨z,cz,-⟩ := spec_imp_exists zero_spec
    simp only [cz,bind_ok,natural_clone_eq,Result.ok.injEq] at call
    subst d
    exact .inl ⟨cmp,cz,natural_clone_eq a,graphRoomOf (by omega) (by decide)⟩
  | Equal =>
    obtain ⟨z,cz,-⟩ := spec_imp_exists zero_spec
    obtain ⟨n,v,co,-,len,ns⟩ := smallSpace 1#u32
    have oneCall : one = ok n := co
    simp only [oneCall,cz,bind_ok,Result.ok.injEq] at call
    subst d
    exact .inr (.inl ⟨cmp,oneCall,cz,v,ns,len⟩)
  | Greater =>
    obtain ⟨t,space⟩ := longDivision wb pos (Nat.le_of_lt ord) bound cap
    change divide_long a b = ok d at call
    rw [space.1,Result.ok.injEq] at call
    exact .inr (.inr ⟨cmp,call ▸ space⟩)

end Lemma.Machine.LimbBytes
