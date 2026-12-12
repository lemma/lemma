module
public import Proofs.Machine.BytesGraphSites

/-! Raw limb allocations, before removal of high zeros. A carry is
appended even when zero. A product grows once per left input limb. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.math.naturals

namespace Lemma.Machine

/-- Each state, including the last, has a storage witness for its actual body result. -/
inductive History {S T : Type} (body : S → Result (ControlFlow S T))
    (work : S → ControlFlow S T → Prop) : S → T → Prop where
  | stop {s t} : body s = ok (.done t) → work s (.done t) → History body work s t
  | more {s u t} : body s = ok (.cont u) → work s (.cont u) →
      History body work u t → History body work s t

theorem history {S T : Type} (measure : S → Nat) (inv : S → Prop)
    (post : T → Prop) (body : S → Result (ControlFlow S T)) (work : S → ControlFlow S T → Prop)
    (start : S)
    (step : ∀ s, inv s → body s ⦃ r => work s r ∧ match r with
        | .done t => post t
        | .cont u => inv u ∧ measure u < measure s ⦄)
    (init : inv start) :
    loop body start ⦃ t => History body work start t ∧ post t ⦄ := by
  apply loop.spec_decr_nat measure (fun s => inv s ∧
    ∀ t, History body work s t → History body work start t)
  · rintro s ⟨hs,pre⟩
    obtain ⟨r,eq,cost,h⟩ := spec_imp_exists (step s hs)
    rw [eq,spec_ok]
    cases r with
    | done t => exact ⟨pre t (.stop eq cost),h⟩
    | cont u => exact ⟨⟨h.1,fun t tail => pre t (.more eq cost tail)⟩,h.2⟩
  exact ⟨init,fun _ h => h⟩

end Lemma.Machine

namespace Lemma.Machine.LimbBytes

abbrev Digits := alloc.vec.Vec U32

def Space (v : Digits) : Prop := GraphRoom v.val.length 4

def NormalSpace (v : Digits) (a : Natural) : Prop :=
  normal v = ok a ∧ Space v ∧ Space a.limbs ∧
  ∃ k, significant v.deref = ok k ∧ k.val ≤ v.val.length ∧ a.limbs.val.length = k.val ∧
    ((k = v.len ∧ a.limbs = v) ∨ (k ≠ v.len ∧ first v.deref k = ok a.limbs))

theorem normalSpace {v : Digits} {a} (bound : v.val.length ≤ graphLimit)
    (call : normal v = ok a) : NormalSpace v a := by
  have fit : Space v := graphRoomOf bound (by decide)
  obtain ⟨k,eq,hk,-,-⟩ := spec_imp_exists (significant_spec v.deref)
  rw [deref_val] at hk
  refine ⟨call,fit,?_⟩
  unfold normal at call
  simp only [eq,bind_ok] at call
  split_ifs at call with h
  · rw [Result.ok.injEq] at call; subst a
    exact ⟨fit,k,eq,hk,by simp [h],.inl ⟨h,rfl⟩⟩
  obtain ⟨copy,get,val⟩ := spec_imp_exists (first_spec v.deref k (by simpa using hk))
  rw [get,bind_ok] at call
  rw [Result.ok.injEq] at call; subst a
  have len : copy.val.length = k.val := by simp [val,Nat.min_eq_left hk]
  exact ⟨graphRoomOf (len.le.trans (hk.trans bound)) (by decide),k,eq,hk,len,.inr ⟨h,get⟩⟩

theorem normalBound {v a} (s : NormalSpace v a) : a.limbs.val.length ≤ v.val.length := by
  obtain ⟨k,-,hk,eq,-⟩ := s.2.2.2
  exact eq.le.trans hk

def CarrySpace (start : Digits) (b : Slice U32) (factor more : U32) (a : Natural) : Prop :=
  Space start ∧ ∃ work carry raw,
    add_scaled start b factor 0#usize start.len more = ok (work,carry) ∧
    work.val.length = start.val.length ∧ Space work ∧
    math.vectors.pushed work carry = ok raw ∧ raw.val.length = start.val.length + 1 ∧
    NormalSpace raw a

theorem carrySpace {start : Digits} {b factor more a} (bound : start.val.length + 1 ≤ graphLimit)
    (cap : start.val.length < Usize.max)
    (call : (Aeneas.Std.bind (add_scaled start b factor 0#usize start.len more) fun p =>
      Aeneas.Std.bind (math.vectors.pushed p.1 p.2) normal) = ok a) : CarrySpace start b factor more a := by
  obtain ⟨⟨work,carry⟩,add,len,-⟩ := spec_imp_exists
    (add_scaled_spec start b factor 0#usize start.len more (by simp))
  obtain ⟨raw,push,val⟩ := spec_imp_exists (with_spec work carry (by omega))
  simp only [add,bind_ok,push] at call
  have size : raw.val.length = start.val.length + 1 := by simp [val,len]
  exact ⟨graphRoomOf (by omega) (by decide),work,carry,raw,add,len,
    graphRoomOf (by omega) (by decide),push,size,normalSpace (by omega) call⟩

def ScaleSpace (v : Slice U32) (factor more : U32) (a : Natural) : Prop :=
  scale v factor more = ok a ∧ a.limbs.val.length ≤ v.val.length + 1 ∧
  ∃ z, zeros v.len = ok z ∧ z.val.length = v.val.length ∧ CarrySpace z v factor more a

theorem scaleSpace {v : Slice U32} {f more a} (bound : v.val.length + 1 ≤ graphLimit)
    (cap : v.val.length < Usize.max) (call : scale v f more = ok a) : ScaleSpace v f more a := by
  obtain ⟨z,init,hz⟩ := spec_imp_exists (zeros_spec v.len)
  have size : z.val.length = v.val.length := by simp [hz]
  have same : z.len = v.len := UScalar.eq_of_val_eq (by simpa using size)
  refine ⟨call,?_⟩
  unfold scale at call
  simp only [init,bind_ok] at call
  rw [← same] at call
  have carry := carrySpace (start := z) (b := v) (factor := f) (more := more)
    (by omega) (by omega) call
  refine ⟨?_,z,init,size,carry⟩
  obtain ⟨-,w,c,r,-,-,-,-,lr,normal⟩ := carry
  exact (normalBound normal).trans (by omega)

def ShorterSpace (a b r : Natural) : Prop :=
  add_shorter a b = ok r ∧ alloc.vec.CloneVec.clone core.clone.CloneU32 a.limbs = ok a.limbs ∧
    CarrySpace a.limbs b.limbs.deref 1#u32 0#u32 r

theorem shorterSpace {a b r : Natural} (bound : a.limbs.val.length + 1 ≤ graphLimit)
    (cap : a.limbs.val.length < Usize.max) (call : add_shorter a b = ok r) :
    ShorterSpace a b r := by
  obtain ⟨v,clone,rfl⟩ := spec_imp_exists (limbs_clone a.limbs)
  refine ⟨call,clone,carrySpace bound cap ?_⟩
  unfold add_shorter at call
  rw [clone,bind_ok] at call
  exact call

def AddSpace (a b r : Natural) : Prop :=
  add a b = ok r ∧ (if a.limbs.len < b.limbs.len then ShorterSpace b a r else ShorterSpace a b r)

theorem addSpace {a b r : Natural} (ba : a.limbs.val.length + 1 ≤ graphLimit)
    (bb : b.limbs.val.length + 1 ≤ graphLimit)
    (ca : a.limbs.val.length < Usize.max) (cb : b.limbs.val.length < Usize.max)
    (call : add a b = ok r) : AddSpace a b r := by
  refine ⟨call,?_⟩
  unfold add at call
  dsimp only at call
  split_ifs at call ⊢
  · exact shorterSpace bb cb call
  · exact shorterSpace ba ca call

def SubSpace (a b r : Natural) : Prop :=
  subtract a b = ok r ∧ Space a.limbs ∧
  alloc.vec.CloneVec.clone core.clone.CloneU32 a.limbs = ok a.limbs ∧ ∃ raw borrow,
    subtract_scaled a.limbs b.limbs.deref 1#u32 0#usize a.limbs.len = ok (raw,borrow) ∧
    raw.val.length = a.limbs.val.length ∧ NormalSpace raw r

theorem subSpace {a b r : Natural} (bound : a.limbs.val.length ≤ graphLimit)
    (call : subtract a b = ok r) : SubSpace a b r := by
  obtain ⟨v,clone,rfl⟩ := spec_imp_exists (limbs_clone a.limbs)
  obtain ⟨⟨raw,borrow⟩,sub,len,-⟩ := spec_imp_exists
    (subtract_scaled_spec a.limbs b.limbs.deref 1#u32 0#usize a.limbs.len (by simp))
  refine ⟨call,graphRoomOf bound (by decide),clone,raw,borrow,sub,len,
    normalSpace (len.le.trans bound) ?_⟩
  unfold subtract at call
  simp only [clone,bind_ok,sub] at call
  exact call

/-- The selected magnitude operation, including cancellation. -/
def SumSpace (sa sb : Bool) (a b r : Natural) : Prop :=
  if sa = sb then AddSpace a b r else
    (compare a b = ok .Greater ∧ SubSpace a b r) ∨
    (compare a b = ok .Less ∧ SubSpace b a r) ∨
    (compare a b = ok .Equal ∧ zero = ok r ∧ Space r.limbs)

def ProductStep (a b : Slice U32) (s : Digits × Usize)
    (r : ControlFlow (Digits × Usize) Digits) : Prop :=
  s.1.val.length = s.2.val + b.val.length ∧ Space s.1 ∧ match r with
    | .done v => v = s.1
    | .cont t => ∃ x work carry, a.val[s.2.val]? = some x ∧
        add_scaled s.1 b x s.2 b.len 0#u32 = ok (work,carry) ∧
        work.val.length = s.1.val.length ∧ Space work ∧
        math.vectors.pushed work carry = ok t.1 ∧ t.1.val.length = work.val.length + 1

theorem productHistory (a b : Slice U32) (z : Digits) (hz : z.val.length = b.val.length)
    (bound : a.val.length + b.val.length ≤ graphLimit)
    (cap : a.val.length + b.val.length ≤ Usize.max) :
    product_loop a b z 0#usize ⦃ r =>
      History (fun s : Digits × Usize => product_loop.body a b s.1 s.2) (ProductStep a b)
        (z,0#usize) r ∧ r.val.length = a.val.length + b.val.length ⦄ := by
  unfold product_loop
  apply history (fun s : Digits × Usize => a.val.length - s.2.val)
    (fun s => s.2.val ≤ a.val.length ∧ s.1.val.length = s.2.val + b.val.length)
  · rintro ⟨s,i⟩ ⟨hi,hl⟩
    dsimp only at hi hl ⊢
    have fit : Space s := graphRoomOf (by omega) (by decide)
    unfold product_loop.body
    dsimp only
    split_ifs with h
    · have lt : i.val < a.val.length := by scalar_tac
      have get := List.getElem?_eq_getElem lt
      obtain ⟨⟨work,carry⟩,add,len,-⟩ := spec_imp_exists
        (add_scaled_spec s b a.val[i.val] i b.len 0#u32 (by simp [hl]))
      obtain ⟨r,push,val⟩ := spec_imp_exists (with_spec work carry (by omega))
      have size : r.val.length = work.val.length + 1 := by simp [val]
      rw [HeapSpec.slice_index_ok get,bind_ok,add,bind_ok]
      step with (QueryWorld.spec_eq_ok push) as ⟨out,eq⟩
      subst out
      step as ⟨j,hj⟩
      refine ⟨⟨hl,fit,_,work,carry,get,add,len,graphRoomOf (by omega) (by decide),push,size⟩,?_⟩
      scalar_tac
    · rw [spec_ok]
      exact ⟨⟨hl,fit,rfl⟩,by scalar_tac⟩
  simp [hz]

def ProductSpace (a b r : Natural) : Prop :=
  multiply a b = ok r ∧
  (∀ i ≤ a.limbs.val.length, GraphRoom (i + b.limbs.val.length) 4) ∧
  ∃ z raw, zeros b.limbs.deref.len = ok z ∧ Space z ∧
    product_loop a.limbs.deref b.limbs.deref z 0#usize = ok raw ∧
    History (fun s : Digits × Usize => product_loop.body a.limbs.deref b.limbs.deref s.1 s.2)
      (ProductStep a.limbs.deref b.limbs.deref) (z,0#usize) raw ∧
    raw.val.length = a.limbs.val.length + b.limbs.val.length ∧ NormalSpace raw r

theorem productSpace {a b r : Natural} (bound : a.limbs.val.length + b.limbs.val.length ≤ graphLimit)
    (cap : a.limbs.val.length + b.limbs.val.length ≤ Usize.max)
    (call : multiply a b = ok r) : ProductSpace a b r := by
  obtain ⟨z,init,hz⟩ := spec_imp_exists (zeros_spec b.limbs.deref.len)
  have size : z.val.length = b.limbs.val.length := by simp [hz]
  obtain ⟨raw,eq,steps,len⟩ := spec_imp_exists (productHistory a.limbs.deref b.limbs.deref z
    (by simpa using size) (by simpa using bound) (by simpa using cap))
  rw [deref_val,deref_val] at len
  refine ⟨call,fun i hi => graphRoomOf (by omega) (by decide),z,raw,init,
    graphRoomOf (by omega) (by decide),eq,steps,len,normalSpace (by omega) ?_⟩
  unfold multiply product at call
  simpa only [init,eq,bind_ok] using call

theorem smallSpace (x : U32) :
    ∃ r v, small x = ok r ∧ math.vectors.pushed (alloc.vec.Vec.new _) x = ok v ∧
      v.val.length = 1 ∧ NormalSpace v r := by
  obtain ⟨r,call,-⟩ := spec_imp_exists (small_spec x)
  obtain ⟨v,push,val⟩ := spec_imp_exists (with_spec (alloc.vec.Vec.new _) x
    (by simp [alloc.vec.Vec.new]; scalar_tac))
  have len : v.val.length = 1 := by simp [val,alloc.vec.Vec.new]
  refine ⟨r,v,call,push,len,normalSpace (len.le.trans (by decide)) ?_⟩
  unfold small at call
  rwa [push,bind_ok] at call

theorem zeroSpace {r : Natural} (call : zero = ok r) : Space r.limbs := by
  have eq : zero = ok {limbs := alloc.vec.Vec.new _} := rfl
  rw [eq,Result.ok.injEq] at call
  subst r
  exact graphRoomOf (by simp [alloc.vec.Vec.new]) (by decide)

end Lemma.Machine.LimbBytes
