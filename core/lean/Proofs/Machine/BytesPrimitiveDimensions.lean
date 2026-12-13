module
public import Proofs.Machine.BytesDimension
public import Proofs.Machine.BytesHeapType
public import Proofs.Primitives.DimensionsMerge

/-! Primitive dimensions use narrow exponents. Charge a merge to the consumed
input positions, including a pair that cancels, and retain the actual output
of the loop even when the caller discards it on exponent overflow. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs

namespace Lemma.Machine.GlobalBytes

def CopiedPath (d : Factors) :=
  ∃ v, primitives.copied d = ok v ∧ v.val = d.val ∧
    CountedPushPath (copyBody d) d.val.length dimBytes (alloc.vec.Vec.new _) v

theorem copiedPath {d : Factors} (size : d.val.length ≤ 2^32) : CopiedPath d := by
  obtain ⟨v,run,eq⟩ := spec_imp_exists (copied_spec d)
  exact ⟨v,run,eq,copyPath size (by decide) run⟩

abbrev ScaleCursor := Narrow × Bool × Usize
abbrev scaleBody (d : Factors) (n : I64) (z : ScaleCursor) :=
  primitives.dimension_scaled_loop.body d n z.1 z.2.1 z.2.2

def ScaledPath (d : Factors) (n : I64) (result : Option Narrow) :=
  primitives.dimension_scaled d n = ok result ∧
  if n != 0#i64 then ∃ v fits,
    History (scaleBody d n) (fun z _ => z.1.val.length ≤ z.2.2.val ∧ z.2.2.val ≤ d.val.length ∧
      GraphRoom z.1.val.length dimBytes) (alloc.vec.Vec.new _,true,0#usize) (v,fits) ∧
    v.val.length ≤ d.val.length ∧ GraphRoom v.val.length dimBytes ∧
    result = (if fits then some v else none)
  else result = some (alloc.vec.Vec.new _) ∧ GraphRoom 0 dimBytes

theorem scaledPath {d : Factors} {n result} (size : d.val.length ≤ 2^32)
    (call : primitives.dimension_scaled d n = ok result) : ScaledPath d n result := by
  refine ⟨call,?_⟩
  unfold primitives.dimension_scaled at call
  split at call
  · rename_i yes
    rw [ite_eq_left yes]
    obtain ⟨⟨v,fits⟩,run,call⟩ := (bind_eq_ok ..).mp call
    have seq := historyOfCall (body := scaleBody d n)
      (fun z => z.1.val.length ≤ z.2.2.val ∧ z.2.2.val ≤ d.val.length)
      (fun y => y.1.val.length ≤ d.val.length)
      (work := fun z _ => z.1.val.length ≤ z.2.2.val ∧ z.2.2.val ≤ d.val.length ∧
        GraphRoom z.1.val.length dimBytes)
      (s := (alloc.vec.Vec.new _,true,0#usize)) (t := (v,fits)) run (by simp)
    suffices path : History (scaleBody d n) (fun z _ => z.1.val.length ≤ z.2.2.val ∧
        z.2.2.val ≤ d.val.length ∧ GraphRoom z.1.val.length dimBytes)
        (alloc.vec.Vec.new _,true,0#usize) (v,fits) ∧ v.val.length ≤ d.val.length by
      refine ⟨v,fits,path.1,path.2,requestRoom (path.2.trans size) (by decide),?_⟩
      cases fits <;> exact (Result.ok_injective call).symm
    apply seq
    rintro ⟨out,good,i⟩ ⟨len,le⟩ r body
    dsimp only at len le
    refine ⟨⟨len,le,requestRoom ((len.trans le).trans size) (by decide)⟩,?_⟩
    dsimp only [scaleBody,primitives.dimension_scaled_loop.body] at body
    split_ifs at body
    · have lt : i.val < d.val.length := by scalar_tac
      obtain ⟨⟨k,x⟩,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨opt,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨⟨w,f⟩,make,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      have next : j.val = i.val+1 := by simpa using (usize_add_eq_ok.mp inc).2
      cases opt with
      | none => cases Result.ok_injective make; dsimp only; omega
      | some e =>
        obtain ⟨y,push,make⟩ := (bind_eq_ok ..).mp make
        cases Result.ok_injective make
        simp only [Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
        omega
    all_goals cases Result.ok_injective body; exact len.trans le
  · rename_i no
    rw [ite_eq_right no]
    exact ⟨(Result.ok_injective call).symm,requestRoom (by decide) (by decide)⟩

abbrev CombinedCursor := Narrow × Bool × Usize × Usize
abbrev combinedBody (d e : Factors) (sub : Bool) (z : CombinedCursor) :=
  primitives.combined_loop.body d e sub z.1 z.2.1 z.2.2.1 z.2.2.2

def Consumed (d e : Factors) (z : CombinedCursor) :=
  z.2.2.1.val ≤ d.val.length ∧ z.2.2.2.val ≤ e.val.length ∧
    z.1.val.length ≤ z.2.2.1.val + z.2.2.2.val

theorem combinedStep {d e sub z r} (before : Consumed d e z)
    (body : combinedBody d e sub z = ok r) :
    match r with
    | .cont u => Consumed d e u
    | .done w => w.1.val.length ≤ d.val.length + e.val.length := by
  obtain ⟨out,fits,i,j⟩ := z
  obtain ⟨li,lj,len⟩ := before
  dsimp only at li lj len
  dsimp only [combinedBody,primitives.combined_loop.body] at body
  split at body
  case isFalse => cases Result.ok_injective body; dsimp only; omega
  by_cases left : i < d.len <;> by_cases right : j < e.len
  · have il : i.val < d.val.length := by scalar_tac
    have jl : j.val < e.val.length := by scalar_tac
    simp only [left,not_le.mpr left,not_le.mpr right,↓reduceIte] at body
    obtain ⟨⟨u,x⟩,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨v,y⟩,-,body⟩ := (bind_eq_ok ..).mp body
    simp only [Std.uncurry_apply_pair] at body
    split at body
    · obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨k,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      have next : k.val = i.val+1 := by simpa using (usize_add_eq_ok.mp inc).2
      simp only [Consumed,Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
      omega
    split at body
    · obtain ⟨opt,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨⟨w,f⟩,make,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨k,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      have next : k.val = j.val+1 := by simpa using (usize_add_eq_ok.mp inc).2
      cases opt with
      | none => cases Result.ok_injective make; dsimp only [Consumed]; omega
      | some b =>
        obtain ⟨t,push,make⟩ := (bind_eq_ok ..).mp make
        cases Result.ok_injective make
        simp only [Consumed,Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
        omega
    obtain ⟨opt,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨sum,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨w,f⟩,make,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨k,inc,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨l,inc',body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have ik : k.val = i.val+1 := by simpa using (usize_add_eq_ok.mp inc).2
    have jl' : l.val = j.val+1 := by simpa using (usize_add_eq_ok.mp inc').2
    cases sum with
    | none => cases Result.ok_injective make; dsimp only [Consumed]; omega
    | some b =>
      obtain ⟨t,write,make⟩ := (bind_eq_ok ..).mp make
      cases Result.ok_injective make
      split at write
      · cases Result.ok_injective write; dsimp only [Consumed]; omega
      simp only [Consumed,Replay.vec_push_ok_val write,List.length_append,List.length_singleton]
      omega
  · have il : i.val < d.val.length := by scalar_tac
    simp only [left,not_lt.mp right,↓reduceIte] at body
    obtain ⟨p,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨k,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have next : k.val = i.val+1 := by simpa using (usize_add_eq_ok.mp inc).2
    simp only [Consumed,Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
    omega
  · have jl : j.val < e.val.length := by scalar_tac
    simp only [left,right,not_lt.mp left,not_le.mpr right,↓reduceIte] at body
    obtain ⟨⟨v,y⟩,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨opt,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨w,f⟩,make,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨k,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have next : k.val = j.val+1 := by simpa using (usize_add_eq_ok.mp inc).2
    cases opt with
    | none => cases Result.ok_injective make; dsimp only [Consumed]; omega
    | some b =>
      obtain ⟨t,push,make⟩ := (bind_eq_ok ..).mp make
      cases Result.ok_injective make
      simp only [Consumed,Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
      omega
  · simp only [left,right,↓reduceIte] at body
    cases Result.ok_injective body
    dsimp only
    omega

def CombinedPath (d e : Factors) (sub : Bool) (result : Option Narrow) :=
  primitives.combined d e sub = ok result ∧ ∃ v fits,
    History (combinedBody d e sub) (fun z _ => Consumed d e z ∧ GraphRoom z.1.val.length dimBytes)
      (alloc.vec.Vec.new _,true,0#usize,0#usize) (v,fits) ∧
    v.val.length ≤ d.val.length + e.val.length ∧ GraphRoom v.val.length dimBytes ∧
    result = (if fits then some v else none)

theorem combinedPath {d e : Factors} {sub result} (ld : d.val.length ≤ 2^32)
    (le : e.val.length ≤ 2^32) (call : primitives.combined d e sub = ok result) :
    CombinedPath d e sub result := by
  refine ⟨call,?_⟩
  unfold primitives.combined at call
  obtain ⟨⟨v,fits⟩,run,call⟩ := (bind_eq_ok ..).mp call
  have room : ∀ l ≤ d.val.length + e.val.length, GraphRoom l dimBytes :=
    fun l limit => graphRoomOf (by unfold graphLimit; omega) (by decide)
  have path := historyOfCall (body := combinedBody d e sub) (Consumed d e)
    (fun y => y.1.val.length ≤ d.val.length + e.val.length)
    (work := fun z _ => Consumed d e z ∧ GraphRoom z.1.val.length dimBytes)
    (s := (alloc.vec.Vec.new _,true,0#usize,0#usize)) (t := (v,fits)) run (by simp [Consumed])
    (fun z inv r step => ⟨⟨inv,room _ (inv.2.2.trans (Nat.add_le_add inv.1 inv.2.1))⟩,
      by cases r <;> exact combinedStep inv step⟩)
  refine ⟨v,fits,path.1,path.2,room _ path.2,?_⟩
  cases fits <;> exact (Result.ok_injective call).symm

end Lemma.Machine.GlobalBytes
