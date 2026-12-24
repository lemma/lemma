module
public import Proofs.Admission.Types

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.Admission
open HeapSpec Lemma.Ir.Execution PlanRoom

def validPart : ir.syntax.Part → Result Bool
  | .Measure m => plan.admission.measure m
  | _ => ok true

def plainPart : ir.syntax.KeyPart → ir.syntax.Part
  | .Plain p | .Range p => p

theorem decode_part {p : ir.syntax.Part} {n : Usize} (valid : validPart p = ok true)
    (room : plan.room.largest_part p = ok n) (bound : n.val ≤ stepRoom / 2) :
    ∃ x, PartRep p x ∧ x.Named ∧ x.Counted := by
  cases p with
  | Boolean => exact ⟨.boolean,True.intro,True.intro,True.intro⟩
  | Text => exact ⟨.text,True.intro,True.intro,True.intro⟩
  | Number => exact ⟨.number,True.intro,True.intro,True.intro⟩
  | Measure m =>
    obtain ⟨d,h,n,c⟩ := decode_measure (m := m) valid room bound
    exact ⟨.measure d,h,n,c⟩

theorem decode_key {p : ir.syntax.KeyPart} {n : Usize} (valid : validPart (plainPart p) = ok true)
    (room : plan.room.largest_part (plainPart p) = ok n) (bound : n.val ≤ stepRoom / 2) :
    ∃ x, KeyPartRep p x ∧ x.Named ∧ x.Counted := by
  obtain ⟨x,rep,named,counted⟩ := decode_part valid room bound
  cases p with
  | Plain _ => exact ⟨.plain x,rep,named,counted⟩
  | Range _ => exact ⟨.range x,rep,named,counted⟩

theorem decode_keys {parts : alloc.vec.Vec ir.syntax.KeyPart} {n i m : Usize} {b : Bool}
    (valid : plan.admission.ty_loop parts i b = ok true)
    (room : plan.room.largest_key_part_loop (alloc.vec.Vec.deref parts) m i = ok n)
    (bound : n.val ≤ stepRoom / 2) :
    b = true ∧ m.val ≤ n.val ∧ ∃ xs, List.Forall₂ KeyPartRep (parts.val.drop i.val) xs ∧
      ∀ x ∈ xs, x.Named ∧ x.Counted := by
  rw [plan.admission.ty_loop,loop] at valid
  rw [plan.room.largest_key_part_loop,loop] at room
  obtain ⟨step,call,rest⟩ := (bind_eq_ok ..).mp valid
  obtain ⟨update,measure,tail⟩ := (bind_eq_ok ..).mp room
  cases b with
  | false =>
    simp [plan.admission.ty_loop.body,ok.injEq] at call
    subst step
    simp [ok.injEq] at rest
  | true =>
    refine ⟨rfl,?_⟩
    simp only [plan.admission.ty_loop.body,ite_true] at call
    unfold plan.room.largest_key_part_loop.body at measure
    by_cases more : i < parts.len
    · have lt : i.val < parts.val.length := by scalar_tac
      have read := List.getElem?_eq_getElem lt
      have sm : i < Slice.len (alloc.vec.Vec.deref parts) := by
        change i.val < (Slice.len _).val
        simpa using lt
      have get : Slice.index_usize (alloc.vec.Vec.deref parts) i = ok parts.val[i.val] :=
        slice_index_ok (by rw [deref_val]; exact read)
      simp only [more,ite_true,vec_index_ok read,bind_ok] at call
      simp only [sm,ite_true,get,bind_ok] at measure
      obtain ⟨pass,check,complete⟩ := (bind_eq_ok ..).mp call
      obtain ⟨size,largest,add⟩ := (bind_eq_ok ..).mp measure
      obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      have hj : j.val = i.val + 1 := by simpa using eq
      obtain ⟨top,larger,val⟩ := spec_imp_exists (larger_spec m size)
      simp only [larger,inc,bind_ok,ok.injEq] at add complete
      subst update step
      change plan.admission.ty_loop parts j pass = _ at rest
      change plan.room.largest_key_part_loop (alloc.vec.Vec.deref parts) top j = _ at tail
      obtain ⟨rfl,le,xs,rep,okAll⟩ := decode_keys rest tail bound
      rw [val,max_le_iff] at le
      have good : validPart (plainPart parts.val[i.val]) = ok true := by
        cases h : parts.val[i.val] with
        | Plain p | Range p => cases p <;> simp [h,plainPart,validPart] at check ⊢; exact check
      have limit : plan.room.largest_part (plainPart parts.val[i.val]) = ok size := by
        cases h : parts.val[i.val] <;> simpa [h,plainPart] using largest
      obtain ⟨x,h,named,counted⟩ := decode_key good limit (le.2.trans bound)
      rw [List.drop_eq_getElem_cons lt]
      rw [hj] at rep
      exact ⟨le.1,x::xs,.cons h rep,by simp [named,counted]; exact okAll⟩
    · have le : parts.val.length ≤ i.val := by scalar_tac
      have sm : ¬ i < Slice.len (alloc.vec.Vec.deref parts) := by
        change ¬ i.val < (Slice.len _).val
        simpa using le
      simp [sm,ok.injEq] at measure
      subst update
      cases ok_injective tail
      rw [List.drop_eq_nil_of_le le]
      exact ⟨le_rfl,[],.nil,by simp⟩
termination_by parts.val.length - i.val
decreasing_by omega

theorem decode_type {t : ir.syntax.Ty} {n : Usize}
    (valid : plan.admission.ty t = ok true)
    (room : plan.room.largest_ty t = ok n)
    (bound : n.val ≤ stepRoom / 2) :
    ∃ ty, TyRep t ty ∧ ty.Named ∧ ty.Counted := by
  cases t with
  | Elem e =>
    obtain ⟨x,h,n,c⟩ := decode_element (e := e) valid room bound
    exact ⟨.elem x,h,n,c⟩
  | List e =>
    obtain ⟨x,h,n,c⟩ := decode_element (e := e) valid room bound
    exact ⟨.list x,h,n,c⟩
  | Keyed ds ps =>
    unfold plan.admission.ty at valid
    unfold plan.room.largest_ty at room
    obtain ⟨okSet,check,remaining⟩ := (bind_eq_ok ..).mp valid
    obtain ⟨okLength,len,looped⟩ := (bind_eq_ok ..).mp remaining
    obtain ⟨ids,maxIds,part⟩ := (bind_eq_ok ..).mp room
    obtain ⟨keys,maxKeys,final⟩ := (bind_eq_ok ..).mp part
    obtain ⟨r,larger,val⟩ := spec_imp_exists (larger_spec ids keys)
    rw [final,ok.injEq] at larger
    subst r
    rw [val,max_le_iff] at bound
    obtain ⟨rfl,_,xs,rel,all⟩ := decode_keys (i := 0#usize) (m := 0#usize)
      (parts := ps) looped maxKeys bound.2
    cases okSet with
    | false => cases ok_injective len
    | true =>
      obtain ⟨s,h,hn,hc⟩ := decode_set check maxIds bound.1
      have count : ps.val.length < nameLimit := by simpa [input_named,ok.injEq] using len
      simp only [UScalar.ofNatCore_val_eq,List.drop_zero] at rel
      refine ⟨.keyed s xs,⟨h,rel⟩,⟨hn,fun x hx => (all x hx).1⟩,
        hc,?_,fun x hx => (all x hx).2⟩
      rwa [← rel.length_eq]

end Lemma.Link.Admission
