module
public import Proofs.ListScan

/-! Inspect the members of a definition at one particular incoming application or row, in their
order: the label that is found is that of the first member that is a missing list and is free. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.RoomUnit

def ChecksBinding (ctx : eval.context.Ctx) (edge : Option (Usize × eval.heap.Seg))
    (free : Nat → Prop) : Prop :=
  match edge with
  | none => ∀ l, free l
  | some (parent,seg) => ∀ l : Usize, ∃ b, (match seg with
      | .Label list => ctx.row_binds parent list l
      | .Application n => ctx.application_binds parent n l
      | .Position _ => fail .panic) = ok b ∧
      (b = false ↔ free l.val)

theorem unbound_list_spec (ctx : eval.context.Ctx) {P : Program} (prog : ProgramRep ctx.program P)
    (d : Usize) (valid : d.val < P.definitions.length) (edge : Option (Usize × eval.heap.Seg))
    (free : Nat → Prop) (binding : ChecksBinding ctx edge free) :
    plan.input_lists.unbound_list ctx d edge ⦃ r => match r with
      | none => ∀ l, ¬MissingAt P d.val free l
      | some l => FirstAt P d.val free l.val ⦄ := by
  have hd := List.getElem?_eq_getElem valid
  obtain ⟨rd,hrd,rep⟩ := forall₂_getElem?' prog.1 hd
  let ms := P.definitions[d.val].members
  have len : rd.members.val.length = ms.length := rep.1.length_eq
  unfold plan.input_lists.unbound_list
  simp only [vec_at d hrd,bind_ok,plan.input_lists.unbound_list_loop]
  apply loop.spec_decr_nat
    (measure := fun q : Option (Usize × eval.heap.Seg) × Usize => ms.length - q.2.val)
    (inv := fun q => q.1 = edge ∧ q.2.val ≤ ms.length ∧
      ∀ m ∈ ms.take q.2.val, m.MissingList → ¬free m.label)
  · rintro ⟨a,i⟩ ⟨rfl,le,prior⟩
    simp only at le prior ⊢
    unfold plan.input_lists.unbound_list_loop.body
    by_cases hi : i.val < ms.length
    · have lt : i < alloc.vec.Vec.len rd.members := by
        simpa [alloc.vec.Vec.len,UScalar.lt_equiv,len] using hi
      have hm := List.getElem?_eq_getElem hi
      obtain ⟨rm,hrm,repM⟩ := forall₂_getElem?' rep.1 hm
      obtain ⟨b,run,hb⟩ := spec_imp_exists (needs_fallback_spec ctx.program rm _ repM)
      have next (no : ms[i.val].MissingList → ¬free ms[i.val].label) :
          ∀ m ∈ ms.take (i.val+1), m.MissingList → ¬free m.label := by
        rw [List.take_add_one,hm]
        simp only [Option.toList_some,List.mem_append,List.mem_singleton]
        rintro m (mem | rfl)
        · exact prior m mem
        · exact no
      have found (yes : free rm.label.val) (missing : ms[i.val].MissingList) :
          FirstAt P d.val free rm.label.val :=
        ⟨_,i.val,_,hd,hm,repM.1.1.symm,missing,yes,prior⟩
      simp only [lt,↓reduceIte,vec_at i hrm,bind_ok,run]
      cases b with
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte]
        step as ⟨j,hj⟩
        refine ⟨by omega,?_,by omega⟩
        rw [hj]
        exact next (fun h => (Bool.false_ne_true (hb.mpr h)).elim)
      | true =>
        cases a with
        | none =>
          simp only [↓reduceIte,bind_ok,uncurry,Bool.false_eq_true,spec_ok]
          exact found (binding _) (hb.mp rfl)
        | some pair =>
          obtain ⟨parent,n⟩ := pair
          obtain ⟨bound,call,freeAt⟩ := binding rm.label
          cases n <;> simp only at call
          all_goals
           cases bound with
           | false =>
             simp only [↓reduceIte,call,bind_ok,uncurry,Bool.false_eq_true,spec_ok]
             exact found (freeAt.mp rfl) (hb.mp rfl)
           | true =>
             simp only [↓reduceIte,call,bind_ok,uncurry]
             step as ⟨j,hj⟩
             refine ⟨by omega,?_,by omega⟩
             rw [hj]
             exact next (fun _ h => Bool.false_ne_true (freeAt.mpr (repM.1.1.symm ▸ h)).symm)
    · have stop : ¬ i < alloc.vec.Vec.len rd.members := by
        simpa [alloc.vec.Vec.len,UScalar.lt_equiv,len] using hi
      rw [List.take_of_length_le (by omega : ms.length ≤ i.val)] at prior
      simp only [stop,↓reduceIte,spec_ok]
      rintro l ⟨D,hD,m,mem,missing,rfl,yes⟩
      rw [hd] at hD
      cases hD
      exact prior m mem missing yes
  · simp

end Lemma.Link.RoomUnit
