module
public import Proofs.Query.ConditionVotes
public import Proofs.Query.WorldPayment

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions PatternWitness.Work PlanRoom

variable {places : List Place} {users : Rows} {v : Votes}
  {child parent : Usize} {x y : Place}

/-- Rust appends each user in place. The functional index prepends it. -/
def Registered (places : List Place) (v : Votes) (users : Rows) :=
  RowsRep places v.users.deref (fun x => (users x).reverse)

theorem EmptyAt.registered (empty : EmptyAt places.length v) :
    Registered places v (fun _ => []) := by
  intro i x atPlace
  refine ⟨alloc.vec.Vec.new Usize,?_,.nil⟩
  rw [deref_val,empty.1,List.getElem?_replicate]
  simp [(List.getElem?_eq_some_iff.mp atPlace).1]

variable [DecidableEq Place]

theorem Registered.store (reg : Registered places v users) (unique : places.Nodup)
    (key : places[child.val]? = some x) (owner : places[parent.val]? = some y)
    {row dst : Indices} (get : v.users.val[child.val]? = some row)
    (added : dst.val = row.val ++ [parent]) :
    Registered places {v with users := v.users.set child dst} (link y users x) := by
  intro i z atPlace
  obtain ⟨a,pos,rep⟩ := reg i z atPlace
  rw [deref_val] at pos
  simp only [deref_val,alloc.vec.Vec.set_val_eq,link]
  by_cases eq : child.val = i
  · subst i
    rw [key] at atPlace
    rw [get] at pos
    cases atPlace
    cases pos
    refine ⟨dst,List.getElem?_set_self (List.getElem?_eq_some_iff.mp get).1,?_⟩
    rw [added,Function.update_self,List.reverse_cons]
    exact List.rel_append rep (.cons owner .nil)
  · have ne : z ≠ x := by
      intro same
      subst z
      exact eq ((List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp key).1 unique).mp
        (key.trans atPlace.symm))
    rw [Function.update_of_ne ne,List.getElem?_set_ne eq]
    exact ⟨a,pos,rep⟩

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word : Usize} {bound : Nat}

theorem register_edge (reg : Registered places v users) (unique : places.Nodup)
    (key : places[child.val]? = some x) (owner : places[parent.val]? = some y)
    (slots : SlotsAt Usize host m live word) (width : m.bits = Usize.numBits)
    (small : (users x).length < bound) (room : bound + 2 ≤ Usize.max)
    (bytes : bound * word.val < 2 ^ (m.bits - 1))
    (active : live state prior) (paid : Passed m prior) :
    ∃ next, Registered places next (link y users x) ∧ next.left = v.left ∧
      Votes.edge (plan.typing.Slot.Blanket _ host) v child parent state ⦃ r =>
        WorldEnded m live prior id (ok (.Ok (),next)) r ⦄ := by
  obtain ⟨a,get,rep⟩ := reg _ _ key
  rw [deref_val] at get
  have len := rep.length_eq
  rw [List.length_reverse] at len
  obtain ⟨dst,push,added⟩ := gv_push_ok a parent (by omega)
  refine ⟨_,reg.store unique key owner get added,rfl,?_⟩
  unfold Votes.edge
  simp only [vec_index_mut_ok get,bind_ok,uncurry]
  obtain ⟨xs,fit,next,⟨b,save,app,here,pass⟩ | ⟨reason,save,stop⟩⟩ :=
    slots.write_bounded width active paid (v := a) parent (by omega) room bytes
  · rw [push,ok.injEq] at app
    cases app
    simp only [save,uncurry,bind_ok,spec_ok]
    exact WorldEnded.granted fit here pass rfl
  · simp only [save,uncurry,bind_ok,spec_ok]
    exact WorldEnded.stopped paid fit stop rfl

end Lemma.Ir.Execution.Conditions
