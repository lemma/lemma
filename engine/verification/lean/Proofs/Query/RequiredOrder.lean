module
public import Proofs.Query.KeyOrder
public import Proofs.Query.Contract
public import Proofs.Query.RequiredLoop

/-! **The list that `required` returns is determined.** `RequiredGood` says which keys the list has and that
they ascend (`Key.Before`). So whatever the place, the heap and the way in which the keys are found,
two lists that meet it for the same required keys stand for one list of keys (`required_list_unique`),
and no key is in it twice (`required_list_once`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.QueryContract

open Lemma.Ir

variable {required : Key → Prop} {heap heap' : eval.heap.Heap} {ks ks' : alloc.vec.Vec Usize}

/-- Two answers for the same keys stand for one list of keys. -/
theorem required_list_unique (good : KeyAnswer required heap (.Keys ks))
    (good' : KeyAnswer required heap' (.Keys ks')) :
    ∃ xs : List Key, List.Forall₂ (fun i k => PathRep heap i.val k) ks.val xs ∧
      List.Forall₂ (fun i k => PathRep heap' i.val k) ks'.val xs := by
  obtain ⟨⟨xs,reads⟩,all⟩ := good
  obtain ⟨⟨ys,reads'⟩,all'⟩ := good'
  obtain ⟨sorted,mem⟩ := all xs reads
  obtain ⟨sorted',mem'⟩ := all' ys reads'
  obtain rfl := ascending_unique sorted sorted' fun k => (mem k).symm.trans (mem' k)
  exact ⟨xs,reads,reads'⟩

/-- No path identifier is in the list twice. -/
theorem required_list_once (good : KeyAnswer required heap (.Keys ks)) : ks.val.Nodup := by
  obtain ⟨⟨xs,reads⟩,all⟩ := good
  have sorted := (all xs reads).1
  clear all
  generalize ks.val = is at reads ⊢
  induction reads with
  | nil => exact .nil
  | @cons i k is xs path rest ih =>
    obtain ⟨least,sorted⟩ := List.pairwise_cons.mp sorted
    refine List.nodup_cons.mpr ⟨fun mem => ?_,ih sorted⟩
    obtain ⟨l,inside,same⟩ := forall₂_mem_left rest mem
    exact Key.before_irrefl k (given_pathRep_functional path same ▸ least l inside)

end Lemma.Link.QueryContract
