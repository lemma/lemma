module
public import Proofs.ExecutionDeliver

/-! The request has precisely the bindings of the input. The supplied
value representation includes path IDs inside amounts. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval

variable {h : heap.Heap} {ids : Slice Usize} {keys : List Key}
    {values : alloc.vec.Vec request.ReqVal} {pairs : List (Usize × Usize)} {r : request.Request}
    {f : Key → Option ReqVal}

/-- Interpretation of the runtime's resolved value table and the original
pairs, independently of the Core request, its entry order or its index. -/
structure InputMeaning (h : heap.Heap) (keys : List Key)
    (values : alloc.vec.Vec request.ReqVal) (pairs : List (Usize × Usize))
    (f : Key → Option ReqVal) : Prop where
  earlier : ∀ i v, values.val[i]? = some v → ∀ j ∈ reqValParts v, j < i
  represented : ∀ i, i < values.val.length → ∃ x, ReqValRep values.val h i x
  supplied : ∀ k x, f k = some x ↔ ∃ pair ∈ pairs, keys[pair.1.val]? = some k ∧
    ReqValRep values.val h pair.2.val x

theorem BoundKeys.meaning (valid : BoundKeys ids.val values pairs r)
    (heap : RequestPaths h) (paths : PathIds h ids.val keys)
    (input : InputMeaning h keys values pairs f) : RequestRep h r f ∧ WfRequest h r := by
  refine ⟨⟨?_,?_,valid.indexed⟩,valid.well_formed paths.inside input.earlier⟩
  · intro e member
    obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨pair,_,key,_,lt⟩ := forall₂_getElem?' valid.ordered get
    obtain ⟨k,_,atPath⟩ := forall₂_getElem? paths key
    obtain ⟨x,rep⟩ := input.represented _ lt
    exact ⟨k,x,atPath,by rwa [valid.same]⟩
  intro k x
  rw [input.supplied]
  constructor
  · rintro ⟨pair,mem,address,rep⟩
    obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨e,entry,atKey,atVal,_⟩ := forall₂_getElem? valid.ordered get
    obtain ⟨id,read,atId⟩ := forall₂_getElem?' paths address
    rw [atKey,Option.some.injEq] at read
    subst id
    refine ⟨i,e,entry,atId,?_,by rwa [valid.same,← atVal]⟩
    intro j other lt prev same
    have eq := given_pathRep_inj heap.valid same atId
    have early : (r.entries.val.map (·.1.val))[j]? = (r.entries.val.map (·.1.val))[i]? := by
      simp [prev,entry,eq]
    have within : j < (r.entries.val.map (·.1.val)).length := by
      rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp prev).1
    exact (Nat.ne_of_lt lt) ((List.Nodup.getElem?_inj within valid.unique).mp early)
  · rintro ⟨i,e,entry,atId,_,rep⟩
    obtain ⟨pair,get,atKey,atVal,_⟩ := forall₂_getElem?' valid.ordered entry
    obtain ⟨key,address,seen⟩ := forall₂_getElem? paths atKey
    rw [given_pathRep_functional seen atId] at address
    exact ⟨pair,List.mem_of_getElem? get,address,by rwa [atVal,← valid.same]⟩

end Lemma.Ir.Execution
