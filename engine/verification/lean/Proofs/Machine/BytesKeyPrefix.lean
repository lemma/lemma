module
public import Proofs.Machine.BytesCapacity
public import Proofs.Query.RustLists2KeyedTyped

@[expose] public section

open Aeneas Aeneas.Std Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Link.QueryLists

namespace Lemma.Machine

structure KeyRunBytes (run : eval.query.astep.lists.KeyRun) : Prop where
  reads : VecFits run.reads.val.length placeBytes
  starts : VecFits (run.starts.val.length + 1) idBytes
  pool : VecFits run.pool.val.length 40
  keys : ∀ choice ∈ run.pool.val, VecFits choice.keys.val.length placeBytes
  span : VecFits run.pool.val.length idBytes


theorem keyRunBytesOf {w heap gs R Φ l v ts} (prem : KeyedPrem w heap gs R Φ l)
    (pin : ∀ o, MayOut w ⟨Φ,l⟩ o ↔ o = .val v) (hv : v.asList? = some ts)
    {nodes h keyRun i} (rep : KeyRunRep nodes h keyRun
      (KR.empty.elems w.ctx.prog (repOf (hideR gs R)) (ts.take i))) :
    KeyRunBytes keyRun ∧ keyRun.reads.val.length ≤ 2^56 ∧ keyRun.pool.val.length ≤ 2^56 := by
  obtain ⟨length,-,-,-,reads,pool⟩ := prem.2.2 v ts pin hv
  let rp := repOf (hideR gs R)
  obtain ⟨r,p,s⟩ := elems_len w.ctx.prog rp (ts.take i)
  rw [List.map_take] at r p
  have rlen := rep.1.length_eq.le.trans (r.trans ((QueryLists.sum_take_le _ _).trans reads))
  have choices := rep.2.2.2.2.2
  have plen := choices.length_eq.le.trans (p.trans ((QueryLists.sum_take_le _ _).trans pool))
  have slen : keyRun.starts.val.length = (ts.take i).length := by
    rw [← List.length_map (f := fun u : Usize => u.val),rep.2.2.2.2.1]
    exact s
  rw [List.length_take] at slen
  refine ⟨⟨?_,?_,?_,?_,?_⟩,rlen,plen⟩
  · unfold VecFits placeBytes isizeMax; omega
  · unfold VecFits idBytes isizeMax; omega
  · unfold VecFits isizeMax; omega
  · intro choice mem
    obtain ⟨z,hz,rel⟩ := QuerySearch.forall₂_mem_left choices mem
    rw [(elems_fields ..).2.2.2.2.1] at hz
    obtain ⟨t,-,ht⟩ := List.mem_flatMap.mp hz
    obtain ⟨u,-,hu⟩ := List.mem_filterMap.mp ht
    obtain ⟨j,qs,-,keys,-,eq⟩ := choiceE_some hu
    have := prem.2.1 j qs keys
    rw [rel.2.1.length_eq,eq]
    unfold VecFits placeBytes isizeMax
    omega
  · unfold VecFits idBytes isizeMax; omega

end Lemma.Machine
