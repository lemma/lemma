module
public import Proofs.Encode.Paths
public import Proofs.Admission.DecodedBounds
public import Proofs.Admission.DistinctUnits

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link.Admission
open HeapSpec TableSpec eval.table Encode plan.admission.declarations

variable {M : Type} {host : eval.storage.Storage M} {s f : M} {p q : ir.program.Program}

theorem distinct_cover (law : KeepsCells host) {k : Usize}
    (room : (p.definitions.val.map rowCount).sum < nameLimit)
    (call : distinct_units host s p = ok (.Ok k,f)) :
    ∃ b, b.entries.val.length = k.val ∧ ∀ x ∈ defsPairs p.definitions.val, x ∈ unitKeys b := by
  unfold distinct_units at call
  obtain ⟨⟨decision,next⟩,create,rest⟩ := (bind_eq_ok ..).mp call
  cases decision with
  | Err =>
    simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,ok.injEq] at rest
  | Ok a =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at rest
    have start := new_table law create
    obtain ⟨b,run,empty,wf⟩ := spec_imp_exists TableSpec.new_spec
    cases ok_injective (run.symm.trans start)
    obtain ⟨out,scan,len⟩ := distinct_scan law 0#usize wf (by
      simp [empty,defsPairs_length]
      exact name_le_max room) rest
    refine ⟨out,len,fun x mem => scan.covers _ (List.mem_append_right _ ?_)⟩
    simpa using mem

theorem Decoded.unit_allowance {P : Program} (decoded : Decoded q P) (wf : WfProgram q)
    (law : KeepsCells host) (fields : q = {p with exprs := q.exprs})
    (same : q.exprs.nodes = p.exprs.nodes) (room : (p.definitions.val.map rowCount).sum < nameLimit)
    {k : Usize} (call : distinct_units host s p = ok (.Ok k,f))
    (small : p.exprs.nodes.val.length + k.val < nameLimit) : ExpressionAllowance P := by
  obtain ⟨b,len,cover⟩ := distinct_cover law room call
  have ds := congrArg ir.program.Program.definitions fields
  change q.definitions = p.definitions at ds
  rw [← ds] at cover
  apply decoded.allowance wf ((unitKeys b).map fun x => Expr.sizeOf x.1.val x.2.val)
  · rintro ⟨d,m,u⟩ hs
    obtain ⟨D,t,r,atD,ht,hr,rfl,rfl⟩ := Encode.mem_sizeSpots.mp hs
    obtain ⟨rd,hd,rdRep⟩ := ow_forall₂_mem_right decoded.rep.1 (List.mem_of_getElem? atD)
    obtain ⟨rt,htab,rtRep⟩ := ow_forall₂_mem_right rdRep.2.2 ht
    obtain ⟨rr,hrow,rrRep⟩ := ow_forall₂_mem_right rtRep.2 hr
    have pair : (rt.measure,rr.name) ∈ defsPairs q.definitions.val :=
      List.mem_flatMap.mpr ⟨rd,hd,List.mem_flatMap.mpr ⟨rt,htab,List.mem_map.mpr ⟨rr,hrow,rfl⟩⟩⟩
    exact List.mem_map.mpr ⟨_,cover _ pair,by simp [rtRep.1.1,rrRep.1.1]⟩
  · simpa [unitKeys,len,same] using small

end Lemma.Link.Admission
