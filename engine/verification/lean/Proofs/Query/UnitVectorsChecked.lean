module
public import Proofs.Query.UnitVectorLayout

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.graph RoomUnit Meas QueryHnf
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {layout : InferenceLayout} {word entry header edge stride integer : Usize} {bound : Nat}

/-- The site flags, first-occurrence index, sparse dimensions, column
index and dense rows use one history. The number of rows is bounded
by the declared tables and their width by the measure representation. -/
theorem CandidateHost.unit_vectors (b : CandidateHost host m live word entry stride bound)
    (sites : SiteHost host m live word entry header edge)
    (physical : ObservedHost host m live layout) (native : layout.Native)
    (terms : FreshHost (Usize × plan.measures.Wide) host m live layout.term)
    (axes : ColumnHost host m live word measureLimit)
    (headers : FreshHost (alloc.vec.Vec eval.query.hnf.Integer) host m live layout.row)
    (coeff : FreshHost eval.query.hnf.Integer host m live integer) (size : integer.val ≤ 48)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior)
    {ctx : context.Ctx} {P : Program} {A : Annotations} (env : VEnv ctx P A)
    (ann : Annotations.Fits P A) (shape : Shaped P A)
    {d l : Usize} {dim : Slice (Usize × I64)} {D : Dimension} (hdim : DimListRep dim.val D)
    {u : eval.query.graph.UnitVectors} (run : VectorRun ctx P A d l dim u)
    (space : defRowsFrom ctx.program.definitions.val 0 ≤ bound) :
    try_unit_vectors (UnitBuffer.Blanket host) ctx d l dim state ⦃ r =>
      WorldEnded m live prior _root_.id (ok (.Ok u,())) (r.1,(),r.2) ⦄ := by
  obtain ⟨-,selected,dims,target,columns,hds,calls,htg,tok,hcs,-,hvs,-,htv⟩ := run
  have room : DimRoom P.measures.length := .of_room env.rep.2.2.1.2.1 (MeasureRoom.of_fits env.rep)
  have ds : List.Forall₂ (DimOk P) dims.val u.units.val := calls.imp (fun _ _ h => h.2)
  obtain ⟨small,fit⟩ := dimension_coefficients room ds
  obtain ⟨tgt,tf⟩ := target_coefficients hdim tok
  have rows : u.units.val.length * layout.row.val < 2 ^ (m.bits - 1) := by
    have le := (candidate_rows_le selected).trans space
    exact lt_of_le_of_lt (Nat.mul_le_mul le (native.rowSize.trans (by decide)))
      (by have := b.cells; omega : bound * 96 < 2 ^ (m.bits - 1))
  have cols : columns.val.length ≤ measureLimit := by
    obtain ⟨⟨res,⟨⟩⟩,call,cs,eq,inv⟩ := spec_imp_exists
      (cols_outer_spec (by have := axes.room; omega : measureLimit ≤ Usize.max) dims.deref
        target.deref (by rwa [deref_val]) (by rwa [deref_val]))
    dsimp only at eq
    subst res
    rw [hcs] at call
    cases ok_injective call
    exact cinv_length inv
  have bytes := measure_vector_room physical.width cols size
  unfold try_unit_vectors
  refine WorldEnded.stage paid (b.select_units sites here paid env ann shape selected space) rfl ?_ ?_
  · intros; simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]
  intro s1 p1 active1 pass1
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.stage pass1 (dimension_buffer_checked physical native active1 pass1 env.prog env.rep
    u.units.deref (by rwa [deref_val])) hds ?_ ?_
  · intros; simp only [uncurry,bind_ok,WorldId.from_err]
  intro s2 p2 active2 pass2
  simp only [uncurry,bind_ok]
  refine WorldEnded.stage pass2 (target_buffer_checked physical native active2 pass2 terms dim
    (measure_vector_room physical.width (dimListRep_length hdim) native.termSize)) htg ?_ ?_
  · intros; simp only [uncurry,bind_ok,WorldId.from_err]
  intro s3 p3 active3 pass3
  simp only [uncurry,bind_ok]
  refine WorldEnded.stage pass3 (axes.collect active3 pass3 dims.deref target.deref
    (by rwa [deref_val]) (by rwa [deref_val]) (alloc.vec.Vec.new _) 0#usize []
    (by simp [CInvWithin])) hcs ?_ ?_
  · intros; simp only [uncurry,bind_ok,WorldId.from_err]
  intro s4 p4 active4 pass4
  simp only [uncurry,bind_ok]
  refine WorldEnded.stage pass4 (vector_buffer_checked physical native active4 pass4 coeff headers
    dims.deref columns.deref (by rwa [deref_val]) (by rwa [deref_val])
    (by rwa [deref_val,ds.length_eq])) hvs ?_ ?_
  · intros; simp only [uncurry,bind_ok,WorldId.from_err]
  intro s5 p5 active5 pass5
  simp only [uncurry,bind_ok]
  refine WorldEnded.stage pass5 (dense_checked physical native coeff active5 pass5
    target.deref columns.deref tf (by rwa [deref_val])) htv ?_ ?_
  · intros; simp only [uncurry,bind_ok,WorldId.from_err]
  intro s6 p6 active6 pass6
  simp only [uncurry,bind_ok,spec_ok]
  exact .granted (writes := []) (by simp [Addressable]) (by simpa using active6)
    (by simpa using pass6) rfl

end Lemma.Ir.Execution
