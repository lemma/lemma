module
public import Proofs.Query.UnitVectorsChecked
public import Proofs.Query.SpanMember
import all Proofs.Query.SpanMember

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.graph RoomUnit Meas QueryHnf
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {layout : InferenceLayout} {word entry header edge stride integer : Usize} {bound : Nat}

open Hnf QueryWorld Lemma.Size

/-- Decide which candidate units may name a declaration. The site's
vectors, matrix and reduction use one sequence of reservations. -/
theorem CandidateHost.nameable_units (b : CandidateHost host m live word entry stride bound)
    (sites : SiteHost host m live word entry header edge)
    (physical : ObservedHost host m live layout) (native : layout.Native)
    (terms : FreshHost (Usize × plan.measures.Wide) host m live layout.term)
    (axes : ColumnHost host m live word measureLimit)
    (headers : FreshHost (alloc.vec.Vec eval.query.hnf.Integer) host m live layout.row)
    (coeff : FreshHost eval.query.hnf.Integer host m live integer) (size : integer.val ≤ 48)
    (limbs : FreshHost U32 host m live 4#usize)
    {pivot : Usize} (pivots : FreshHost eval.query.hnf.Pivot host m live pivot)
    (pivotSize : pivot.val ≤ 48)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior)
    {ctx : context.Ctx} {P : Program} {A : Annotations} (env : VEnv ctx P A)
    (ann : Annotations.Fits P A) (shape : Shaped P A)
    {d l : Usize} (hm : ∃ D mm, P.definitions[d.val]? = some D ∧ D.member l.val = some mm)
    (space : defRowsFrom ctx.program.definitions.val 0 ≤ bound) (work : P.unitWork A ≤ stepRoom) :
    try_nameable_units (UnitBuffer.Blanket host) (plan.premises.TableBuffer.Blanket _ host)
      ctx d l state ⦃ r => WorldEnded m live prior _root_.id
        (try_nameable_units Lemma_irEvalQueryGraphUnitBuffer (Lemma_irPlanPremisesTableBuffer _)
          ctx d l ()) (r.1,(),r.2) ⦄ := by
  obtain ⟨D,mm,hD,hmm⟩ := hm
  unfold try_nameable_units
  obtain ⟨o,ho,hov⟩ := spec_imp_exists (Lemma.Link.given_member env.prog env.tables d l)
  simp only [ho,bind_ok]
  rw [hD] at hov
  dsimp only at hov
  rw [hmm] at hov
  obtain ⟨rm,rfl,hmrep⟩ := hov
  dsimp only
  simp only [amount_dimension_eq,bind_ok]
  have hdr := amount_dimension_rep hmrep.2.1
  cases hro : rTyDim rm.ty with
  | none =>
    rw [spec_ok]
    exact .unchanged here paid
  | some dimv =>
  rw [hro] at hdr
  cases hdm : amountDim mm.ty with
  | none => rw [hdm] at hdr; exact hdr.elim
  | some Dm =>
  rw [hdm] at hdr
  dsimp only
  have dim : DimListRep dimv.deref.val Dm := by rwa [deref_val]
  obtain ⟨u,hu,units,vs,tg,run⟩ := spec_imp_exists (unit_vectors_run env d l ⟨D,mm,hD,hmm⟩ _ dim)
  have vectors := b.unit_vectors sites physical native terms axes headers coeff size here paid
    env ann shape dim run space
  refine WorldEnded.stage paid vectors rfl (by
    intros; simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history active pass
  simp only [unit_vectors_direct hu,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨-,selected,dims,target,columns,-,calls,-,-,-,inv,-,dense,-,length⟩ := run
  have cols : (unitTarget P A d.val l.val Dm).length ≤ measureLimit := by
    rw [← rowRep_length tg,length]
    exact cinv_length inv
  have rows : (unitVectors P A d.val l.val Dm).length * layout.row.val < 2 ^ (m.bits - 1) := by
    rw [← vs.length_eq,dense.length_eq]
    have le := (candidate_rows_le selected).trans space
    rw [calls.length_eq]
    exact lt_of_le_of_lt (Nat.mul_le_mul le (native.rowSize.trans (by decide)))
      (by have := b.cells; omega : bound * 96 < 2 ^ (m.bits - 1))
  have small : 2 * memberBits (unitVectors P A d.val l.val Dm)
      (unitTarget P A d.val l.val Dm) ≤ stepRoom :=
    le_trans (Nat.le_add_left _ _) ((unitWork_le hD hmm hdm).trans work)
  have hvs : RowsRep u.vectors.deref.val (unitVectors P A d.val l.val Dm) := by rwa [deref_val]
  have ht : RowRep u.target.deref.val (unitTarget P A d.val l.val Dm) := by rwa [deref_val]
  have width := unitVectors_width P A d.val l.val Dm
  obtain ⟨yes,call,_⟩ := span_result (try_member_spec _ _ hvs ht width) (member_size hvs ht width) small
  refine WorldEnded.stage pass (span_member limbs physical.width coeff headers pivots active pass hvs ht
    width small (measure_vector_room physical.width cols size) rows
    (measure_vector_room physical.width cols pivotSize)) call (by
    intros; simp only [uncurry,bind_ok,WorldId.from_err]) ?_
  intro last history' active' pass'
  simp only [call,uncurry,bind_ok]
  cases yes <;> simp only [Bool.false_eq_true,↓reduceIte,spec_ok] <;> exact .unchanged active' pass'

end Lemma.Ir.Execution
