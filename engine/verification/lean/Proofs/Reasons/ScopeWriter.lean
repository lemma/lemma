module
public import Proofs.Reasons.ScopeTables
public import Proofs.Reasons.ScopeSpot
public import Proofs.Plan.ReportsLean
import Proofs.Steps.Replay

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

open plan.scope_reasons

variable {M : Type} {w : Writer M} {rp : ir.program.Program} {ra : ir.annotations.Annotations}

def flat (inst : plan.reports.ReportBuffer M) (out : ReportsVec)
    (value : plan.reports.Report) (state : M) : Emission M := do
  let (r,next,v) ← inst.report state out value
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | .Continue _ => ok (.Ok v,next)
  | .Break residual =>
    let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      ReportsVec (core.convert.FromSame eval.storage.Stop) residual
    ok (error,next)

theorem tracks_flat (width : w.machine.bits = Usize.numBits)
    (out : ReportsVec) (value : plan.reports.Report)
    (empty : reasonPath value.reason = []) :
    w.Tracks out (flat directReports out value ())
      (flat (plan.reports.ReportBuffer.Blanket w.host) out value) := by
  intro result direct
  simp only [flat,plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.report,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at direct
  obtain ⟨v,push,eq⟩ := (HeapSpec.bind_eq_ok ..).mp direct
  have contents := Replay.vec_push_ok_val push
  have small := v.property
  rw [contents,List.length_append,List.length_singleton] at small
  refine ⟨v,(congrArg Prod.fst (ok_injective eq)).symm,single contents ?_⟩
  intro base state obs here passed
  have atWrite := obs state
  simp only [empty,List.length_nil,freshEvents,ite_true,List.append_nil] at atWrite
  unfold Arrives
  simp [empty,diagnosticEvents,diagnosticPath,freshEvents]
  obtain ⟨next,written | stopped⟩ := checked_report (atWrite here) value here passed width small
  · obtain ⟨other,added,call,alive,pass⟩ := written
    rw [push,ok.injEq] at added
    subst other
    exact ⟨next,.inl ⟨by simp [flat,call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch],alive,pass⟩⟩
  · obtain ⟨reason,call,kind,failure⟩ := stopped
    specialize failure []
    rw [List.append_nil] at failure
    refine ⟨next,.inr ⟨reason,by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,flat,call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch],?_⟩⟩
    rcases kind with rfl | rfl
    · exact ⟨_,.inl ⟨rfl,failure⟩⟩
    · exact ⟨_,.inr ⟨rfl,failure⟩⟩

theorem tracks_failures (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits) (sh : plan.Shared)
    (spot : plan.reports.Spot) (out : ReportsVec)
    {P : Program} {A : Annotations} {S : Spot}
    (hin : PlanInputs rp ra P A) (indexes : ReportIndexes rp ra P A sh)
    (hs : SpotRep spot S) (hS : InProg P S) (ready : w.Covers rp ra P A)
    (failed : ¬ Accepted P A) :
    w.Tracks out (scope_failures directReports rp ra sh spot ((),out))
      (fun s => scope_failures (plan.reports.ReportBuffer.Blanket w.host) rp ra sh spot (s,out)) := by
  unfold scope_failures
  cases spot with
  | Measure m => exact w.tracks_stay out
  | Program => exact tracks_flat width out ⟨.Program,.Scope,.Cycle,false⟩ rfl
  | Definition d =>
    exact tracks_flat width out ⟨.Definition d,.Scope,.DuplicateName,false⟩ rfl
  | Member d l =>
    apply Tracks.read
    intro member hit
    cases member with
    | none => exact w.tracks_stay out
    | some i =>
      apply Tracks.read
      intro defn definitionAt
      apply Tracks.read
      intro decl memberAt
      apply Tracks.read
      intro ann annotated
      apply Tracks.read
      intro fit fits
      have allowed : w.Allows rp ra decl.expr ann ∧ CheckedPaths sh.members rp ra d decl.expr ann fit := by
        cases S <;> simp only [SpotRep] at hs
        rename_i dl ll
        obtain ⟨hd,hl⟩ := hs
        obtain ⟨D,hDl,hsome⟩ := hS
        obtain ⟨m,hmem⟩ := Option.isSome_iff_exists.mp hsome
        obtain ⟨rd,hrd,hdr⟩ := forall₂_getElem?' hin.1.1 hDl
        have hrd' : rp.definitions.val[d.val]? = some rd := by rw [hd.1]; exact hrd
        rw [declaration_lookup_eq indexes.members d l hrd'] at hit
        obtain ⟨o,call,ho⟩ := Lemma.Proofs.spec_imp_exists (scopeA_find_member hdr l)
        rw [hit,ok.injEq] at call
        subst o
        obtain ⟨m',hm',hmm'⟩ := ho
        rw [hl.1,hmem] at hmm'
        cases hmm'
        obtain ⟨rm,hrm,hmrep⟩ := forall₂_getElem?' hdr.1 hm'
        rw [alloc.vec.Vec.index_slice_index,vec_idx d hrd',ok.injEq] at definitionAt
        subst defn
        rw [alloc.vec.Vec.index_slice_index,vec_idx i hrm,ok.injEq] at memberAt
        subst decl
        have hmmem := Lemma.Ir.member_mem_label hmem
        rw [root_annotation_eq indexes.roots] at annotated
        obtain ⟨a,annot,hann⟩ := Lemma.Proofs.spec_imp_exists
          (member_ann_rep hin.2.2.1 hin.2.2.2.2.2.1 hDl hmmem.1 d l hd.1 (by rw [hl.1]; exact hmmem.2.symm))
        rw [annotated,ok.injEq] at annot
        subst a
        rw [hmmem.2] at hann
        have hHE : P.HasExpr m.expr :=
          ⟨D,List.mem_of_getElem? hDl,Or.inl ⟨m,hmmem.1,Relation.ReflTransGen.refl⟩⟩
        obtain ⟨okFit,checked,shape⟩ := member_fits_spec hin indexes hd hDl hm'
        rw [fits,ok.injEq] at checked
        subst okFit
        rw [hmmem.2] at shape
        exact ⟨(ready failed).2 hHE hmrep.2.2.2.1 hann,
          checked_paths hin indexes.members hd hHE hmrep.2.2.2.1 hann shape.mp⟩
      apply Tracks.bind (tracks_expression physical width sh (.Member d l) out.len fit out d decl.expr ann allowed.1 allowed.2)
      · intro reason s
        simp [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      intro next wrote
      simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      exact w.tracks_stay next
  | Size d m u =>
    simp only [size_reasons_of,Std.bind_assoc,uncurry]
    apply Tracks.read
    intro ann annotated
    apply Tracks.read
    intro fit fits
    cases S <;> simp only [SpotRep] at hs
    rename_i dl ml ul
    obtain ⟨hd,hm,hu⟩ := hs
    obtain ⟨D,hDl,existsRow⟩ := hS
    obtain ⟨a,annot,hann⟩ := Lemma.Proofs.spec_imp_exists (size_evidence hin d m u dl ml ul hd hm hu D hDl)
    rw [annotated,ok.injEq] at annot
    subst a
    have allowed : ∀ (rd : ir.program.Definition) (rt : ir.program.Table) (row : ir.program.UnitRow),
        rp.definitions.val[d.val]? = some rd → rt ∈ rd.tables.val → rt.measure = m → row ∈ rt.rows.val → row.name = u →
        w.Allows rp ra row.size ann ∧ CheckedPaths sh.members rp ra d row.size ann fit := by
      intro rd rt row found tableMem sameMeasure rowMem sameName
      obtain ⟨rd',hrd,hdr⟩ := forall₂_getElem?' hin.1.1 hDl
      rw [hd.1,hrd,Option.some.injEq] at found
      subst rd'
      obtain ⟨tb,htb,hrep⟩ := forall₂_mem_left hdr.2.2 tableMem
      obtain ⟨rw',hrmem,hrow⟩ := forall₂_mem_left hrep.2 rowMem
      have inside := hasExpr_row (List.mem_of_getElem? hDl) htb hrmem
      obtain ⟨okFit,checked,shape⟩ := Lemma.Proofs.spec_imp_exists
        (sizes_fit_spec hin d m u dl ml ul hd hm hu D hDl indexes)
      rw [fits,ok.injEq] at checked
      subst okFit
      have mt : tb.measure = ml := by rw [← hrep.1.1,sameMeasure,hm.1]
      have nm : rw'.name = ul := by rw [← hrow.1.1,sameName,hu.1]
      exact ⟨(ready failed).2 inside hrow.2 (hann existsRow),
        checked_paths hin indexes.members hd inside hrow.2 (hann existsRow)
          (fun yes => shape.mp yes tb htb mt rw' hrmem nm)⟩
    apply Tracks.bind (tracks_tables physical width sh (.Size d m u) out.len out d m u ann fit 0#usize allowed)
    · intro reason s
      simp [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    intro next wrote
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    exact w.tracks_stay next

theorem tracks_scope (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits) (sh : plan.Shared)
    (spot : plan.reports.Spot) (out : ReportsVec)
    {P : Program} {A : Annotations} {S : Spot}
    (hin : PlanInputs rp ra P A) (indexes : ReportIndexes rp ra P A sh)
    (hs : SpotRep spot S) (hS : InProg P S) (ready : w.Covers rp ra P A)
    (skip : ∃ b, DiscoveryWriter.Checks (fun inst state => plan.holds inst state rp ra sh spot .Scope) b ∧
      (Accepted P A → b = true)) :
    w.Tracks out (plan.reasons.scope_reasons directReports rp ra sh spot out ())
      (fun s => plan.reasons.scope_reasons (plan.reports.ReportBuffer.Blanket w.host)
        rp ra sh spot out s) := by
  unfold plan.reasons.scope_reasons
  obtain ⟨holds,checked,acceptedScope⟩ := skip
  apply Tracks.check checked
  · typing_stop
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases holds
  · apply tracks_failures physical width sh spot out hin indexes hs hS ready
    intro accepted
    cases acceptedScope accepted
  · exact w.tracks_stay out

end Lemma.Link.SC.Writer
