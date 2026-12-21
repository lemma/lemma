module
public import Proofs.Plan.ScopeShape
public import Proofs.Reasons.RankingDelivery
import Proofs.RankParts
public import Proofs.Reasons.RankWrite

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

open plan.ranking_reasons Lemma.Proofs

variable {M : Type} {w : Writer M} {rp : ir.program.Program} {ra : ir.annotations.Annotations}

private theorem found_more (inst : plan.reports.ReportBuffer M)
    (spot : plan.reports.Spot) (found : Slice plan.ranking_reasons.Found) (out : ReportsVec) (state : M)
    (i j : Usize) (more : i < Slice.len found) (inc : i + 1#usize = ok j)
    (f : plan.ranking_reasons.Found) (hit : found.val[i.val]? = some f) :
    push_found_loop inst spot found out state i = (do
      let (result,next) ← owned inst out f.path (fun p => ⟨spot,.Ranking,.Rank p,f.secondary⟩) state
      match result with
      | .Err reason => ok (.Err reason,next)
      | .Ok v => push_found_loop inst spot found v next j) := by
  conv_lhs => unfold push_found_loop; rw [loop.eq_def]
  simp only [push_found_loop.body,more,ite_true,slice_at i hit,bind_ok,owned,
    Std.bind_assoc,uncurry]
  apply congrArg (Std.bind _)
  funext pair
  rcases pair with ⟨result,s⟩
  cases result with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok copy =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,flat,Std.bind_assoc]
    apply congrArg (Std.bind _)
    funext value
    rcases value with ⟨res,s',v⟩
    cases res with
    | Err => simp [uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok => simp only [bind_ok,uncurry,inc]; rfl

theorem tracks_found (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits) (spot : plan.reports.Spot) (found : Slice plan.ranking_reasons.Found)
    (out : ReportsVec) (i : Usize) :
    w.Tracks out (push_found_loop directReports spot found out () i)
      (fun state => push_found_loop (plan.reports.ReportBuffer.Blanket w.host) spot found out state i) := by
  by_cases more : i < Slice.len found
  · have lt := (slice_len_lt found i).mp more
    obtain ⟨j,inc,step⟩ := HeapSpec.usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have hit := List.getElem?_eq_getElem lt
    rw [found_more _ _ _ _ _ _ _ more inc _ hit]
    conv => arg -1; ext state; rw [found_more _ _ _ _ _ _ _ more inc _ hit]
    apply Tracks.bind (tracks_owned physical width out found.val[i.val].path
      (fun p => ⟨spot,.Ranking,.Rank p,found.val[i.val].secondary⟩) rfl)
    · intros; rfl
    intro next written
    exact tracks_found physical width spot found next j
  · unfold push_found_loop
    rw [loop.eq_def]
    conv => arg -1; ext state; rw [loop.eq_def]
    simp only [push_found_loop.body,more,ite_false,bind_ok]
    exact w.tracks_stay out
termination_by Usize.max - i.val
decreasing_by scalar_tac

private def emit_unit (inst : plan.reports.ReportBuffer M)
    (spot : plan.reports.Spot) (found : Slice plan.ranking_reasons.Found)
    (out : ReportsVec) (state : M) :
    Emission M :=
    (do
      let (r,next,v) ← inst.report state out ⟨spot,.Ranking,.UnitRank,false⟩
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => push_found inst spot found v next
      | .Break residual =>
        let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          ReportsVec (core.convert.FromSame eval.storage.Stop) residual
        ok (error,next))

private theorem unit_then (inst : plan.reports.ReportBuffer M)
    (spot : plan.reports.Spot) (found : Slice plan.ranking_reasons.Found)
    (out : ReportsVec) (state : M) :
    emit_unit inst spot found out state = (do
      let (result,next) ← flat inst out ⟨spot,.Ranking,.UnitRank,false⟩ state
      match result with
      | .Err reason => ok (.Err reason,next)
      | .Ok v => push_found inst spot found v next) := by
  simp only [emit_unit,flat,Std.bind_assoc]
  apply congrArg (Std.bind _)
  funext x
  rcases x with ⟨r,s,v⟩
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

theorem tracks_ranking (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits) (sh : plan.Shared)
    (spot : plan.reports.Spot) (out : ReportsVec) {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (indexes : ReportIndexes rp ra P A sh) (hAll : AnnRepAll ra A)
    {S : Spot} (hs : SpotRep spot S) (hS : InProg P S) (ready : w.Covers rp ra P A) :
    w.Tracks out (plan.reasons.ranking_reasons directReports rp ra sh spot out ())
      (plan.reasons.ranking_reasons (plan.reports.ReportBuffer.Blanket w.host) rp ra sh spot out) := by
  unfold plan.reasons.ranking_reasons
  cases spot with
  | Program | Definition _ | Measure _ => exact w.tracks_stay out
  | Member d l =>
    cases S <;> simp only [SpotRep] at hs
    rename_i dl ll
    obtain ⟨hd,hl⟩ := hs
    obtain ⟨D,hD,_⟩ := hS
    obtain ⟨rd,defAt,hdr⟩ := forall₂_getElem?' hin.1.1 hD
    rw [← hd.1] at defAt
    obtain ⟨member,call,lookup⟩ := spec_imp_exists (scopeA_find_member hdr l)
    simp only [member_reasons,declaration_lookup_eq indexes.members d l defAt,call,bind_ok]
    cases member with
    | none => exact w.tracks_stay out
    | some mi =>
      obtain ⟨m,hm,hit⟩ := lookup
      rw [hl.1] at hit
      obtain ⟨rm,hrm,rep⟩ := forall₂_getElem?' hdr.1 hm
      obtain ⟨mem,label⟩ := Lemma.Ir.member_mem_label hit
      obtain ⟨ann,atAnn,hann⟩ := spec_imp_exists (Lemma.Link.member_ann_rep hin.2.2.1
        hD mem d l hd.1 (by rw [hl.1]; exact label.symm))
      rw [label] at hann
      obtain ⟨fit,checked,fits⟩ := member_fits_spec hin indexes hd hD hm
      rw [label] at fits
      simp only [root_annotation_eq indexes.roots,atAnn,vecIndexOk _ _ defAt,vecIndexOk _ _ hrm,checked,bind_ok]
      cases fit
      · exact w.tracks_stay out
      · have size := annSize_ref_lt hin.2.2.2.2.2.2 hin.2.2.2.1 hann
        have eq := ty_annSize_eq _ (A.member dl ll) le_rfl
        simp only [ite_true]
        apply Tracks.rankDiscovery physical width hin ready hAll indexes.members indexes.roots hd rep.2.2.2
          hann (fits.mp rfl) (by omega)
        · intro accepted
          rw [← label]
          exact (accepted.hranked _ _ hD).1 _ (Definition.mem_roots.mpr (.inl ⟨m,mem,rfl⟩))
        · typing_stop
        intro found failed small fs rep ranked
        simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
        exact tracks_found physical width _ _ _ _
  | Size d m u =>
    cases S <;> simp only [SpotRep] at hs
    rename_i dl ml ul
    obtain ⟨hd,hm,hu⟩ := hs
    obtain ⟨D,hD,occurs⟩ := hS
    obtain ⟨rd,defAt,hdr⟩ := forall₂_getElem?' hin.1.1 hD
    rw [← hd.1] at defAt
    obtain ⟨rows,pairs⟩ := rows_of_definition hin.2.2.2.2.1 hD hdr ml ul
    have scan := next_row_spec defAt hdr hm.1 hu.1
    obtain ⟨ann,atAnn,evidence⟩ := spec_imp_exists (SC.size_evidence hin d m u _ _ _ hd hm hu D hD)
    have annotation := evidence occurs
    obtain ⟨paths,checked,fit⟩ := spec_imp_exists (SC.sizes_fit_spec hin d m u _ _ _ hd hm hu D hD indexes)
    simp only [size_reasons_of,uncurry,atAnn,checked,bind_ok,rank_rows]
    apply tracks_rank_rows physical width hin ready hAll indexes.members indexes.roots hd hD scan annotation pairs
      fit.mp _ _ (alloc.vec.Vec.new _) false (0#usize,0#usize) 0 (RowCursorAt.start ..) [] rfl RankRows.start
    · typing_stop
    rintro ⟨found,any⟩
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    cases any
    · exact tracks_found physical width _ _ _ _
    · apply Tracks.read
      intro rank ranked
      apply Tracks.read
      intro bound bounded
      by_cases fail : rank >= bound
      · simp only [fail,ite_true]
        change w.Tracks out (emit_unit directReports (.Size d m u) found.deref out ())
          (emit_unit (plan.reports.ReportBuffer.Blanket w.host) (.Size d m u) found.deref out)
        rw [unit_then]
        conv => arg -1; ext state; rw [unit_then]
        apply Tracks.bind (tracks_flat width out ⟨.Size d m u,.Ranking,.UnitRank,false⟩ rfl)
        · intros; rfl
        intro next written
        exact tracks_found physical width _ _ _ _
      · simp only [fail,ite_false]
        exact tracks_found physical width _ _ _ _

end Lemma.Link.SC.Writer
