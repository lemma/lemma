module
public import Proofs.Reasons.ScopeBinderWrite

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

variable {M : Type} {w : Writer M}

theorem tracks_position (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits)
    (members : eval.table.KeyTable) (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (d expr : Usize) (fit : Bool) (spot : plan.reports.Spot) (start : Usize)
    (pos : plan.scope_reasons.AnnPos) (out : ReportsVec)
    (invalid : w.invalid) (short : pos.path.val.length < nodeLimit)
    (root : fit = true → ScopeRoot members rp d expr pos) :
    w.Tracks out (plan.scope_reasons.position_reasons directReports members rp ra
        (d,expr,fit) (spot,start) pos ((),out))
      (fun s => plan.scope_reasons.position_reasons (plan.reports.ReportBuffer.Blanket w.host)
        members rp ra (d,expr,fit) (spot,start) pos (s,out)) := by
  unfold plan.scope_reasons.position_reasons
  dsimp only
  apply Tracks.read
  intro node read
  apply Tracks.read
  intro misfit check
  apply Tracks.bind (tracks_add physical width out spot start misfit .AnnotationShape pos.path)
  · intro reason s
    simp [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  intro one first
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  apply Tracks.read
  intro unknown detect
  apply Tracks.bind (tracks_add physical width one spot start unknown .UnknownDefinition pos.path)
  · intro reason s
    simp [uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  intro two second
  simp only [uncurry,bind_ok]
  cases fit
  · exact tracks_stay w two
  simp only [ite_true]
  apply Tracks.scope_at width invalid members rp d expr pos.path.deref (by rwa [Lemma.Proofs.deref_val]) (root rfl)
  · typing_stop
  intro scope valid
  simp only [uncurry,bind_ok]
  cases scope with
  | none => exact tracks_stay w two
  | some scope =>
    obtain ⟨ra0,P,A,Γ,x,index,env,rep,fitParts⟩ := valid scope rfl
    simp only [alloc.vec.Vec.index_slice_index,HeapSpec.vec_index_usize_eq_ok_iff] at read
    obtain ⟨unresolved,checked,_⟩ := unresolved_name_spec index env rep read fitParts
    apply Tracks.check checked
    · typing_stop
    simp only [uncurry,bind_ok]
    apply Tracks.bind (tracks_add physical width two spot start unresolved .UnresolvedName pos.path)
    · intro reason s
      simp [uncurry,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    intro three third
    simp only [uncurry,bind_ok]
    apply Tracks.read
    intro duplicate duplicates
    apply Tracks.bind (tracks_add physical width three spot start duplicate .DuplicateArgument pos.path)
    · intro reason s
      simp [uncurry,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    intro four fourth
    simp only [uncurry,bind_ok]
    apply Tracks.read
    intro ungiven given
    apply Tracks.bind (tracks_add physical width four spot start ungiven .ArgumentNotGiven pos.path)
    · intro reason s
      simp [uncurry,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    intro five fifth
    simp only [uncurry,bind_ok]
    exact tracks_stay w five

end Lemma.Link.SC.Writer
