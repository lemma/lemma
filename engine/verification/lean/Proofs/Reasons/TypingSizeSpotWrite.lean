module
public import Proofs.Reasons.TypingSizeWrite

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

open plan.typing_reasons

variable {M : Type} {w : Writer M}

theorem tracks_size_spot_reasons (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits)
    (sh : plan.Shared) (rp : ir.program.Program) (ra : ir.annotations.Annotations) (spot : plan.reports.Spot) (d m u : Usize)
    {dl ml ul : Nat} (hd : NatRep d dl) (hm : NatRep m ml) (hu : NatRep u ul)
    (out : ReportsVec) {P : Program} {A : Annotations} (hin : PlanInputs rp ra P A)
    (indexes : ReportIndexes rp ra P A sh) (ready : w.Covers rp ra P A) :
    w.Tracks out (size_spot_reasons directReports sh rp ra spot (d,m,u) ((),out))
      (fun state => size_spot_reasons (plan.reports.ReportBuffer.Blanket w.host)
        sh rp ra spot (d,m,u) (state,out)) := by
  simp only [size_spot_reasons,uncurry,report,bind_ok]
  by_cases valid : d < rp.definitions.len
  case neg =>
    simp only [valid,ite_false]
    exact w.tracks_stay out
  have found := List.getElem?_eq_getElem ((vec_len_lt _ d).mp valid)
  obtain ⟨D,hD,hdr⟩ := Lemma.Ir.forall₂_getElem? hin.1.1 found
  rw [hd.1] at hD
  have scan : RowsRead rp d (m,u) D ml ul := next_row_spec found hdr hm.1 hu.1
  obtain ⟨b,checked,shape⟩ := Lemma.Proofs.spec_imp_exists (sizes_fit_spec hin d m u dl ml ul hd hm hu D hD indexes)
  simp only [valid,ite_true,checked,bind_ok]
  by_cases fit : b = true
  case neg =>
    simp only [fit]
    repeat' typing_step width
  simp only [fit,ite_true]
  obtain ⟨want,storage,_⟩ := size_ty_checked Decide.dim_proof hin m ml hm
  apply Tracks.check storage
  · typing_stop
  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  repeat' first
    | (apply tracks_mismatch_rows scan hin indexes.members hd hD (shape.mp fit) out _ false
          (0#usize,0#usize) 0 (RowCursorAt.start ..)
       · typing_stop
       intro mismatch
       simp only [uncurry,bind_ok])
    | (apply Tracks.bind (tracks_size_rows physical width scan hin ready indexes.members hd hD (shape.mp fit) _ (0#usize,0#usize) 0 (RowCursorAt.start ..))
       · typing_stop
       intro next wrote
       simp only [uncurry,bind_ok])
    | typing_step width

end Lemma.Link.SC.Writer
