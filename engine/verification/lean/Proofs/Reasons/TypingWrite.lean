module
public import Proofs.Reasons.ScopeWriter
public import Proofs.Reasons.TypingMerge

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

variable {M : Type} {w : Writer M}

/-- A mutable flag update runs on the same host state and consumes no grant.
The result still carries the exact new flags. -/
theorem follows_merge (w : Writer M) {out v : ReportsVec}
    (slots : v.val.map occupiedReport = out.val.map occupiedReport) :
    w.Follows out v (fun state => ok (.Ok v,state)) := by
  exact w.noWrite slots

theorem Tracks.after_merge {out v : ReportsVec} {direct : Emission Unit} {run : M → Emission M}
    (slots : v.val.map occupiedReport = out.val.map occupiedReport)
    (tail : w.Tracks v direct run) : w.Tracks out direct run := by
  intro result call
  obtain ⟨final,eq,rest⟩ := tail result call
  refine ⟨final,eq,(w.follows_merge slots).thenRun rest ?_ ?_⟩
  · intro s next merge
    simp at merge
    rw [merge]
  · intro s next reason merge
    simp at merge

theorem tracks_size_path (width : w.machine.bits = Usize.numBits) (out : ReportsVec)
    (start : Usize) (spot : plan.reports.Spot) (path : alloc.vec.Vec Usize) (secondary : Bool) :
    w.Tracks out (plan.typing_reasons.add_path directReports ((),out) start spot path secondary)
      (fun state => plan.typing_reasons.add_path (plan.reports.ReportBuffer.Blanket w.host)
        (state,out) start spot path secondary) := by
  have scan : ∃ after found,
      plan.typing_reasons.add_path_loop path secondary out false start = ok (after,found) ∧
        after.val.map occupiedReport = out.val.map occupiedReport := by
    by_cases h : start.val ≤ out.val.length
    · obtain ⟨⟨v,b⟩,call,slots,_⟩ := merge_storage out start path secondary h
      exact ⟨v,b,call,slots⟩
    · have ge : ¬ start < out.len := fun lt => h (Nat.le_of_lt ((vec_len_lt out start).mp lt))
      refine ⟨out,false,?_,rfl⟩
      unfold plan.typing_reasons.add_path_loop
      rw [loop.eq_def]
      simp only [plan.typing_reasons.add_path_loop.body,Bool.false_eq_true,ge,ite_false,bind_ok]
  obtain ⟨v,b,call,slots⟩ := scan
  apply Tracks.after_merge slots
  cases b <;> simp only [plan.typing_reasons.add_path,call,uncurry,bind_ok,
    Bool.false_eq_true,↓reduceIte,plan.typing_reasons.report]
  · exact tracks_flat width v ⟨spot,.Typing,.SizeNoType path,secondary⟩ rfl
  · exact w.tracks_stay v

end Lemma.Link.SC.Writer
