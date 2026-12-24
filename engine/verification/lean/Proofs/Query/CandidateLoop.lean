module
public import Proofs.Query.CandidatePossible

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions.WideRows

open Lemma.eval query.conditions PlanRoom

variable {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {es : List Entry} {π : Place} {field : Nat × Bool}
  {M : Type} {m : Machine} {live : M → List Event → Prop}
  {target : Usize} {free seeds : Slice Bool} {ids : Slice Usize}
  {frame : cells.FrameBuffer M} {outer : plan.premises.TableBuffer M Indices}
  {word : plan.premises.TableBuffer M Usize} {bits : plan.premises.TableBuffer M Bool}
  {put : plan.typing.Slot M Usize}

def CandidateRuns (frame : cells.FrameBuffer M) (outer : plan.premises.TableBuffer M Indices)
    (word : plan.premises.TableBuffer M Usize) (bits : plan.premises.TableBuffer M Bool)
    (put : plan.typing.Slot M Usize) (m : Machine) (live : M → List Event → Prop)
    (ctx : context.Ctx) (h : heap.Heap) (candidate : Candidate)
    (c : Ctx) (es : List Entry) (π : Place) (field : Nat × Bool) :=
  ∀ {i : Usize} {g : Place} {s : M} {prior : List Event},
    (es.map Entry.place)[i.val]? = some g → live s prior → Passed m prior →
    Candidate.possible frame outer word bits put candidate ctx h i s ⦃ r =>
      Verdict m live prior h (possible c π field g) r ⦄

/-- Each row can reject the candidate. A short circuit keeps the history
    through the first rejecting row and issues no further requests. -/
theorem retain_loop {state : M} {prior : List Event} {i : Usize} {keep : Bool}
    {gs : List Place} {goal : Prop}
    (calls : CandidateRuns frame outer word bits put m live ctx h
      ⟨memo,seeds,free,target⟩ c es π field)
    (remaining : Row (es.map Entry.place) (ids.val.drop i.val) gs)
    (invariant : goal ↔ keep = true ∧ ∀ g ∈ gs, possible c π field g)
    (active : live state prior) (paid : Passed m prior) :
    retain_label_loop frame outer word bits put ctx.program ctx.annotations ctx.tables
      ctx.request h memo ids seeds state free target keep i ⦃ r =>
        Verdict m live prior h goal r ⦄ := by
  unfold retain_label_loop
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases yes : keep = true
  case neg =>
    simp only [retain_label_loop.body,Bool.eq_false_iff.mpr yes,Bool.false_eq_true,↓reduceIte,bind_ok,spec_ok]
    exact Verdict.finish active paid (by simpa [yes] using invariant.symm)
  simp only [retain_label_loop.body,yes,↓reduceIte]
  by_cases lt : i.val < ids.val.length
  case neg =>
    have done : ¬ i < ids.len := by simpa using lt
    have empty := remaining.length_eq
    have nil : gs = [] := List.length_eq_zero_iff.mp (by rw [← empty,List.length_drop]; omega)
    simp only [done,↓reduceIte,bind_ok,spec_ok]
    exact Verdict.finish active paid (by simpa [nil,yes] using invariant.symm)
  have more : i < ids.len := by simpa using lt
  have cap := ids.property
  obtain ⟨j,add,inc⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have succ : j.val = i.val + 1 := by scalar_tac
  rw [List.drop_eq_getElem_cons lt] at remaining
  cases remaining with
  | cons pick tail =>
    obtain ⟨⟨r,h1,s⟩,call,eq,writes,space,res⟩ := spec_imp_exists (calls pick active paid)
    dsimp only at eq res
    subst h1
    simp only [more,↓reduceIte,slice_index_ok (List.getElem?_eq_getElem lt),call,uncurry,
      bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    rcases res with ⟨here,pass,out,rfl,answer⟩ | ⟨rfl,denied⟩
    · simp only [bind_ok,add]
      refine Verdict.prepend space ?_
      rw [← succ] at tail
      exact retain_loop (goal := goal) (keep := out) calls tail
        (by rw [invariant,answer]; simp [yes]) here pass
    · simp only [bind_ok,WorldId.from_err,spec_ok]
      exact ⟨rfl,_,space,.inr ⟨rfl,denied⟩⟩
termination_by ids.val.length - i.val
decreasing_by omega

theorem retain_start {guards : List Place} {state : M} {prior : List Event} {keep : Bool}
    (calls : CandidateRuns frame outer word bits put m live ctx h
      ⟨memo,seeds,free,target⟩ c es π field)
    (mapped : Row (es.map Entry.place) ids.val guards)
    (answer : keep = true ↔ possible c π field π)
    (active : live state prior) (paid : Passed m prior) :
    retain_label_loop frame outer word bits put ctx.program ctx.annotations ctx.tables
      ctx.request h memo ids seeds state free target keep 0#usize ⦃ r =>
        Verdict m live prior h (LabelPass c c.ann π {g | g ∈ guards} field) r ⦄ := by
  refine retain_loop calls (gs := guards) (by simpa using mapped) ?_ active paid
  rw [answer]
  change (∀ g ∈ insert π {g | g ∈ guards}, possible c π field g) ↔ _
  simp

end Lemma.Ir.Execution.Conditions.WideRows
