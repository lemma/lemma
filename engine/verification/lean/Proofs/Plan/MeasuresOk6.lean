module
public import Proofs.Plan.MeasuresDimReach
public import Proofs.Plan.MeasureBuffers

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir SC.DiscoveryWriter

/-- A cursor-only transition has no effect on the allocation history. -/
theorem sameChecks {α : Type} {first rest : ReadCall α} {x : α}
    (tail : LocalRead rest x)
    (step : ∀ {M : Type} (inst : plan.reports.ReportBuffer M) (state : M),
      first inst state = rest inst state) : LocalRead first x := by
  have eq : @first = @rest := by
    funext M inst state
    exact step inst state
  rw [eq]
  exact tail

theorem reach_loop {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (bound : P.measures.length ≤ nodeLimit) (m : Usize) (complete : Bool)
    (seen : alloc.vec.Vec Usize) (cycle : Bool) (i j : Usize)
    (hist : WalkPrefix P m seen.val cycle i.val j.val) :
    ∃ ids flag, LocalRead (fun inst state =>
      plan.measures.reachable_measures_loop inst.MeasureBufferInst state rp m complete seen cycle i j)
      (ids,flag) ∧ MeasureWalk P m complete ids.val flag := by
  by_cases more : i.val < seen.val.length ∧ (complete = true ∨ cycle = false)
  · have length : i < seen.len := by have := more.1; scalar_tac
    have active {α : Type} (yes no : α) : (if complete then yes else if cycle then no else yes) = yes := by
      rcases more.2 with done | clear
      · simp [done]
      · simp [clear]
    let x := seen.val[i.val]
    have atIndex : seen.val[i.val]? = some x := List.getElem?_eq_getElem more.1
    have get := Lemma.Link.vec_at i atIndex (v := seen)
    obtain ⟨count,read,hc⟩ := spec_imp_exists (factor_count_spec h x)
    by_cases next : j < count
    · have lt : j.val < fcount P x.val := by scalar_tac
      obtain ⟨f,load,fs,t,decl,mem,equiv⟩ := spec_imp_exists (factor_measure_spec h x j lt)
      obtain ⟨k,inc,eq⟩ := spec_imp_exists (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
      have succ : k.val = j.val + 1 := by rw [eq]; simp
      by_cases back : f = m
      · have mark : WalkPrefix P m seen.val true i.val k.val := by
          rw [succ]
          exact hist.factor (f := f) atIndex decl mem equiv.1 (.inl rfl) (fun _ => back.symm ▸ hist.start) (by simp [back])
        obtain ⟨ids,flag,tail,walk⟩ := reach_loop h bound m complete seen true i k mark
        refine ⟨ids,flag,sameChecks tail ?_,walk⟩
        intro M inst state
        unfold plan.measures.reachable_measures_loop
        rw [loop.eq_def]
        simp only [active,plan.measures.reachable_measures_loop.body,length,↓reduceIte,bind_ok,get,read,next,load,back,inc]
      have size := meas_len h
      by_cases valid : f < rp.measures.len
      · have inside : f.val < P.measures.length := by scalar_tac
        obtain ⟨b,search,found⟩ := spec_imp_exists (Lemma.Link.Tt_contains_slice seen.deref f)
        cases b with
        | true =>
          have haveF : f ∈ seen.val := by simpa using found.mp rfl
          have mark : WalkPrefix P m seen.val cycle i.val k.val := by
            rw [succ]
            exact hist.factor (f := f) atIndex decl mem equiv.1 (.inl rfl) (fun _ => haveF) (by simp [back])
          obtain ⟨ids,flag,tail,walk⟩ := reach_loop h bound m complete seen cycle i k mark
          refine ⟨ids,flag,sameChecks tail ?_,walk⟩
          intro M inst state
          unfold plan.measures.reachable_measures_loop
          rw [loop.eq_def]
          simp only [active,plan.measures.reachable_measures_loop.body,length,↓reduceIte,bind_ok,get,read,next,load,back,valid,search,inc]
        | false =>
          have fresh : f ∉ seen.val := fun seenF => Bool.false_ne_true
            (found.mpr (by simpa using seenF))
          obtain ⟨out,push,contents⟩ := Checks.word seen f
            (lt_of_lt_of_le (hist.distinct.extra inside fresh) bound)
          have mark : WalkPrefix P m out.val cycle i.val k.val := by
            rw [succ]
            exact hist.factor (f := f) atIndex decl mem equiv.1 (.inr ⟨contents,fresh,inside⟩) (by simp [contents]) (by simp [back])
          obtain ⟨ids,flag,tail,walk⟩ := reach_loop h bound m complete out cycle i k mark
          refine ⟨ids,flag,push.thenCall tail ?_ ?_,walk⟩
          · intro M inst state mid call
            unfold plan.measures.reachable_measures_loop
            rw [loop.eq_def]
            simp only [active,plan.measures.reachable_measures_loop.body,length,↓reduceIte,bind_ok,get,read,next,load,
              back,valid,search,Bool.false_eq_true,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,inc]
          · intro M inst state reason mid call
            unfold plan.measures.reachable_measures_loop
            rw [loop.eq_def]
            simp only [active,plan.measures.reachable_measures_loop.body,length,↓reduceIte,bind_ok,get,read,next,load,
              back,valid,search,Bool.false_eq_true,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
            simp
      · have outside : ¬ f.val < P.measures.length := by scalar_tac
        have mark : WalkPrefix P m seen.val cycle i.val k.val := by
          rw [succ]
          exact hist.factor (f := f) atIndex decl mem equiv.1 (.inl rfl) (by simp [outside]) (by simp [back])
        obtain ⟨ids,flag,tail,walk⟩ := reach_loop h bound m complete seen cycle i k mark
        refine ⟨ids,flag,sameChecks tail ?_,walk⟩
        intro M inst state
        unfold plan.measures.reachable_measures_loop
        rw [loop.eq_def]
        simp only [active,plan.measures.reachable_measures_loop.body,length,↓reduceIte,bind_ok,get,read,next,load,back,valid,inc]
    · have countBound := nd_len hist.distinct.1 hist.distinct.2
      have first := more.1
      obtain ⟨k,inc,eq⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize)
        (by have := nodeLimit_room.1; scalar_tac))
      have succ : k.val = i.val + 1 := by rw [eq]; simp
      have mark : WalkPrefix P m seen.val cycle k.val (0#usize).val := by
        rw [succ]
        exact hist.advance atIndex (by scalar_tac)
      obtain ⟨ids,flag,tail,walk⟩ := reach_loop h bound m complete seen cycle k 0#usize mark
      refine ⟨ids,flag,sameChecks tail ?_,walk⟩
      intro M inst state
      unfold plan.measures.reachable_measures_loop
      rw [loop.eq_def]
      simp only [active,plan.measures.reachable_measures_loop.body,length,↓reduceIte,bind_ok,get,read,next,inc]
  · refine ⟨seen,cycle,Checks.constant _ ?_,hist.finish (by intro yes; by_contra! no; exact more ⟨no,yes⟩)⟩
    intro M inst state
    unfold plan.measures.reachable_measures_loop
    rw [loop.eq_def]
    by_cases length : i < seen.len
    · have inactive : ¬(complete = true ∨ cycle = false) := fun yes => more ⟨by scalar_tac,yes⟩
      simp only [not_or,Bool.not_eq_true,Bool.not_eq_false] at inactive
      simp [plan.measures.reachable_measures_loop.body,length,inactive.1,inactive.2]
    · simp [plan.measures.reachable_measures_loop.body,length]
termination_by (P.measures.length - i.val, Usize.max - j.val)
decreasing_by all_goals first | apply Prod.Lex.right; scalar_tac | apply Prod.Lex.left; omega

theorem reachable_spec {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hp : DimRoom P.measures.length) (hn : P.measures.length < nameLimit)
    (m : Usize) (valid : m.val < P.measures.length) (complete : Bool) :
    ∃ ids flag, LocalRead (fun inst state =>
      plan.measures.reachable_measures inst.MeasureBufferInst state rp m complete)
      (ids,flag) ∧ MeasureWalk P m complete ids.val flag := by
  have bound := hp.queue hn
  obtain ⟨seen,push,contents⟩ := Checks.word (alloc.vec.Vec.new _) m (by simp; omega)
  have init : WalkPrefix P m seen.val false (0#usize).val (0#usize).val := by
    rw [contents]
    exact WalkPrefix.initial valid
  obtain ⟨ids,flag,tail,walk⟩ := reach_loop h bound m complete seen false 0#usize 0#usize init
  refine ⟨ids,flag,push.thenCall tail ?_ ?_,walk⟩
  · intro M inst state mid call
    simp [plan.measures.reachable_measures,call,core.result.Result.Insts.CoreOpsTry.branch]
  · intro M inst state reason mid call
    simp [plan.measures.reachable_measures,call,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

end Lemma.Link.Meas
