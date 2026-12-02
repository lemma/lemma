module
public import Proofs.Steps.StepRaise
public import Proofs.Steps.StepKit

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem s1_bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : Std.bind x f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k =>
    exfalso
    cases i with
    | fail e =>
      have hk : k = PEmpty.elim := funext (fun x => nomatch x)
      subst hk
      rw [← Result.fail_eq_vis] at h
      simp at h
  | div =>
    exfalso
    have h' : Std.bind (Result.div : Result α) f = ok y := h
    rw [Std.bind_div] at h'
    simp at h'

theorem s1_gets_ext {M M' : Memo} (hext : ∀ x v, M x = some v → M' x = some v) :
    ∀ {ps : List Place} {os : List Outcome}, Gets M ps os → Gets M' ps os
  | _, _, .nil => .nil
  | _, _, .cons hm hr => .cons (hext _ _ hm) (s1_gets_ext hext hr)

theorem s1_mapM_all : ∀ {os : List Outcome} {xs : List Value},
    os.mapM Outcome.value? = some xs → os.all Outcome.IsVal = true
  | [], _, _ => rfl
  | o :: os, xs, h => by
    cases o with
    | val v =>
      simp only [List.mapM_cons, Outcome.value?] at h
      cases hh : os.mapM Outcome.value? with
      | none => simp [hh] at h
      | some ys => simpa [Outcome.IsVal] using s1_mapM_all hh
    | violation S hS => simp [List.mapM_cons, Outcome.value?] at h

/-- What a rule does after it has read its places: gather, `strict`, and the rest of the rule. -/
def S1Phase (memo : eval.outcome.Memo) (reads : alloc.vec.Vec eval.outcome.Place)
    (heap : eval.heap.Heap)
    (finish : alloc.vec.Vec Usize → Result (Option eval.outcome.Outcome × eval.heap.Heap)) :
    Result (eval.outcome.Stepped × eval.heap.Heap) := do
  let g ← eval.reads.gather memo (alloc.vec.Vec.deref reads)
  match g with
  | .Got os =>
    let s2 ← eval.outcomes.strict heap (alloc.vec.Vec.deref os)
    match s2 with
    | .Values vs =>
      let (out, heap1) ← finish vs
      match out with
      | none => fail Error.panic
      | some o => ok (.Done reads o, heap1)
    | .Violation o => ok (.Done reads o, heap)
  | .Need p => ok (.Need p, heap)

/-- A rule that reads places, gathers their outcomes, applies a strict operator and finishes. -/
theorem s1_stepAt_phase {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (henv : StepEnv ctx heap c L memo es)
    (reads : alloc.vec.Vec eval.outcome.Place) {ps' : List Place}
    (hps : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap.cells.val) reads.val ps')
    (f : List Value → Option Outcome)
    (finish : alloc.vec.Vec Usize → Result (Option eval.outcome.Outcome × eval.heap.Heap))
    (hexec : eval.steps.step ctx heap memo place = S1Phase memo reads heap finish)
    (hfin : ∀ (vs : alloc.vec.Vec Usize) (xs : List Value),
      List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap.cells.val) (ids vs) xs →
      (∀ o heap', finish vs = ok (some o, heap') →
        HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap'.cells.val ∧
        heap'.cells.val.length ≤ heap.cells.val.length + 16 ∧ CellsSmall heap' ∧
        ∃ o', f xs = some o' ∧ OutcomeRep ctx.program.exprs.nodes.val heap'.cells.val o o') ∧
      (∀ o', f xs = some o' → ∃ o heap', finish vs = ok (some o, heap') ∧
        OutcomeRep ctx.program.exprs.nodes.val heap'.cells.val o o'))
    (hrule : ∀ M os o, Gets M ps' os → strict os f = some o → Step c M π ps' o)
    (hinv : ∀ M rs' o', Step c M π rs' o' →
      ∃ os, rs' = ps' ∧ Gets M ps' os ∧ strict os f = some o') :
    S1Body ctx heap c memo es place π := by
  obtain ⟨hwf, hwe, hm⟩ := s1_step_env_parts henv.core
  have hgat := helper_gather ctx heap c L memo es (alloc.vec.Vec.deref reads) ps' henv.core
    (by simpa [s1_deref_val] using hps)
  obtain ⟨hg1, hg2, hg3, ⟨r, hr⟩, hg5⟩ := hgat
  unfold S1Body
  simp only [hexec]
  cases r with
  | Need q =>
    have hex : S1Phase memo reads heap finish = ok (.Need q, heap) := by
      unfold S1Phase; rw [hr]; simp only [bind_ok]
    refine ⟨?_, ?_⟩
    · intro s heap' h
      rw [hex] at h
      have h' := s1_ok_inj h
      injection h' with h1 h2
      subst h1 h2
      exact ⟨List.prefix_refl _, hwf, s1_env_small henv, hg5 q hr, by omega⟩
    · intro M' rs' o' hext hs _
      obtain ⟨os'', hrs, hg'', hsr⟩ := hinv M' rs' o' hs
      subst hrs
      refine ⟨fun hc => ?_, fun _ => ?_⟩
      · obtain ⟨osx, hgx⟩ := s1_gets_of_mem hc
        obtain ⟨os, hos, _⟩ := hg2 osx hgx
        rw [hr] at hos
        cases Result.ok_injective hos
      · obtain ⟨πq, hπq⟩ := hg5 q hr
        obtain ⟨pre, post, hps_eq, hM, hpre⟩ := hg3 q hr πq hπq
        exact ⟨q, heap, πq, by rw [hex], hπq, pre, post, hps_eq, hM, hpre⟩
  | Got os =>
    obtain ⟨os', hosrep, hgets⟩ := hg1 os hr
    have penv : PureEnv ctx heap c :=
      ⟨henv.1.1, henv.2.1.1, hwf, henv.2.2.2.1, henv.2.2.2.2.2.2.2.1, s1_env_small henv⟩
    obtain ⟨r2, hr2, hr2p⟩ := pure_strict ctx heap c (alloc.vec.Vec.deref os) os' penv
      (by rw [s1_deref_val]; exact hosrep)
    have hcond : ∀ r ∈ ps', Memo.ofEntries es r ≠ none := fun r hr' => s1_gets_mem hgets hr'
    cases r2 with
    | Values vs =>
      obtain ⟨xs, hmap, hvs⟩ := hr2p
      have hall := s1_mapM_all hmap
      have hstrict : strict os' f = f xs := by
        unfold strict; simp [hall, hmap]
      have hf := hfin vs xs hvs
      have hex : S1Phase memo reads heap finish = (do
          let (out, heap1) ← finish vs
          match out with
          | none => fail Error.panic
          | some o => ok (.Done reads o, heap1)) := by
        unfold S1Phase; rw [hr]; simp only [bind_ok, hr2]
      refine ⟨?_, ?_⟩
      · intro s heap' h
        rw [hex] at h
        obtain ⟨⟨out, heap1⟩, hfv, hrest⟩ := s1_bind_ok_inv h
        cases out with
        | none => exact absurd hrest (by simp)
        | some o =>
          have h' := s1_ok_inj hrest
          injection h' with h1 h2
          subst h1 h2
          obtain ⟨hext, hwf1, hgr, hsm, o', hfo, hor⟩ := hf.1 o heap1 hfv
          have hdone : DoneRep ctx.program.exprs.nodes.val heap1.cells.val reads o ps' o' :=
            ⟨Lists.placesMono hext hps, hor⟩
          refine ⟨hext, hwf1, hsm, ⟨_, _, hdone⟩, ?_⟩
          intro rs'' o'' hd
          have e1 := Lists.placesFun hd.1 hdone.1
          have e2 := Lists.outcomeFun hd.2 hdone.2
          subst e1 e2
          exact ⟨hrule _ os' o'' hgets (by rw [hstrict]; exact hfo), by omega⟩
      · intro M' rs' o' hext hs _
        obtain ⟨os'', hrs, hg'', hsr⟩ := hinv M' rs' o' hs
        subst hrs
        have := s1_gets_fun (s1_gets_ext hext hgets) hg''
        subst this
        rw [hstrict] at hsr
        obtain ⟨o, heap1, hfv, hor⟩ := hf.2 o' hsr
        obtain ⟨hext1, _⟩ := hf.1 o heap1 hfv
        refine ⟨fun _ => ⟨reads, o, heap1, ?_, Lists.placesMono hext1 hps, hor⟩,
          fun hn => absurd hcond hn⟩
        rw [hex, hfv]
        simp
    | Violation o1 =>
      obtain ⟨hnall, hneed⟩ := hr2p
      obtain ⟨oo, hoo, hor⟩ : ∃ oo, Outcome.needed os' = some oo ∧
          OutcomeRep ctx.program.exprs.nodes.val heap.cells.val o1 oo := by
        cases hh : Outcome.needed os' <;> simp_all [OptOutcomeRep]
      have hstrict : strict os' f = some oo := by
        unfold strict; simp [hnall, hoo]
      have hex : S1Phase memo reads heap finish = ok (.Done reads o1, heap) := by
        unfold S1Phase; rw [hr]; simp only [bind_ok, hr2]
      have hdone : DoneRep ctx.program.exprs.nodes.val heap.cells.val reads o1 ps' oo := ⟨hps, hor⟩
      refine ⟨?_, ?_⟩
      · intro s heap' h
        rw [hex] at h
        have h' := s1_ok_inj h
        injection h' with h1 h2
        subst h1 h2
        refine ⟨List.prefix_refl _, hwf, s1_env_small henv, ⟨_, _, hdone⟩, ?_⟩
        intro rs'' o'' hd
        have e1 := Lists.placesFun hd.1 hdone.1
        have e2 := Lists.outcomeFun hd.2 hdone.2
        subst e1 e2
        exact ⟨hrule _ os' _ hgets hstrict, by omega⟩
      · intro M' rs' o' hext hs _
        obtain ⟨os'', hrs, hg'', hsr⟩ := hinv M' rs' o' hs
        subst hrs
        have := s1_gets_fun (s1_gets_ext hext hgets) hg''
        subst this
        rw [hstrict] at hsr
        cases Option.some.inj hsr
        exact ⟨fun _ => ⟨reads, o1, heap, hex, hdone⟩, fun hn => absurd hcond hn⟩

end Lemma.Link
