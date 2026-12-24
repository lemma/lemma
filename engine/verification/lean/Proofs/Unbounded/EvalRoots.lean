module
public import Proofs.Machine.RunPlace
public import Proofs.Machine.RunLoop0
public import Proofs.Unbounded.EvalBody

/-! `run_on_stack` and `run_roots`, as `Lemma.Machine.run_on_stack_spec` and
`Lemma.Machine.run_roots_spec` have them, with the stop for the indices said of what the run holds
(`Found`). The proofs are those of the two lemmas over `run_place_body_found`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Unbounded

open Lemma.Link Lemma.Link.Lists Lemma.Ir Lemma.Machine

theorem run_on_stack_found (named : NamedModel) {ctx : eval.context.Ctx} {c : Ctx}
    {E es0 : List Entry} {π0 : Place} {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
    {root : eval.outcome.Place} (hdet : Determinism c) (hE : IsAnswer c E)
    (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E)
    (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    {rates : RunRates} (valid : rates.Valid c E) {W : Nat} (hW : WorkFor c E W)
    (trail : eval.machine.Trail) (hkey : trail.key.val = c.prog.maxKey)
    (hbud : heap.cells.val.length + c.requestPaths + rates.entry * (E.length - es0.length) +
      rates.push * E.length + (rates.supplied - supSum c es0) ≤ W + named.size trail.named)
    (henv : AnswerEnv ctx heap c memo es0)
    (hsub : ∀ e ∈ es0, ∃ e' ∈ E, e'.place = e.place)
    (hroot : PlaceRep ctx.program.exprs.nodes.val heap root π0)
    (hπ0 : ∃ (i : Nat) (e : Entry), E[i]? = some e ∧ e.place = π0)
    (hkept : trail.keep = true → KeptRep ctx.program.exprs.nodes.val heap trail.reads es0)
    (hninv : named.Inv ctx c heap (Memo.ofEntries es0) trail.named)
    {S : Type} {ops : eval.stacks.WorkStack S}
    (model : WorkModel ops) (blocked : eval.storage.Stop → Prop)
    (failure : ∀ {reason}, model.failed E W reason → blocked reason)
    (limit : ∀ {reason}, Found c E heap reason → blocked reason)
    (retain : trail.keep = true → Keeps model ops.plantypingSlotSelfVecPlaceInst E.length blocked)
    (raw : S) (active : model.live raw)
    (hok0 : StackOk (model.view raw) E.length) (hs2 : (model.view raw).top.val = 0) :
    eval.machine.run_on_stack ops ctx heap memo trail root raw ⦃ r =>
      match r.1 with
      | .Err reason => blocked reason
      | .Ok _ => RunPost named ctx c E heap es0 π0 trail rates (r.2.1, r.2.2.1, r.2.2.2.1) ∧
        model.live r.2.2.2.2 ∧ StackOk (model.view r.2.2.2.2) E.length ∧
        (model.view r.2.2.2.2).top.val = 0 ⦄ := by
  have hn : WfExprs ctx.program.exprs.nodes.val := henv.2.1.1.1
  have hw : WfHeap ctx.program.exprs.nodes.val heap := henv.2.1.2.2.1
  have hm : MemoRep c ctx.program.exprs.nodes.val heap memo es0 := henv.2.2.2.2.2.1
  have hA0 : IsAnswer c es0 := henv.2.2.2.2.2.2.1
  have htk0 : TrailKept named trail trail := ⟨rfl, rfl, named.ext_refl _⟩
  unfold eval.machine.run_on_stack
  step with index_of_spec hn hw hm hroot as ⟨o, ho⟩
  by_cases hs : o.isSome = true
  · obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨e, he, hep⟩ := ho.2 k rfl
    simp only [hs, ite_true, spec_ok]
    refine ⟨?_, active, hok0, hs2⟩
    refine ⟨es0, HeapSpec.heapExtends_refl _, by simp, henv, ⟨hA0, ⟨[], (List.append_nil _).symm⟩, hsub,
      ⟨e, List.mem_of_getElem? he, hep⟩, ?_⟩, ⟨hkept, fun _ => rfl⟩, htk0, hninv⟩
    intro i e' hi hge
    exact absurd (List.getElem?_eq_some_iff.mp hi).1 (by omega)
  · have hnone : o = none := by simpa using hs
    subst hnone
    have hnone' : Memo.ofEntries es0 π0 = none :=
      Lemma.Link.Lists.ofEntries_none (ho.1.mp rfl)
    obtain ⟨i, e0, hi, hp0⟩ := hπ0
    have hlen : 1 ≤ E.length := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      omega
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    have hs1 : stackOf (model.view raw) = [] := by simp [stackOf, hs2]
    refine spec_bind (model.schedule raw E.length { place := root, cursor := 0#usize }
      active hok0 (by omega)) ?_
    rintro ⟨result,stack1⟩ post
    cases result
    case Err reason =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact failure (model.failed_of_stop post)
    dsimp only at post ⊢
    obtain ⟨active1,hok1,htop1,hstk1⟩ := post
    simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    have hA := Abs.init hA0 hsub hi hp0 hnone'
    unfold eval.machine.run_on_stack_loop
    apply loop.spec_decr_nat
      (measure := fun st => RunMeasure E (st.1,st.2.1,st.2.2.1,model.view st.2.2.2))
      (inv := fun st => model.live st.2.2.2 ∧
        RunInv named ctx c E heap es0 π0 trail rates (st.1,st.2.1,st.2.2.1,model.view st.2.2.2))
    · rintro ⟨h, m, tr, st⟩ ⟨alive,hinv⟩
      dsimp only
      refine spec_mono (run_place_body_found named hdet hE hEall hDB hNum hHas valid hW trail hkey hbud
        h m tr model blocked failure limit retain st alive hinv) ?_
      intro r hr
      cases r with
      | done y => rcases y with ⟨_,_,_,_,_⟩; exact hr
      | cont x' => rcases x' with ⟨_,_,_,_⟩; exact hr
    · refine ⟨active1, es0, [π0], [i], HeapSpec.heapExtends_refl _, by simp, henv, hA, ⟨hok1, ?_, ?_⟩,
        ⟨hkept, fun _ => rfl⟩, htk0, hninv⟩
      · simp only [hstk1, hs1, List.nil_append, List.reverse_singleton]
        exact List.Forall₂.cons hroot List.Forall₂.nil
      · intro it hit
        simp only [hstk1, hs1, List.nil_append, List.mem_singleton] at hit
        subst hit
        exact named.cursor_start _ _ _ _ _ _

/-- `run_roots`, as `Lemma.Machine.run_roots_spec` has it, with the stop for the indices said of
what the run holds. -/
theorem run_roots_found (named : NamedModel) {ctx : eval.context.Ctx}
    {c : Ctx} {E : List Entry} (hdet : Determinism c) (hE : IsAnswer c E)
    (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E)
    (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    {rates : RunRates} (valid : rates.Valid c E) {W : Nat} (hW : WorkFor c E W)
    {heap0 : eval.heap.Heap} {memo0 : eval.outcome.Memo}
    {base : List Entry} (henv0 : AnswerEnv ctx heap0 c memo0 base)
    {wanted : Place → Prop} (started : Claimed wanted base)
    (included : ∀ e ∈ base, ∃ e' ∈ E, e'.place = e.place)
    (hbud0 : heap0.cells.val.length + c.requestPaths + rates.entry * E.length +
      rates.push * E.length + rates.supplied ≤ W)
    {roots : Slice eval.outcome.Place} {psR : List Place}
    (hroots : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap0) roots.val psR)
    (hrootsP : ∀ π ∈ psR, wanted π)
    (hrootsE : ∀ π ∈ psR, ∃ (i : Nat) (e : Entry), E[i]? = some e ∧ e.place = π)
    {S : Type} {ops : eval.stacks.WorkStack S}
    (model : WorkModel ops) (stack0 : S) (active0 : model.live stack0)
    (hok0 : StackOk (model.view stack0) E.length) (hz0 : (model.view stack0).top.val = 0) :
    eval.machine.run_roots ops ctx heap0 memo0 roots stack0 ⦃ r =>
      match r.1 with
      | .Err reason => model.failed E W reason ∨ Found c E heap0 reason
      | .Ok _ => Loop0Post ctx c E heap0 psR (r.2.1,r.2.2.1) rates base wanted ∧ model.live r.2.2.2 ⦄ := by
  unfold eval.machine.run_roots
  have hlenR := List.Forall₂.length_eq hroots
  step with trail_new_spec named henv0.1 (Memo.ofEntries base) false as ⟨trail0, hkeep0, _, hkey0, hinv0, hsz0⟩
  unfold eval.machine.run_roots_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × eval.outcome.Memo × S ×
      eval.machine.Trail × Usize) => roots.val.length - q.2.2.2.2.val)
    (inv := fun q => q.2.2.2.2.val ≤ roots.val.length ∧
      model.live q.2.2.1 ∧ StackOk (model.view q.2.2.1) E.length ∧
      (model.view q.2.2.1).top.val = 0 ∧ q.2.2.2.1.keep = false ∧
      q.2.2.2.1.key.val = c.prog.maxKey ∧ ∃ es : List Entry, HeapExtends heap0 q.1 ∧
      q.1.cells.val.length ≤ heap0.cells.val.length + named.size q.2.2.2.1.named +
        rates.entry * es.length + supSum c es ∧
      AnswerEnv ctx q.1 c q.2.1 es ∧ (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧
      (∀ j (π : Place), j < q.2.2.2.2.val → psR[j]? = some π → HasEntry es π) ∧
      Claimed wanted es ∧ base <+: es ∧ named.Inv ctx c q.1 (Memo.ofEntries es) q.2.2.2.1.named)
  · rintro ⟨heap, memo, stack, trail, i⟩
      ⟨hi, active, hok, hz, hkeep, hkey, es, hext, hgrow, henv, hsub, hhas, hcl, kept, hninv⟩
    simp only at hi active hok hz hkeep hkey hext hgrow henv hsub hhas hcl kept hninv ⊢
    unfold eval.machine.run_roots_loop.body
    have hctx : eval.context.Ctx.mk ctx.program ctx.annotations ctx.tables ctx.request = ctx := rfl
    simp only [hctx]
    by_cases hlt : i < Slice.len roots
    · have hi' : i.val < roots.val.length := by simpa using hlt
      simp only [hlt, ite_true]
      step as ⟨p, hp⟩
      obtain ⟨π, hπ⟩ : ∃ π, psR[i.val]? = some π :=
        ⟨psR[i.val]'(by omega), List.getElem?_eq_getElem (by omega)⟩
      have hprep : PlaceRep ctx.program.exprs.nodes.val heap p π := by
        have h1 := (List.forall₂_iff_get.mp hroots).2 i.val hi' (by omega)
        have h2 : p = roots.val[i.val] := hp
        rw [h2]
        simp only [List.get_eq_getElem] at h1
        obtain ⟨_, h3⟩ := List.getElem?_eq_some_iff.mp hπ
        rw [← h3]
        exact Lemma.Link.HeapSpec.heapExtends_place hext h1
      have hπE := hrootsE π (List.mem_of_getElem? hπ)
      have hesE := entries_le hE henv.2.2.2.2.2.2.1 hsub
      have hSes := supSum_le_of_ref henv.2.2.2.2.2.2.1 hsub valid.values
      have hK : rates.entry * es.length +
          rates.entry * (E.length - es.length) =
          rates.entry * E.length := by
        rw [← Nat.mul_add]; congr 1; omega
      have hrun := run_on_stack_found named hdet hE hEall hDB hNum hHas valid hW trail hkey
        (by omega) henv hsub hprep hπE (by rw [hkeep]; intro h; cases h) hninv model
        (fun reason => model.failed E W reason ∨ Found c E heap0 reason) Or.inl
        (fun found => Or.inr (Found.from hext found))
        (by rw [hkeep]; intro h; cases h) stack active hok hz
      refine spec_bind hrun ?_
      rintro ⟨result,heap1,memo1,trail1,stack1⟩ post
      cases result
      case Err reason =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        exact post
      dsimp only at post ⊢
      obtain ⟨hr,active1,hok1,hz1⟩ := post
      simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      obtain ⟨es1, hext1, hlen1, henv1, hdone, -, htk1, hninv1⟩ := hr
      simp only at hext1 hlen1 henv1 htk1 hninv1
      step as ⟨i1, hi1⟩
      have hesle : es.length ≤ es1.length := by
        obtain ⟨new, hnew⟩ := hdone.2.1
        rw [hnew]; simp
      have hS1 := supSum_ext (c := c) hdone.2.1
      have hgrow1 : heap1.cells.val.length ≤
          heap0.cells.val.length + named.size trail1.named + rates.entry * es1.length +
            supSum c es1 := by
        have h1 : rates.entry * es.length +
            rates.entry * (es1.length - es.length) =
            rates.entry * es1.length := by
          rw [← Nat.mul_add]; congr 1; omega
        omega
      refine ⟨by omega, active1, hok1, hz1, by rw [htk1.1]; exact hkeep,
        by rw [htk1.2.1]; exact hkey, HeapSpec.heapExtends_trans hext hext1,
        ⟨es1, hgrow1, henv1, hdone.2.2.1, ?_,
          claimed_extend (hrootsP π (List.mem_of_getElem? hπ)) hcl hdone, kept.trans (by
            obtain ⟨suffix,eq⟩ := hdone.2.1
            exact ⟨suffix,eq.symm⟩), hninv1⟩, by omega⟩
      · intro j π' hj hj'
        by_cases hji : j = i.val
        · subst hji
          rw [hπ] at hj'
          cases hj'
          exact hdone.2.2.2.1
        · obtain ⟨new, hnew⟩ := hdone.2.1
          obtain ⟨e, he, hep⟩ := hhas j π' (by omega) hj'
          exact ⟨e, by rw [hnew]; exact List.mem_append_left _ he, hep⟩
    · have hi' : roots.val.length ≤ i.val := by simpa using hlt
      simp only [hlt, ite_false, spec_ok]
      have hsz := named.size_le hninv
      refine ⟨⟨es, hext, (by show heap.cells.val.length ≤ _; omega), henv, hsub, ?_, hcl, kept⟩,active⟩
      · intro π hπ
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hπ
        exact hhas j π (by have := (List.getElem?_eq_some_iff.mp hj).1; omega) hj
  · refine ⟨by simp, active0, hok0, hz0, hkeep0, hkey0, base, HeapSpec.heapExtends_refl _,
      by dsimp only; omega, henv0, included, fun j π hj => by simp at hj,
      started, List.prefix_refl _, hinv0⟩

end Lemma.Unbounded
