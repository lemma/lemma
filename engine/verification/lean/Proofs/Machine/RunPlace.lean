module
public import Proofs.Machine.RunBody
public import Proofs.Machine.VisitInstances

/-! `run_on_stack` ends: it leaves the state `RunDone`, or it stops for a check of the work of the
run or for the stack. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

theorem Abs.init {c : Ctx} {E es0 : List Entry} {π0 : Place} {i : Nat} {e0 : Entry}
    (hA0 : IsAnswer c es0) (hsub : ∀ e ∈ es0, ∃ e' ∈ E, e'.place = e.place)
    (hi : E[i]? = some e0) (hp : e0.place = π0) (hnone : Memo.ofEntries es0 π0 = none) :
    Abs c E es0 es0 π0 [π0] [i] where
  ans := hA0
  sub := hsub
  ext := ⟨[], (List.append_nil _).symm⟩
  onref := List.Forall₂.cons ⟨e0, hi, hp⟩ List.Forall₂.nil
  inc := List.pairwise_singleton _ _
  nostack := by
    intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    exact hnone
  chain := List.isChain_singleton _
  claimed := by
    intro k e hk hge
    exact absurd (List.getElem?_eq_some_iff.mp hk).1 (by omega)
  root := Or.inl ⟨List.cons_ne_nil _ _, rfl⟩

theorem run_on_stack_spec (named : NamedModel) {ctx : eval.context.Ctx} {c : Ctx}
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
    (limit : ∀ {reason}, Stopped W reason → blocked reason)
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
      refine spec_mono (run_place_body named hdet hE hEall hDB hNum hHas valid hW trail hkey hbud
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

/-- `run_place_on`: the run on the stack of the machine, which stops only for the work. -/
theorem run_place_on_spec (named : NamedModel) {ctx : eval.context.Ctx} {c : Ctx}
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
    (hninv : named.Inv ctx c heap (Memo.ofEntries es0) trail.named) :
    eval.machine.run_place_on ctx heap memo trail root ⦃ r =>
      match r.1 with
      | .Err reason => Stopped W reason
      | .Ok _ => RunPost named ctx c E heap es0 π0 trail rates r.2 ⦄ := by
  unfold eval.machine.run_place_on
  step with stack_new as ⟨stack, hs1, hs2, hs3⟩
  have hok0 : StackOk stack E.length := by
    refine ⟨?_, ?_⟩ <;> simp [hs2, hs3]
  refine spec_bind (run_on_stack_spec named hdet hE hEall hDB hNum hHas valid hW trail hkey hbud
    henv hsub hroot hπ0 hkept hninv boundedWork (Stopped W)
    (fun h => ⟨h.1, by have := hW.len; have := h.2; omega⟩) id
    (fun _ => keep_direct (es := E)) stack trivial hok0 hs2) ?_
  rintro ⟨result,h,m,tr,st⟩ post
  cases result with
  | Err reason =>
    apply (spec_ok _).mpr
    exact post
  | Ok => exact (spec_ok _).mpr post.1

end Lemma.Machine
