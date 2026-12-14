module
public import Proofs.Machine.RunBody

/-! Package M (the machine): `run_place` ends, and what it leaves is the state `RunDone`. -/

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

theorem run_on_stack_spec (hS : StepRefines) (hC : StepCursor) {ctx : eval.context.Ctx} {c : Ctx} {L : Limits}
    {E es0 : List Entry} {π0 : Place} {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
    {root : eval.outcome.Place} (hdet : Determinism c) (hE : IsAnswer c E) (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E) (hCost : CostOk c E) (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u) (hPC : PlaceCostOk c E)
    (hSh : ShapeCostOk E) (hSupE : supSum c E ≤ 2 ^ 40) (hB : E.length < Usize.max)
    (hbud : heap.cells.val.length + (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * (E.length - es0.length) +
      (16 + 2 ^ 29 + 2 ^ 21) * E.length + 2 ^ 42 + 2 ^ 45 ≤ Usize.max)
    (henv : AnswerEnv ctx heap c L memo es0)
    (hsub : ∀ e ∈ es0, ∃ e' ∈ E, e'.place = e.place)
    (hroot : PlaceRep ctx.program.exprs.nodes.val heap root π0)
    (hπ0 : ∃ (i : Nat) (e : Entry), E[i]? = some e ∧ e.place = π0) (keep : Bool)
    (kept : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place))
    (hkept : keep = true → KeptRep ctx.program.exprs.nodes.val heap kept es0)
    (stack : eval.stacks.PlaceStack) (hok0 : StackOk stack E.length) (hs2 : stack.top.val = 0) :
    eval.machine.run_on_stack ctx heap memo kept keep root stack ⦃ r =>
      RunPostK ctx c L E heap es0 π0 keep kept (r.1, r.2.1, r.2.2.1) ∧
      StackOk r.2.2.2 E.length ∧ r.2.2.2.top.val = 0 ⦄ := by
  have hn : WfExprs ctx.program.exprs.nodes.val := henv.2.1.1.1
  have hw : WfHeap ctx.program.exprs.nodes.val heap := henv.2.1.2.2.1
  have hm : MemoRep c ctx.program.exprs.nodes.val heap memo es0 := henv.2.2.2.2.2.1
  have hA0 : IsAnswer c es0 := henv.2.2.2.2.2.2.1
  unfold eval.machine.run_on_stack
  step with index_of_spec hn hw hm hroot as ⟨o, ho⟩
  by_cases hs : o.isSome = true
  · obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨e, he, hep⟩ := ho.2 k rfl
    simp only [hs, ite_true, spec_ok]
    refine ⟨?_, hok0, hs2⟩
    refine ⟨es0, HeapSpec.heapExtends_refl _, by simp, henv, ⟨hA0, ⟨[], (List.append_nil _).symm⟩, hsub,
      ⟨e, List.mem_of_getElem? he, hep⟩, ?_⟩, ⟨hkept, fun _ => rfl⟩⟩
    intro i e' hi hge
    exact absurd (List.getElem?_eq_some_iff.mp hi).1 (by omega)
  · have hnone : o = none := by simpa using hs
    subst hnone
    have hnone' : Memo.ofEntries es0 π0 = none :=
      ofEntries_none_of (ho.1.mp rfl)
    obtain ⟨i, e0, hi, hp0⟩ := hπ0
    have hlen : 1 ≤ E.length := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      omega
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    have hs1 : stackOf stack = [] := by simp [stackOf, hs2]
    step with stack_push stack E.length { place := root, cursor := 0#usize } hok0 (by omega) hB as
      ⟨stack1, hok1, htop1, hstk1⟩
    have hA := Abs.init hA0 hsub hi hp0 hnone'
    unfold eval.machine.run_on_stack_loop
    apply loop.spec_decr_nat (measure := RunMeasure E) (inv := RunInv ctx c L E heap es0 π0 keep kept)
    · rintro ⟨h, m, kp, st⟩ hinv
      dsimp only
      refine spec_mono (run_place_body hS hC hdet hE hEall hDB hNum hCost hHas hPC hSh hSupE hB hbud keep
        kept h m kp st hinv) ?_
      intro r hr
      cases r with
      | done y => exact hr
      | cont x' => exact hr
    · refine ⟨es0, [π0], [i], HeapSpec.heapExtends_refl _, by simp, henv, hA, ⟨hok1, ?_, ?_⟩,
        hkept, fun _ => rfl⟩
      · simp only [hstk1, hs1, List.nil_append, List.reverse_singleton]
        exact List.Forall₂.cons hroot List.Forall₂.nil
      · intro it hit
        simp only [hstk1, hs1, List.nil_append, List.mem_singleton] at hit
        subst hit
        exact CursorFrom.start _ _

theorem run_place_keeping_spec (hS : StepRefines) (hC : StepCursor) {ctx : eval.context.Ctx} {c : Ctx} {L : Limits}
    {E es0 : List Entry} {π0 : Place} {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
    {root : eval.outcome.Place} (hdet : Determinism c) (hE : IsAnswer c E) (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E) (hCost : CostOk c E) (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u) (hPC : PlaceCostOk c E)
    (hSh : ShapeCostOk E) (hSupE : supSum c E ≤ 2 ^ 40) (hB : E.length < Usize.max)
    (hbud : heap.cells.val.length + (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * (E.length - es0.length) +
      (16 + 2 ^ 29 + 2 ^ 21) * E.length + 2 ^ 42 + 2 ^ 45 ≤ Usize.max)
    (henv : AnswerEnv ctx heap c L memo es0)
    (hsub : ∀ e ∈ es0, ∃ e' ∈ E, e'.place = e.place)
    (hroot : PlaceRep ctx.program.exprs.nodes.val heap root π0)
    (hπ0 : ∃ (i : Nat) (e : Entry), E[i]? = some e ∧ e.place = π0) (keep : Bool)
    (kept : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place))
    (hkept : keep = true → KeptRep ctx.program.exprs.nodes.val heap kept es0) :
    eval.machine.run_place_keeping ctx heap memo kept keep root ⦃ r =>
      RunPostK ctx c L E heap es0 π0 keep kept r ⦄ := by
  unfold eval.machine.run_place_keeping
  step with stack_new as ⟨stack, hs1, hs2, hs3⟩
  have hok0 : StackOk stack E.length := by
    refine ⟨?_, ?_⟩ <;> simp [hs2, hs3]
  refine spec_bind (run_on_stack_spec hS hC hdet hE hEall hDB hNum hCost hHas hPC hSh hSupE hB
    hbud henv hsub hroot hπ0 keep kept hkept stack hok0 hs2) ?_
  rintro ⟨h, m, kp, st⟩ ⟨post, -⟩
  exact (spec_ok _).mpr post

theorem run_place_spec (hS : StepRefines) (hC : StepCursor) {ctx : eval.context.Ctx} {c : Ctx} {L : Limits}
    {E es0 : List Entry} {π0 : Place} {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
    {root : eval.outcome.Place} (hdet : Determinism c) (hE : IsAnswer c E) (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E) (hCost : CostOk c E) (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u) (hPC : PlaceCostOk c E)
    (hSh : ShapeCostOk E) (hSupE : supSum c E ≤ 2 ^ 40) (hB : E.length < Usize.max)
    (hbud : heap.cells.val.length + (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * (E.length - es0.length) +
      (16 + 2 ^ 29 + 2 ^ 21) * E.length + 2 ^ 42 + 2 ^ 45 ≤ Usize.max)
    (henv : AnswerEnv ctx heap c L memo es0)
    (hsub : ∀ e ∈ es0, ∃ e' ∈ E, e'.place = e.place)
    (hroot : PlaceRep ctx.program.exprs.nodes.val heap root π0)
    (hπ0 : ∃ (i : Nat) (e : Entry), E[i]? = some e ∧ e.place = π0) :
    eval.machine.run_place ctx heap memo root ⦃ r => RunPost ctx c L E heap es0 π0 r ⦄ := by
  unfold eval.machine.run_place
  have h := run_place_keeping_spec hS hC hdet hE hEall hDB hNum hCost hHas hPC hSh hSupE hB hbud henv
    hsub hroot hπ0 false (alloc.vec.Vec.new _) (fun h => absurd h (by decide))
  refine spec_bind h ?_
  rintro ⟨heap1, memo1, kept1⟩ ⟨es, h1, h2, h3, h4, -⟩
  exact (spec_ok (heap1, memo1)).mpr ⟨es, h1, h2, h3, h4⟩

end Lemma.Machine
