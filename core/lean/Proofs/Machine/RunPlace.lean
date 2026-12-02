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

theorem run_place_spec (hS : StepRefines) {ctx : eval.context.Ctx} {c : Ctx} {L : Limits}
    {E es0 : List Entry} {π0 : Place} {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
    {root : eval.outcome.Place} (hdet : Determinism c) (hE : IsAnswer c E) (hEall : ∀ i e, E[i]? = some e → Swept c (Memo.ofEntries E) e.place ∨ ReadLater E i)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E) (hCost : CostOk c E) (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u) (hPC : PlaceCostOk c E) (hPairs : PairsOk c E) (hB : E.length < Usize.max)
    (hbud : heap.cells.val.length + (2 ^ 32 + 2 ^ 24 + 16 + 2 ^ 31) * E.length + (16 + 2 ^ 30) * E.length + 2 ^ 42 +
      2 ^ 45 ≤ Usize.max)
    (henv : StepEnv ctx heap c L memo es0)
    (hsub : ∀ e ∈ es0, ∃ e' ∈ E, e'.place = e.place)
    (hroot : PlaceRep ctx.program.exprs.nodes.val heap.cells.val root π0)
    (hπ0 : ∃ (i : Nat) (e : Entry), E[i]? = some e ∧ e.place = π0) :
    eval.machine.run_place ctx heap memo root ⦃ r => RunPost ctx c L E heap es0 π0 r ⦄ := by
  have hn : WfExprs ctx.program.exprs.nodes.val := henv.2.1.1
  have hw : WfHeap ctx.program.exprs.nodes.val heap.cells.val := henv.2.1.2.2.1
  have hm : MemoRep ctx.program.exprs.nodes.val heap.cells.val memo es0 := henv.2.2.2.2.2.1
  have hA0 : IsAnswer c es0 := henv.2.2.2.2.2.2.1
  unfold eval.machine.run_place
  step with index_of_spec hn hw hm hroot as ⟨o, ho⟩
  by_cases hs : o.isSome = true
  · obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨e, he, hep⟩ := ho.2 k rfl
    simp only [hs, ite_true, spec_ok]
    refine ⟨es0, List.prefix_refl _, by simp, henv, hA0, ⟨[], (List.append_nil _).symm⟩, hsub,
      ⟨e, List.mem_of_getElem? he, hep⟩, ?_⟩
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
    step with stack_new as ⟨stack, hs1, hs2, hs3⟩
    have hok0 : StackOk stack E.length := by
      refine ⟨?_, ?_⟩ <;> simp [hs2, hs3]
    step with stack_push stack E.length root hok0 (by omega) hB as ⟨stack1, hok1, htop1, hstk1⟩
    have hA := Abs.init hA0 hsub hi hp0 hnone'
    unfold eval.machine.run_place_loop
    apply loop.spec_decr_nat (measure := RunMeasure E) (inv := RunInv ctx c L E heap es0 π0)
    · rintro ⟨h, m, st⟩ hinv
      dsimp only
      refine spec_mono (run_place_body hS hdet hE hEall hDB hNum hCost hHas hPC hPairs hB hbud h m st hinv) ?_
      intro r hr
      cases r with
      | done y => exact hr
      | cont x' => exact hr
    · refine ⟨es0, [π0], [i], List.prefix_refl _, by simp, henv, hA, hok1, ?_⟩
      simp only [hstk1, hs1, List.nil_append, List.reverse_singleton]
      exact List.Forall₂.cons hroot List.Forall₂.nil

end Lemma.Machine
