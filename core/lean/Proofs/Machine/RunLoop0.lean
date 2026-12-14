module
public import Proofs.Machine.Claimed

/-! Package M (the machine): the first loop of `run`, from the roots. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- What the loop over the roots has made. -/
def Loop0Post (ctx : eval.context.Ctx) (c : Ctx) (L : Limits) (E : List Entry)
    (heap0 : eval.heap.Heap) (psR : List Place)
    (r : eval.heap.Heap × eval.outcome.Memo) : Prop :=
  ∃ es : List Entry, HeapExtends heap0 r.1 ∧
    r.1.cells.val.length ≤ heap0.cells.val.length + (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * es.length + supSum c es ∧
    AnswerEnv ctx r.1 c L r.2 es ∧ (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧
    (∀ π ∈ psR, HasEntry es π) ∧ Claimed c.RootPlace es

theorem run_loop0_spec (hS : StepRefines) (hC : StepCursor) {ctx : eval.context.Ctx}
    {c : Ctx} {L : Limits} {E : List Entry} (hdet : Determinism c) (hE : IsAnswer c E) (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E) (hCost : CostOk c E) (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u) (hPC : PlaceCostOk c E) (hSh : ShapeCostOk E) (hSupE : supSum c E ≤ 2 ^ 40) (hB : E.length < Usize.max) {heap0 : eval.heap.Heap} {memo0 : eval.outcome.Memo}
    (henv0 : AnswerEnv ctx heap0 c L memo0 [])
    (hbud0 : heap0.cells.val.length + (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * E.length + (16 + 2 ^ 29 + 2 ^ 21) * E.length +
      2 ^ 43 + 2 ^ 45 ≤ Usize.max)
    {roots : Slice eval.outcome.Place} {psR : List Place}
    (hroots : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap0) roots.val psR)
    (hrootsP : ∀ π ∈ psR, c.RootPlace π)
    (hrootsE : ∀ π ∈ psR, ∃ (i : Nat) (e : Entry), E[i]? = some e ∧ e.place = π)
    (stack0 : eval.stacks.PlaceStack) (hok0 : StackOk stack0 E.length) (hz0 : stack0.top.val = 0) :
    eval.machine.run_loop0 ctx.program ctx.annotations ctx.tables ctx.request heap0 memo0 roots stack0
      (alloc.vec.Vec.new (alloc.vec.Vec eval.outcome.Place)) 0#usize ⦃ r =>
      Loop0Post ctx c L E heap0 psR r ⦄ := by
  have hlenR := List.Forall₂.length_eq hroots
  unfold eval.machine.run_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × eval.outcome.Memo × eval.stacks.PlaceStack ×
      alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) × Usize) => roots.val.length - q.2.2.2.2.val)
    (inv := fun q => q.2.2.2.2.val ≤ roots.val.length ∧
      StackOk q.2.2.1 E.length ∧ q.2.2.1.top.val = 0 ∧ ∃ es : List Entry, HeapExtends heap0 q.1 ∧
      q.1.cells.val.length ≤ heap0.cells.val.length + (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * es.length + supSum c es ∧
      AnswerEnv ctx q.1 c L q.2.1 es ∧ (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧
      (∀ j (π : Place), j < q.2.2.2.2.val → psR[j]? = some π → HasEntry es π) ∧
      Claimed c.RootPlace es)
  · rintro ⟨heap, memo, stack, kept, i⟩ ⟨hi, hok, hz, es, hext, hgrow, henv, hsub, hhas, hcl⟩
    simp only at hi hok hz hext hgrow henv hsub hhas hcl ⊢
    unfold eval.machine.run_loop0.body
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
        exact placeMono hext h1
      have hπE := hrootsE π (List.mem_of_getElem? hπ)
      have hesE := entries_le hE henv.2.2.2.2.2.2.1 hsub
      have hSes := supSum_le_of_ref henv.2.2.2.2.2.2.1 hsub hSupE
      have hK : (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * es.length +
          (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * (E.length - es.length) =
          (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * E.length := by
        rw [← Nat.mul_add]; congr 1; omega
      have hrun := run_on_stack_spec hS hC hdet hE hEall hDB hNum hCost hHas hPC hSh hSupE hB (by omega) henv hsub hprep hπE
        false kept (by simp) stack hok hz
      step with hrun as ⟨heap1, memo1, kept1, stack1, hr, hok1, hz1⟩
      obtain ⟨es1, hext1, hlen1, henv1, hdone, -⟩ := hr
      simp only at hext1 hlen1 henv1
      step as ⟨i1, hi1⟩
      have hesle : es.length ≤ es1.length := by
        obtain ⟨new, hnew⟩ := hdone.2.1
        rw [hnew]; simp
      have hS1 := supSum_ext (c := c) hdone.2.1
      have hgrow1 : heap1.cells.val.length ≤
          heap0.cells.val.length + (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * es1.length + supSum c es1 := by
        have h1 : (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * es.length +
            (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * (es1.length - es.length) =
            (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * es1.length := by
          rw [← Nat.mul_add]; congr 1; omega
        omega
      refine ⟨by omega, hok1, hz1, ⟨es1, HeapSpec.heapExtends_trans hext hext1, hgrow1, henv1, hdone.2.2.1, ?_,
        claimed_extend (hrootsP π (List.mem_of_getElem? hπ)) hcl hdone⟩, by omega⟩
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
      refine ⟨es, hext, hgrow, henv, hsub, ?_, hcl⟩
      · intro π hπ
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hπ
        exact hhas j π (by have := (List.getElem?_eq_some_iff.mp hj).1; omega) hj
  · refine ⟨by simp, hok0, hz0, [], HeapSpec.heapExtends_refl _, by simp [supSum], henv0, by simp, fun j π hj => by simp at hj,
      fun i e he => by simp at he⟩

end Lemma.Machine
