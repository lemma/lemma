module
public import Proofs.Machine.Claimed

/-! `run_roots`: the machine from every root, with one trail. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- What the loop over the roots has made. The cells are those of the entries and of the paths
found, which are paths that the request names. -/
def Loop0Post (ctx : eval.context.Ctx) (c : Ctx) (E : List Entry)
    (heap0 : eval.heap.Heap) (psR : List Place)
    (r : eval.heap.Heap × eval.outcome.Memo) (rates : RunRates)
    (base : List Entry) (wanted : Place → Prop) : Prop :=
  ∃ es : List Entry, HeapExtends heap0 r.1 ∧
    r.1.cells.val.length ≤ heap0.cells.val.length + c.requestPaths + rates.entry * es.length +
      supSum c es ∧
    AnswerEnv ctx r.1 c r.2 es ∧ (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧
    (∀ π ∈ psR, HasEntry es π) ∧ Claimed wanted es ∧ base <+: es

/-- The selected members start from the root memo. An ordinary root
run instantiates the same loop with an empty prefix. -/
theorem run_roots_spec (named : NamedModel) {ctx : eval.context.Ctx}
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
      | .Err reason => model.failed E W reason ∨ Stopped W reason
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
      have hrun := run_on_stack_spec named hdet hE hEall hDB hNum hHas valid hW trail hkey
        (by omega) henv hsub hprep hπE (by rw [hkeep]; intro h; cases h) hninv model
        (fun reason => model.failed E W reason ∨ Stopped W reason) Or.inl Or.inr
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

end Lemma.Machine
