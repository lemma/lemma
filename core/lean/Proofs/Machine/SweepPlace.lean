module
public import Proofs.Machine.Value
public import Proofs.Machine.Roots

/-! Package M (the machine): `sweep_place`, the run from a swept place and the places its value
gives. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- A value is made of instances of defined definitions: the instances inside it. -/
def InstDefinedIn (c : Ctx) (w : Value) : Prop :=
  ∀ j, Inside w (.inst j) → ∃ D, c.prog.definitions[j.definition]? = some D

/-- `swept_by_value` for the value of a swept place: the places that the value gives (`FoundBy`),
each once, in a heap that extends the heap; for the context, the places that the answer of
reference holds, and a heap with room for one cell for each of them. -/
def SweptValSpec (ctx : eval.context.Ctx) (c : Ctx) (E : List Entry) : Prop :=
  ∀ (heap : eval.heap.Heap) (x : Usize) (w : Value),
    WfCtx ctx heap → CtxRep ctx heap c → CellsSmall heap →
    ValueRep ctx.program.exprs.nodes.val heap.cells.val x.val w → InstDefinedIn c w →
    (∀ π, FoundBy c w π → ∃ e ∈ E, e.place = π) → E.length < Usize.max →
    heap.cells.val.length + E.length < Usize.max →
    eval.machine.swept_by_value ctx heap x ⦃ r =>
      HeapExtends heap r.2 ∧ r.2.cells.val.length ≤ heap.cells.val.length + E.length ∧
      WfHeap ctx.program.exprs.nodes.val r.2.cells.val ∧ CellsSmall r.2 ∧
      ∃ ps, List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.cells.val) r.1.val ps ∧
        ps.Nodup ∧ ∀ π, π ∈ ps ↔ FoundBy c w π ⦄

open Classical in
/-- Distinct places of the answer of reference are no more than it has entries. -/
theorem places_le {c : Ctx} {E : List Entry} (hE : IsAnswer c E) {ps : List Place}
    (hnd : ps.Nodup) (hsub : ∀ π ∈ ps, ∃ e ∈ E, e.place = π) : ps.length ≤ E.length := by
  have hsub' : ps.toFinset ⊆ (E.map (·.place)).toFinset := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_map] at hx ⊢
    exact hsub x hx
  have h1 := Finset.card_le_card hsub'
  rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hE.1] at h1
  simpa using h1

open Classical in
/-- An answer with places of the answer of reference has no more entries than it. -/
theorem entries_le {c : Ctx} {E es : List Entry} (hE : IsAnswer c E) (hes : IsAnswer c es)
    (hsub : ∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) : es.length ≤ E.length := by
  have hsub' : (es.map (·.place)).toFinset ⊆ (E.map (·.place)).toFinset := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_map] at hx ⊢
    obtain ⟨e, he, rfl⟩ := hx
    obtain ⟨e', he', hp⟩ := hsub e he
    exact ⟨e', he', hp⟩
  have h1 := Finset.card_le_card hsub'
  rw [List.toFinset_card_of_nodup hes.1, List.toFinset_card_of_nodup hE.1] at h1
  simpa using h1

theorem sweep_place_spec (hS : StepRefines) {ctx : eval.context.Ctx}
    {c : Ctx} {L : Limits} {E es0 : List Entry} {π0 : Place} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {p : eval.outcome.Place} (hdet : Determinism c)
    (hE : IsAnswer c E) (hEall : ∀ i e, E[i]? = some e → Swept c (Memo.ofEntries E) e.place ∨ ReadLater E i) (hEL : ∀ π, Swept c (Memo.ofEntries E) π → HasEntry E π)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E) (hCost : CostOk c E) (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u) (hPC : PlaceCostOk c E) (hPairs : PairsOk c E) (hB : E.length < Usize.max)
    (hE30 : E.length ≤ 2 ^ 30)
    (hbud : heap.cells.val.length + (2 ^ 32 + 2 ^ 24 + 16 + 2 ^ 31) * E.length + (16 + 2 ^ 30) * E.length +
      E.length + 2 ^ 42 + 2 ^ 45 ≤ Usize.max)
    (hsv : SweptValSpec ctx c E)
    (hid : ∀ es', RunDone c E es0 es' π0 → ∀ w, Memo.ofEntries es' π0 = some (.val w) →
      InstDefinedIn c w)
    (henv : StepEnv ctx heap c L memo es0) (hsub : ∀ e ∈ es0, ∃ e' ∈ E, e'.place = e.place)
    (hswept : Swept c (Memo.ofEntries es0) π0)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap.cells.val p π0) :
    eval.machine.sweep_place ctx heap memo p ⦃ r =>
      ∃ es, RunDone c E es0 es π0 ∧ HeapExtends heap r.2.1 ∧
        r.2.1.cells.val.length ≤ heap.cells.val.length +
          (2 ^ 32 + 2 ^ 24 + 16 + 2 ^ 31) * (es.length - es0.length) + E.length +
            2 * (pairsSum es - pairsSum es0) ∧
        StepEnv ctx r.2.1 c L r.2.2 es ∧
        ∃ ps, List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1.cells.val) r.1.val ps ∧
          ps.Nodup ∧ (∀ π ∈ ps, ∃ e ∈ E, e.place = π) ∧
          ∀ π, π ∈ ps ↔ ∃ w, Memo.ofEntries es π0 = some (.val w) ∧ FoundBy c w π ⦄ := by
  have hA0 : IsAnswer c es0 := henv.2.2.2.2.2.2.1
  have hle0 := ofEntries_le_ref hdet hA0 hE hsub
  have hπE : ∃ (i : Nat) (e : Entry), E[i]? = some e ∧ e.place = π0 := by
    obtain ⟨e, he, hep⟩ := hEL π0 (Swept.mono hle0 hswept)
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
    exact ⟨i, e, hi, hep⟩
  unfold eval.machine.sweep_place
  have hrun := run_place_spec hS hdet hE hEall hDB hNum hCost hHas hPC hPairs hB (by omega) henv hsub hp hπE
  step with hrun as ⟨heap1, memo1, hr⟩
  obtain ⟨es, hext, hlen, henv1, hdone⟩ := hr
  simp only at hext hlen henv1
  have hn : WfExprs ctx.program.exprs.nodes.val := henv1.2.1.1
  have hw : WfHeap ctx.program.exprs.nodes.val heap1.cells.val := henv1.2.1.2.2.1
  have hm : MemoRep ctx.program.exprs.nodes.val heap1.cells.val memo1 es := henv1.2.2.2.2.2.1
  have hA : IsAnswer c es := henv1.2.2.2.2.2.2.1
  have hp1 : PlaceRep ctx.program.exprs.nodes.val heap1.cells.val p π0 := placeMono hext hp
  have hnewle : es.length - es0.length ≤ E.length := by
    have := entries_le hE hA hdone.2.2.1
    omega
  have hpsE : pairsSum es ≤ 2 ^ 41 := hPairs es hA hdone.2.2.1
  have hval := value_of_place_spec hn hw hm hA.1 hp1
  step with hval as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok]
    refine ⟨es, hdone, hext, by omega, henv1, [], List.Forall₂.nil, List.nodup_nil, by simp, ?_⟩
    intro π
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨w, hw1, -⟩
    exact ho.2 rfl w hw1
  | some x =>
    obtain ⟨w, hw1, hvr⟩ := ho.1 x rfl
    obtain ⟨new, hnew⟩ := hdone.2.1
    have hsw : Swept c (Memo.ofEntries es) π0 := by
      refine Swept.mono ?_ hswept
      rw [hnew]
      exact ofEntries_le_append es0 new
    have hlesE := ofEntries_le_ref hdet hA hE hdone.2.2.1
    have hfound : ∀ π, FoundBy c w π → ∃ e ∈ E, e.place = π := by
      intro π hπ
      exact hEL π (Swept.mono hlesE (swept_of_found hsw hw1 hπ))
    have hroom1 : HeapRoom heap1 := henv1.2.2.2.2.2.2.2.1
    step with hsv heap1 x w henv1.2.1 henv1.1 henv1.2.2.2.2.2.2.2.2 hvr (hid es hdone w hw1) hfound hB
      (by unfold HeapRoom at hroom1; omega) as ⟨v1, heap2, hext2, hlen2, hwf2, hcs2, ps, hps, hnd, hiff⟩
    have hroom2 : HeapRoom heap2 := by
      unfold HeapRoom
      have := hnewle
      omega
    refine ⟨es, hdone, List.IsPrefix.trans hext hext2, by omega,
      stepEnv_extend henv1 hext2 hwf2 (memoRep_mono' hext2 hm) hA hroom2 hcs2, ps, hps, hnd,
      fun π hπ => hfound π ((hiff π).mp hπ), ?_⟩
    intro π
    rw [hiff π]
    constructor
    · intro h; exact ⟨w, hw1, h⟩
    · rintro ⟨w', hw', h⟩
      rw [hw1] at hw'
      simp only [Option.some.injEq, Outcome.val.injEq] at hw'
      subst hw'
      exact h

end Lemma.Machine
