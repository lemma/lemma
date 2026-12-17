module
public import Proofs.Machine.RunPlaced

/-! `run` from the roots, without and with the sweep. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

theorem run_eval_spec (hS : StepRefines) (hC : StepCursor) {ctx : eval.context.Ctx} {c : Ctx} {L : Limits}
    {E : List Entry} (hdet : Determinism c) (hE : IsAnswer c E) (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E) (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    {rates : RunRates} (valid : rates.Valid c E)
    (hB : E.length < Usize.max)
    {heap0 : eval.heap.Heap} {memo0 : eval.outcome.Memo}
    (henv0 : AnswerEnv ctx heap0 c L memo0 [])
    (hbud0 : heap0.cells.val.length + rates.entry * E.length + rates.supplied + rates.push * E.length +
      2 ^ 45 ≤ Usize.max)
    {roots : Slice eval.outcome.Place} {psR : List Place}
    (hroots : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap0) roots.val psR)
    (hrootsP : ∀ π ∈ psR, c.RootPlace π)
    (hrootsE : ∀ π ∈ psR, ∃ (i : Nat) (e : Entry), E[i]? = some e ∧ e.place = π) :
    eval.machine.run ctx heap0 memo0 roots false ⦃ r =>
      ∃ es : List Entry, HeapExtends heap0 r.1 ∧
        r.1.cells.val.length ≤ heap0.cells.val.length + rates.entry * es.length +
          supSum c es ∧
        AnswerEnv ctx r.1 c L r.2 es ∧ (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧
        (∀ π ∈ psR, HasEntry es π) ∧ Claimed c.RootPlace es ⦄ := by
  unfold eval.machine.run
  step with stack_new as ⟨stack, hs1, hs2, hs3⟩
  have h0 := run_loop0_spec hS hC hdet hE hEall hDB hNum hHas valid hB henv0 (by omega) hroots hrootsP hrootsE
    boundedWork stack trivial (by change StackOk stack E.length; refine ⟨?_, ?_⟩ <;> simp [hs2, hs3]) hs2
  refine spec_bind h0 ?_
  rintro ⟨result,heap1,memo1,st⟩ post
  cases result
  case Err => exact False.elim post
  obtain ⟨hr,-⟩ := post
  simp only [uncurry,eval.machine.bounded_result,bind_ok]
  obtain ⟨es, hext, hgrow, henv, hsub, hhas, hcl⟩ := hr
  simp only [Bool.false_eq_true, ite_false, spec_ok]
  exact ⟨es, hext, hgrow, henv, hsub, hhas, hcl⟩

/-- `copy_places` gives the places it is given. -/
theorem copy_places_spec (places : Slice eval.outcome.Place) :
    eval.reads.copy_places places ⦃ r => r.val = places.val ⦄ := by
  unfold eval.reads.copy_places eval.reads.copy_places_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec eval.outcome.Place × Usize => places.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ places.val.length ∧ q.1.val = places.val.take q.2.val)
  · rintro ⟨cp, i⟩ ⟨hi, hcp⟩
    dsimp only at hi hcp ⊢
    unfold eval.reads.copy_places_loop.body
    have hlen : (Slice.len places).val = places.val.length := Slice.len_val places
    by_cases hlt : i < Slice.len places
    · have hlt' : i.val < places.val.length := by rw [← hlen]; exact hlt
      simp only [hlt, ↓reduceIte]
      rw [HeapSpec.slice_index_ok (List.getElem?_eq_getElem hlt'), bind_ok]
      obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec cp
        places.val[i.val] (by rw [hcp]; simp; scalar_tac))
      rw [hv, bind_ok]
      obtain ⟨i1, hi1, hi1v⟩ := HeapSpec.usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
      rw [hi1, bind_ok, spec_ok]
      dsimp only
      have hi1' : i1.val = i.val + 1 := by simpa using hi1v
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hvv, hcp, hi1', List.take_add_one, List.getElem?_eq_getElem hlt']
      rfl
    · have hge : i.val = places.val.length := by
        have : ¬ i.val < (Slice.len places).val := hlt
        omega
      simp only [hlt, ↓reduceIte, spec_ok]
      rw [hcp, hge, List.take_length]
  · exact ⟨by simp, by simp⟩

theorem run_sweep_spec (hS : StepRefines) (hC : StepCursor) {ctx : eval.context.Ctx} {c : Ctx} {L : Limits}
    {E : List Entry} (hdet : Determinism c) (hE : IsAnswer c E) (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hEL : ∀ π, Swept c (Memo.ofEntries E) π → HasEntry E π)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E) (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    {rates : RunRates} (valid : rates.Valid c E)
    (hB : E.length < Usize.max)
    (hE30 : E.length ≤ 2 ^ 30) (hsv : SweptValSpec ctx c E)
    (hTF : ∀ es : List Entry, IsAnswer c es → ClaimedSwept c es → ∀ e ∈ es, ∀ w,
      e.outcome = .val w → InstDefinedIn c w)
    {heap0 : eval.heap.Heap} {memo0 : eval.outcome.Memo}
    (henv0 : AnswerEnv ctx heap0 c L memo0 [])
    {roots : Slice eval.outcome.Place} {psR : List Place} (hpsR : psR.length ≤ 2 ^ 32)
    (hroots : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap0) roots.val psR)
    (hrootsP : ∀ π ∈ psR, c.RootPlace π) (hrootsC : ∀ π, c.RootPlace π → π ∈ psR)
    (hrootsE : ∀ π ∈ psR, ∃ (i : Nat) (e : Entry), E[i]? = some e ∧ e.place = π)
    (hbud : heap0.cells.val.length + rates.entry * E.length + rates.supplied + rates.push * E.length +
      E.length + E.length * E.length + 2 ^ 45 ≤ Usize.max) :
    eval.machine.run ctx heap0 memo0 roots true ⦃ r => Loop1Post ctx c L E heap0 r rates ⦄ := by
  unfold eval.machine.run
  step with stack_new as ⟨stack, hs1, hs2, hs3⟩
  have h0 := run_loop0_spec hS hC hdet hE hEall hDB hNum hHas
    valid hB henv0 (by omega) hroots hrootsP hrootsE
    boundedWork stack trivial (by change StackOk stack E.length; refine ⟨?_, ?_⟩ <;> simp [hs2, hs3]) hs2
  refine spec_bind h0 ?_
  rintro ⟨result,heap1,memo1,st⟩ post
  cases result
  case Err => exact False.elim post
  obtain ⟨hr,-⟩ := post
  simp only [uncurry,eval.machine.bounded_result,bind_ok]
  obtain ⟨es, hext, hgrow, henv, hsub, hhas, hcl⟩ := hr
  simp only [ite_true]
  step with copy_places_spec roots as ⟨queue, hqueue⟩
  have hq : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap1) queue.val psR := by
    rw [hqueue]
    exact placesMono hext hroots
  have hcs : ClaimedSwept c es := by
    intro i e he
    rcases hcl i e he with h | h
    · exact Or.inl (.root h)
    · exact Or.inr h
  obtain ⟨kt, hkt, hkt0⟩ := spec_imp_exists tableHolds_new
  obtain ⟨kt2, hkt2, -, -, hkts⟩ := spec_imp_exists Lemma.Bytes.table_new_slots_spec
  obtain rfl := Result.ok_injective (hkt.symm.trans hkt2)
  rw [hkt, bind_ok]
  refine run_loop1_spec hS hC hdet hE hEall hEL hDB hNum hHas valid hB hE30 hsv hTF hpsR hrootsC hbud
    heap1 memo1 queue kt 0#usize ?_
  refine ⟨by simp, es, psR, [], hext, by simpa using hgrow, henv, hsub, hcs, hq,
    ⟨[], List.Forall₂.nil, by simpa using hkt0⟩, List.nodup_nil, ?_, by simp, by simp, by simp,
    fun π h => h, ?_, ?_⟩
  · intro π hπ; exact Swept.root (hrootsP π hπ)
  · have := List.Forall₂.length_eq hq; simp [this]
  · dsimp only; rw [hkts]; omega

/-- The first loop of `run_total`: the queue starts with the roots. -/
theorem run_total_roots_spec (roots : Slice eval.outcome.Place) (hcap : roots.val.length ≤ Usize.max) :
    eval.machine.run_total_loop0 roots (alloc.vec.Vec.new eval.outcome.Place) 0#usize ⦃ r =>
      r.val = roots.val ⦄ := by
  unfold eval.machine.run_total_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.outcome.Place × Usize) => roots.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ roots.val.length ∧ q.1.val = roots.val.take q.2.val)
  · rintro ⟨a, j⟩ ⟨hj, ha⟩
    simp only at hj ha ⊢
    unfold eval.machine.run_total_loop0.body
    by_cases hlt : j < Slice.len roots
    · have hj' : j.val < roots.val.length := by simpa using hlt
      simp only [hlt, ite_true]
      step as ⟨p, hp⟩
      have hal : a.val.length < Usize.max := by
        rw [ha, List.length_take]; omega
      step with alloc.vec.Vec.push_spec a p hal as ⟨a1, ha1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ha1, ha, hj1, List.take_add_one, hp]
      simp [List.getElem?_eq_getElem hj']
    · have hj' : roots.val.length ≤ j.val := by simpa using hlt
      simp only [hlt, ite_false, spec_ok]
      rw [ha]
      exact List.take_of_length_le hj'
  · exact ⟨by simp, by simp [alloc.vec.Vec.new]⟩

theorem run_total_for (hS : StepRefines) (hC : StepCursor) {ctx : eval.context.Ctx} {c : Ctx} [RunLayout c] {L : Limits}
    {E : List Entry} (hdet : Determinism c) (hE : IsAnswer c E)
    (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hEP : ∀ π, PlacedIn c E π → HasEntry E π)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E)
    (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    {rates : RunRates} (valid : rates.Valid c E)
    (hB : E.length < Usize.max)
    (hTF : ∀ es : List Entry, IsAnswer c es → ClaimedPlaced c es → ∀ e ∈ es, ∀ w,
      e.outcome = .val w → InstDefinedIn c w)
    {heap0 : eval.heap.Heap} {memo0 : eval.outcome.Memo}
    (henv0 : AnswerEnv ctx heap0 c L memo0 [])
    {roots : Slice eval.outcome.Place} {psR : List Place} (hpsR : psR.length ≤ RunLayout.reserve c)
    (hroots : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap0) roots.val psR)
    (hrootsP : ∀ π ∈ psR, c.RootPlace π) (hrootsC : ∀ π, c.RootPlace π → π ∈ psR)
    (hbud : heap0.cells.val.length + rates.entry * E.length + 3 * E.length +
      2 * (E.length * E.length) + rates.supplied + rates.push * E.length + 5 * E.length +
      RunLayout.reserve c ≤ Usize.max) :
    eval.machine.run_total ctx heap0 memo0 roots ⦃ r => PlacedPost ctx c L E heap0 r rates ⦄ := by
  unfold eval.machine.run_total
  have hml : memo0.entries.val.length = 0 := by
    have := List.Forall₂.length_eq henv0.2.2.2.2.2.1.1
    simpa using this
  have hrl : roots.val.length = psR.length := List.Forall₂.length_eq hroots
  step as ⟨b, hb⟩
  have hbt : b = true := by
    rw [hb]
    simpa [alloc.vec.Vec.is_empty] using hml
  subst hbt
  simp only [massert_True, bind_ok]
  step with run_total_roots_spec roots (by omega) as ⟨queue, hq⟩
  obtain ⟨kt, hkt, hkt0⟩ := spec_imp_exists tableHolds_new
  obtain ⟨kt2, hkt2, -, -, hkts⟩ := spec_imp_exists Lemma.Bytes.table_new_slots_spec
  obtain rfl := Result.ok_injective (hkt.symm.trans hkt2)
  rw [hkt, bind_ok]
  refine run_placed_loop_spec hS hC hdet hE hEall hEP hDB hNum hHas valid hB hTF hpsR
    hrootsC hbud heap0 memo0 (alloc.vec.Vec.new (alloc.vec.Vec eval.outcome.Place)) queue kt
    0#usize ?_
  refine ⟨by simp, [], psR, [], [], HeapSpec.heapExtends_refl _, by simp, List.nodup_nil, by simp,
    by simp, henv0, by simp [KeptRep, alloc.vec.Vec.new], by simp, fun i e h => by simp at h,
    by rw [hq]; exact hroots, ⟨[], List.Forall₂.nil, by simpa using hkt0⟩, List.nodup_nil, ?_,
    by simp, by simp, by simp, fun π h => h, by rw [hq]; omega, by dsimp only; rw [hkts]; omega⟩
  intro π hπ; exact PlacedIn.root (hrootsP π hπ)

theorem run_total_spec (hS : StepRefines) (hC : StepCursor) {ctx : eval.context.Ctx} {c : Ctx} {L : Limits}
    {E : List Entry} (hdet : Determinism c) (hE : IsAnswer c E)
    (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hEP : ∀ π, PlacedIn c E π → HasEntry E π)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E)
    (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    {rates : RunRates} (valid : rates.Valid c E)
    (hB : E.length < Usize.max)
    (hTF : ∀ es : List Entry, IsAnswer c es → ClaimedPlaced c es → ∀ e ∈ es, ∀ w,
      e.outcome = .val w → InstDefinedIn c w)
    {heap0 : eval.heap.Heap} {memo0 : eval.outcome.Memo}
    (henv0 : AnswerEnv ctx heap0 c L memo0 [])
    {roots : Slice eval.outcome.Place} {psR : List Place} (hpsR : psR.length ≤ 2 ^ 32)
    (hroots : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap0) roots.val psR)
    (hrootsP : ∀ π ∈ psR, c.RootPlace π) (hrootsC : ∀ π, c.RootPlace π → π ∈ psR)
    (hbud : heap0.cells.val.length + rates.entry * E.length + 3 * E.length +
      2 * (E.length * E.length) + rates.supplied + rates.push * E.length + 5 * E.length +
      2 ^ 45 ≤ Usize.max) :
    eval.machine.run_total ctx heap0 memo0 roots ⦃ r => PlacedPost ctx c L E heap0 r rates ⦄ :=
  run_total_for hS hC hdet hE hEall hEP hDB hNum hHas valid hB hTF henv0
    (psR := psR) (hpsR.trans (by change 2 ^ 32 ≤ 2 ^ 45; decide)) hroots hrootsP hrootsC hbud

end Lemma.Machine
