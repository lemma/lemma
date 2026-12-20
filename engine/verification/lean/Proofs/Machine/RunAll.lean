module
public import Proofs.Machine.RunPlaced

/-! `run_total`, the machine for every place of the request: the queue starts with the roots, and
the loop over the queue runs each place and the places that it gives. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- The cells and the queue of a run for every place of the request are within the work. -/
theorem machineWork_total (c : Ctx) (E : List Entry) {cells roots : Nat}
    (h : cells ≤ c.requestCost + c.requestPaths + rootMembers c + 1) (hr : roots ≤ rootMembers c) :
    cells + c.requestPaths + (ratesOf c E).entry * E.length + (ratesOf c E).supplied +
      (ratesOf c E).push * E.length + 6 * E.length + 2 * (E.length * E.length) + roots ≤
        machineWork c E := by
  simp only [ratesOf, machineWork, answerWork, Nat.add_mul]
  omega

/-- The first loop of `run_total`: the queue starts with the roots. -/
theorem run_total_roots_spec (roots : Slice eval.outcome.Place) :
    eval.machine.run_total_loop0 roots (alloc.vec.Vec.new eval.outcome.Place) 0#usize ⦃ r =>
      r.val = roots.val ⦄ := by
  have hcap : roots.val.length ≤ Usize.max := roots.property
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

/-- `run_total`, against an answer of the law of `total`: it stops only for the work, and what it
returns is the memo of an answer for every place of the request. -/
theorem run_total_spec (named : NamedModel) {ctx : eval.context.Ctx} {c : Ctx}
    {E : List Entry} (hdet : Determinism c) (hE : IsAnswer c E)
    (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hEP : ∀ π, PlacedIn c E π → HasEntry E π)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E)
    (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    {rates : RunRates} (valid : rates.Valid c E) {W : Nat} (hW : WorkFor c E W)
    (hTF : ∀ es : List Entry, IsAnswer c es → ClaimedPlaced c es → ∀ e ∈ es, ∀ w,
      e.outcome = .val w → InstDefinedIn c w)
    {heap0 : eval.heap.Heap} {memo0 : eval.outcome.Memo}
    (henv0 : AnswerEnv ctx heap0 c memo0 [])
    {roots : Slice eval.outcome.Place} {psR : List Place}
    (hroots : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap0) roots.val psR)
    (hrootsP : ∀ π ∈ psR, c.RootPlace π) (hrootsC : ∀ π, c.RootPlace π → π ∈ psR)
    (hbud : heap0.cells.val.length + c.requestPaths + rates.entry * E.length + rates.supplied +
      rates.push * E.length + 6 * E.length + 2 * (E.length * E.length) + psR.length ≤ W) :
    eval.machine.run_total ctx heap0 memo0 roots ⦃ r =>
      match r.1 with
      | .Err s => Stopped W s
      | .Ok _ => PlacedPost ctx c E heap0 heap0.cells.val.length rates r.2 ⦄ := by
  unfold eval.machine.run_total
  have hml : memo0.entries.val.length = 0 := by
    have := List.Forall₂.length_eq henv0.2.2.2.2.2.1.1
    simpa using this
  step as ⟨b, hb⟩
  have hbt : b = true := by
    rw [hb]
    simpa [alloc.vec.Vec.is_empty] using hml
  subst hbt
  simp only [massert_True, bind_ok]
  step with run_total_roots_spec roots as ⟨queue, hq⟩
  step with trail_new_spec named henv0.1 (Memo.ofEntries []) true as
    ⟨trail, hkeep, hreads, hkey, hninv, hsz⟩
  step with tableHolds_new as ⟨kt, hkt0⟩
  refine run_placed_loop_spec named (ctx := ctx) hdet hE hEall hEP hDB hNum hHas valid hW hTF
    (heap0 := heap0) (base := heap0.cells.val.length) (psR := psR) hrootsC hbud heap0 memo0 queue
    trail kt 0#usize ?_
  refine ⟨by simp, [], psR, [], [], HeapSpec.heapExtends_refl _, by dsimp only; omega,
    List.nodup_nil, by simp, by simp, henv0, by rw [hreads]; simp [KeptRep, alloc.vec.Vec.new],
    by simp, fun i e h => by simp at h, by rw [hq]; exact hroots,
    ⟨[], List.Forall₂.nil, by simpa using hkt0⟩, List.nodup_nil, ?_, by simp, by simp, by simp,
    fun π h => h, ?_, by simp, hkeep, hkey, hninv⟩
  · intro π hπ; exact PlacedIn.root (hrootsP π hπ)
  · have := List.Forall₂.length_eq hroots; simp [hq, this]

end Lemma.Machine
