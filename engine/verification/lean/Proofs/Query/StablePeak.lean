module
public import Proofs.Query.ClosureProjection
public import Proofs.Query.QueryWork

@[expose] public section
open Lemma.plan.occurrences.Direct.Insts

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.WorldEnsure

variable {C : Caps} {ctx : eval.context.Ctx} {S : Start} {P b k : Nat} {rt : Rate} {nodes : List ir.program.Node}
  {c : Ctx} {gl : Nat} {π : Place} {pi : eval.outcome.Place} {wd : eval.query.world.World}
  {heap heap' : eval.heap.Heap} {ps : List Place}

open Lemma.Link.CloseLoop Lemma.Link.QueryTop Lemma.Link.RequiredLoop

variable {initial final : eval.query.world.World} {origin : eval.heap.Heap} {start last : List Place}

/-- When past calls used less than estimated, the next call can spend the difference. -/
theorem Goes.recharge_iff
    (g : Goes C ctx nodes c S P rt b gl k initial origin start final heap last) (j : Nat) :
    Goes C ctx nodes c S P rt b gl j initial origin start final heap last ↔
      owes c S P rt b gl final heap last ≤ owes c S P rt b gl initial origin start + j :=
  ⟨fun h => h.size, fun h => ⟨g.rest, h, g.step, g.keyed⟩⟩

/-- The solver can borrow the whole remaining budget during its own run.
On return only its new cells survive. The prefix includes the widening
ID and the work of establishing the pending record. -/
theorem accepting_peak {es : List Entry} {e : Entry} (hT : TotalLaw c es) (he : e ∈ es)
    (V : WideEnv C ctx wd.ctx.program.exprs.nodes.val c S P rt b)
    (prior : Goes C ctx wd.ctx.program.exprs.nodes.val c S P rt b gl k initial origin start wd heap ps)
    {A : eval.query.world.World} (hc : A.ctx = requiredCtx wd.ctx) (hk : A.kind = .Accepting)
    (hA : WorldRep wd.ctx.program.exprs.nodes.val c (worldOf c .Accepting) A heap [])
    (ways : A.ways.ways.val.length = 1) (glob : A.global_sets.val = []) (prev : A.prev.val = [])
    (hp : PlaceRep wd.ctx.program.exprs.nodes.val heap pi e.place) :
    Post (eval.query.machine.try_solve Lemma_irEvalQueryMachineRequiredBuffer A heap pi false ()) fun r =>
      let budget := owes c S P rt b gl initial origin start + k
      let unused := budget - owes c S P rt b gl wd heap ps
      let growth := r.2.2.1.cells.val.length - heap.cells.val.length
      OnErr r.1 (Full (heap.cells.val.length + requiredCost c e.place)) ∧
      ∀ u, r.1 = .Ok u →
        growth + ((c.possible c.ann).places c.ann e.place.frame.start + 1) ≤ requiredCost c e.place ∧
        ∀ extra, Goes C ctx wd.ctx.program.exprs.nodes.val c S P rt b gl (k + extra)
            initial origin start wd r.2.2.1 ps ↔ growth - unused ≤ extra := by
  have R := prior.rest
  obtain ⟨z,Q,t,hQ,E,WS,made,paid⟩ := accepting_start_at V.setup hT he V.rep V.step
    R.rep.ctx R.rep.wfCtx hc hk hA ways glob prev
  have ent := CleanEntry.entry_round V.setup hT (O := fun _ _ => False) (E := fun _ _ => False) he
  refine post_mono (post_and (post_spec (solve_core false (representable_none V.rep) V.step
      (fun _ h => by cases h; exact ⟨Q,t,E⟩) (fun _ h => by cases h; exact made) WS (by simp) hp ent.1 ent.2))
    (solve_retained false E (representable_none V.rep) V.step WS hp ent.1 ent.2 made
      (needs_within _ _))) ?_
  rintro ⟨r,A1,heap1,⟨⟩⟩ ⟨hr,err,growth⟩
  dsimp only at hr err growth ⊢
  refine ⟨err.mono (fun full => full.mono paid), ?_⟩
  rintro ⟨sets,root⟩ rfl
  obtain ⟨ext,wf1,small⟩ := hr.heap_extension
  have used := (growth _ rfl).trans paid
  have len := ext.1.length_le
  dsimp only at len
  refine ⟨by omega, fun extra => ?_⟩
  have step := accepting_goes (gl := gl) (P := P) (rt := rt) (b := b) R ext wf1 small
    (Nat.le_add_left _ heap.cells.val.length)
  rw [(prior.trans step).recharge_iff]
  have saved := prior.size
  unfold owes owed wideDue held at saved ⊢
  omega

/-- Start the closing traversal with the actual outstanding work at
the end of selection. The upper bound used for selection drops out. -/
theorem finish_peak {U : Nat} {M : eval.query.machine.Machine} (hU : UnitsCap ctx U)
    (V : WideEnv C ctx nodes c S P rt b) (hkind : initial.kind = .Widening) (K : Keyed c initial)
    (prior : Goes C ctx nodes c S P rt (b + walkAdds C U) (readsAdds C U) k
      initial origin start wd heap ps) (st : Met c S ps 0 M) :
    Post (Lemma.Link.WorldStorage.directFinish M wd heap) fun r =>
      let before := owes c S P rt (b + walkAdds C U) (readsAdds C U) initial origin start
      let now := owes c S P rt (b + walkAdds C U) (readsAdds C U) wd heap ps
      OnErr r.1 (Full (now + P * 2)) ∧
      ∀ u, r.1 = .Ok u → r.2.1.out.givens.val.length ≤ P ∧ ∃ ps',
        Goes C ctx nodes c S P rt (b + walkAdds C U) (readsAdds C U)
          (now + P * 2 - before) initial origin start r.2.2.1 r.2.2.2 ps' := by
  refine post_mono (finish_goes hU V (prior.step.kind.trans hkind) (prior.keyed K)
    (Goes.refl (rt := rt) prior.rest) st) ?_
  rintro r ⟨err, suc⟩
  dsimp only
  refine ⟨by simpa only [Nat.zero_add] using err, fun u hu => ?_⟩
  obtain ⟨le, ps', g⟩ := suc u hu
  refine ⟨le, ps', ((prior.trans g).recharge_iff _).mpr ?_⟩
  have := g.size
  omega

open Lemma.Link.QueryContract

/-- Under the original room condition any stopped query must be pending.
Even then the solver allowance has to consume all three sources of room:
shared storage, unspent total work and the remaining machine indices. -/
theorem stopped_under_widening {memo : eval.outcome.Memo}
    {es : List Entry} {place : eval.outcome.Place}
    (hrep : CtxRep ctx origin c) (hwf : WfCtx ctx origin) (hinit : InitialHeap c origin)
    (hrepr : c.Fits) (hδ : c.δ = δRust) (hS : Setup c c.ann)
    (htot : eval.total ctx origin = .ok (.Ok memo, heap))
    (hmemo : MemoRep c ctx.program.exprs.nodes.val heap memo es)
    (hplace : PlaceRep ctx.program.exprs.nodes.val heap place π) (hent : HasEntry es π)
    (room : 64 * (totalWork c + wideningCost c π) < 2 ^ Usize.numBits)
    {s : eval.storage.Stop} (stop : eval.query ctx heap memo place = .ok (.Err s, heap')) :
    MayBePresent (c.widening c.ann) π ∧
      (2 ^ Usize.numBits - 64 * (totalWork c + wideningCost c π)) +
        64 * (totalWork c - heap.cells.val.length + sharedReserve c π) ≤ 64 * requiredCost c π := by
  have inputs := inputs_of_total hrep hwf hinit hrepr hδ hS htot hmemo hplace hent
  have cells := total_cells hrep hwf hinit hrepr hδ hS htot
  have pending : MayBePresent (c.widening c.ann) π := by
    by_contra settled
    obtain ⟨g, bad⟩ := queryWork_settled inputs settled (by omega) _ _ stop
    cases bad
  refine ⟨pending, ?_⟩
  by_contra insufficient
  obtain ⟨g, bad⟩ := queryWork_pending inputs pending (by omega) _ _ stop
  cases bad

end Lemma.Size
