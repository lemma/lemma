module
public import Proofs.Query.SearchRangeSite

/-! Storage along a search with no fixed memo entries. Each step reads the
witnesses selected by its live frames. A terminating pop needs no new step. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Bytes Lemma.Ir Lemma.Ir.Room
open Lemma.Machine Lemma.Machine.GlobalBytes Lemma.eval.query.astep

namespace Lemma.Link.QuerySearch

open HeapSpec Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.AbsStep

/-- The selected operator preserves the ranges of every cell it writes,
under the exact heap limit of this launch. -/
def SearchWritesAt (w : World) (LL : Limits) (π : Place) (look : Look)
    (L : LoopEnv) (p : eval.outcome.Place) (Lim : Nat) : Prop :=
  ∀ {h m s hv es}, StepEnv look.ctx h w.ctx LL m es →
    WitMemo w.ctx L.R L.m L.ps (Memo.ofEntries es) →
    (∀ ρ x, Memo.ofEntries es ρ = some x → ρ ∈ L.ps) →
    PlaceRep look.ctx.program.exprs.nodes.val h p π →
    RawWork look.ctx h m p s hv → HeapRanges h → CellsSmall hv →
    hv.cells.val.length ≤ Lim → RangeWrites h hv

theorem visit_ranges_at {w : World} {A : Annotations} {LL : Limits} {π : Place}
    {seed look p mode L paid dt s Lim}
    (path : Visits seed look p mode L paid dt s)
    (start : HeapRanges L.heap0)
    (hyp : TS.Hyp w A LL) (ann : w.ctx.ann = A) (ctx : L.c = w.ctx)
    (fixed : L.fixedL = []) (context : CtxRep look.ctx L.heap0 w.ctx)
    (valid : WfCtx look.ctx L.heap0) (input : StepInput w.ctx) (delta : w.ctx.δ = δRust)
    (records : ∀ ρ ∈ L.ps, ARec.Rep w ρ (L.R ρ)) (sites : ∀ ρ ∈ L.ps, GoodP w A ρ)
    (good : GoodP w A π) (rep : PlaceRep look.ctx.program.exprs.nodes.val L.heap0 p π)
    (search : TS.SearchStep L.m π)
    (side : ∀ fs, Reach L.K fs → TS.SideCost w.ctx (Memo.ofEntries (nodeEntries L.fixedL fs)) π)
    (loop : LoopFacts L Lim look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
      mode look.reps look.limit)
    (node : ∀ heap, HeapStepRoom heap → NodeOkAt L look.ctx p Lim heap)
    (charge : SearchCharge L look.ctx p paid)
    (cap : Lim * bCell ≤ AddressWidth.w32.roomLimit)
    (writes : SearchWritesAt w LL π look L p Lim) :
    HeapRanges s.1 := by
  induction path with
  | start => exact start
  | @next z u prior _ move inv _ ih =>
    have before := prior.last.1
    refine (RangeWrites.move move ?_).preserve before.2.1 (Replay.wf_room inv.2.1) ih
    intro result out work
    obtain ⟨h, d, m, c, g, v, t, b⟩ := z
    have live : b = true := by cases move <;> rfl
    obtain ⟨ext, wf, small, -, active, -⟩ := before
    obtain ⟨_, fs, stack, -, growth⟩ := active live
    obtain ⟨-, -, memo, nd, ⟨-, rank, -⟩, -⟩ := live_facts loop.wit stack
    have reach := stack.2.2.2.1
    have used := cells_le_lim loop.room rank.le (grow_mono_c growth (charge.room _ rank.le))
    have stepRoom := ih.stepRoomAt ((Nat.mul_le_mul_right _ used).trans cap) wf
    have env := (node_env_at hyp ann ctx fixed loop.nodes context valid input delta records
      sites good search side fs h m reach ext wf small stepRoom memo nd).1
    obtain ⟨r, heap, run, -, -, small', added, -⟩ := node h stepRoom fs m reach ext wf small used memo nd
    cases Result.ok_injective (run.symm.trans work.1)
    obtain ⟨cost, post, bill⟩ := charge.next fs h m _ _ reach wf memo ext small nd growth rank run added
    have bound := cells_le_lim loop.room (Nat.succ_le_of_lt rank)
      (grow_mono_c (grow_trans growth post) ((Nat.le_add_right _ 5).trans (bill.trans (charge.room _ rank))))
    have same : L.K = kindOf w.ctx L.R L.ps L.m L.S [] := by simp only [LoopEnv.K, fixed, ctx]
    rw [same] at reach
    obtain ⟨wits, domain⟩ := node_wit reach
    rw [ctx, fixed] at env
    exact writes env wits domain
      (placeRep_mono (nodesMono_refl _) ext rep) work ih small' bound

theorem visit_ranges_of_plan {w : World} {A : Annotations} {LL : Limits} {π : Place}
    {seed look p mode L paid dt s Lim N cells base}
    (path : Visits seed look p mode L paid dt s)
    (start : HeapRanges L.heap0)
    (hyp : TS.Hyp w A LL) (ann : w.ctx.ann = A) (ctx : L.c = w.ctx)
    (fixed : L.fixedL = []) (context : CtxRep look.ctx L.heap0 w.ctx)
    (valid : WfCtx look.ctx L.heap0) (input : StepInput w.ctx) (delta : w.ctx.δ = δRust)
    (records : ∀ ρ ∈ L.ps, ARec.Rep w ρ (L.R ρ)) (sites : ∀ ρ ∈ L.ps, GoodP w A ρ)
    (good : GoodP w A π) (rep : PlaceRep look.ctx.program.exprs.nodes.val L.heap0 p π)
    (search : TS.SearchStep L.m π)
    (side : ∀ fs, Reach L.K fs → TS.SideCost w.ctx (Memo.ofEntries (nodeEntries L.fixedL fs)) π)
    (loop : LoopFacts L Lim look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
      mode look.reps look.limit)
    (node : ∀ heap, HeapStepRoom heap → NodeOkAt L look.ctx p Lim heap)
    (charge : SearchCharge L look.ctx p paid)
    (admit : w.ctx.prog.queryRoom A N cells base ≤ AddressWidth.w32.roomLimit)
    (limit : Lim ≤ base + Hq w.ctx.prog A N cells) (request : w.ctx.RequestCostWithin cells) :
    HeapRanges s.1 :=
  visit_ranges_at path start hyp ann ctx fixed context valid input delta records sites good rep search
    side loop node charge ((Nat.mul_le_mul_right _ limit).trans (requestHeapCharge admit))
    (fun env wit dom place work ranges small used => step_ranges_of_plan hyp env wit dom records
      sites good place work ranges small (used.trans limit) search admit request)

/-- A request with room for its actual search heap can run the standard
search storage proof on a narrow host, including backtracking and misses. -/
theorem search_run_at {w : World} {A : Annotations} {LL : Limits} {π : Place}
    {look : Look} {L : LoopEnv} {p mode paid dt Lim}
    (start : HeapRanges L.heap0)
    (hyp : TS.Hyp w A LL) (ann : w.ctx.ann = A) (ctx : L.c = w.ctx)
    (fixed : L.fixedL = []) (context : CtxRep look.ctx L.heap0 w.ctx)
    (valid : WfCtx look.ctx L.heap0) (input : StepInput w.ctx) (delta : w.ctx.δ = δRust)
    (records : ∀ ρ ∈ L.ps, ARec.Rep w ρ (L.R ρ)) (sites : ∀ ρ ∈ L.ps, GoodP w A ρ)
    (good : GoodP w A π) (rep : PlaceRep look.ctx.program.exprs.nodes.val L.heap0 p π)
    (search : TS.SearchStep L.m π)
    (side : ∀ fs, Reach L.K fs → TS.SideCost w.ctx (Memo.ofEntries (nodeEntries L.fixedL fs)) π)
    (loop : LoopFacts L Lim look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
      mode look.reps look.limit)
    (node : ∀ heap, HeapStepRoom heap → NodeOkAt L look.ctx p Lim heap)
    (charge : SearchCharge L look.ctx p paid)
    (cap : Lim * bCell ≤ AddressWidth.w32.roomLimit)
    (writes : SearchWritesAt w LL π look L p Lim)
    (step : L.S = stepRes L.c π) (direct : ConcreteVisit π.expr)
    (word : Usize.max = 2^32 - 1) (noSeed : L.fixedR = []) (wf : WfHeap L.nodes L.heap0)
    (small : CellsSmall L.heap0) (depth : DepthRep L.nodes L.heap0 dt)
    : eval.query.astep.search L.heap0 dt look p mode noFixed (alloc.vec.Vec.new _)
      ⦃ r => SearchPostAt L paid (alloc.vec.Vec.new _) r ∧ SearchRun look p mode L.heap0 dt r ⦄ := by
  obtain ⟨leaves,site⟩ := search_inputs_of_plan (Lim := Lim) hyp ann ctx fixed context valid input delta
    records sites good rep search loop.nodes loop.wfe step direct
  have dom := doneDom_stepRes step
  have places : L.ps.length ≤ 2^55 := by
    have slots := loop.room.fixed
    unfold LoopEnv.D at slots
    omega
  have hc : Lim * bCell ≤ roomCap := cap.trans (by decide)
  have fit : VecFits Lim keyedIndexBytes := by
    unfold VecFits keyedIndexBytes isizeMax
    simp only [AddressWidth.roomLimit, AddressWidth.bits, bCell] at cap
    omega
  have tree : L.T ≤ 2^56 := by have := loop.room.rep; omega
  have budget : L.heap0.cells.val.length + paid L.T + unheld L.nodes L.heap0 L.Ob ≤ Lim := by
    have bill := charge.room _ le_rfl
    have := loop.room.lim
    unfold uniformCharge at bill
    omega
  have space (z : LState) (inv : LoopInvAt L paid z) :=
    searchBuffersAt hc fit z inv charge.mono tree loop.wit dom (by simp [noSeed])
      (by simp [fixed]) places budget
  have headroom (s) (path : Visits noFixed look p mode L paid dt s) : HeapStepRoom s.1 := by
    have ranges := visit_ranges_at path start hyp ann ctx fixed context valid input delta records sites
      good rep search side loop node charge cap writes
    exact visit_room_at path ranges loop.wit loop.room charge cap
  have empty : noFixed.val = L.fixedR := by rw [noSeed]; rfl
  have logical : List.Forall₂ (EntryRep L.nodes L.heap0) L.fixedR L.fixedL := by
    rw [noSeed,fixed]; exact .nil
  have nd : (L.fixedL.map (·.place)).Nodup := by rw [fixed]; exact List.nodup_nil
  have run := search_spec_charged_at (look := look) (place := p) (paid := paid) loop dt noFixed
    (alloc.vec.Vec.new _) empty wf small depth logical nd
    (by have := loop.room.rep; change 0 + L.T ≤ Usize.max; omega)
    (by
      intro m0 m c g t new init choices gather index inv
      have startVisit := Visits.start (look:=look) (p:=p) (mode:=mode) new init choices gather index inv
        (searchStorageAtCapacity loop.wit loop.room inv (space _ inv) ⟨madeNew gather,_,index,.refl⟩)
      exact spec_mono (visits loop node charge leaves site space headroom startVisit) (fun _ h => h.1))
  obtain ⟨r, call, post⟩ := spec_imp_exists run
  rw [call, spec_ok]
  exact ⟨post, prefixRunWith loop node charge leaves site space headroom places dom empty logical nd
    wf small depth call⟩

theorem search_run_of_plan {w : World} {A : Annotations} {LL : Limits} {π : Place}
    {look : Look} {L : LoopEnv} {p mode paid dt Lim N cells base}
    (start : HeapRanges L.heap0)
    (hyp : TS.Hyp w A LL) (ann : w.ctx.ann = A) (ctx : L.c = w.ctx)
    (fixed : L.fixedL = []) (context : CtxRep look.ctx L.heap0 w.ctx)
    (valid : WfCtx look.ctx L.heap0) (input : StepInput w.ctx) (delta : w.ctx.δ = δRust)
    (records : ∀ ρ ∈ L.ps, ARec.Rep w ρ (L.R ρ)) (sites : ∀ ρ ∈ L.ps, GoodP w A ρ)
    (good : GoodP w A π) (rep : PlaceRep look.ctx.program.exprs.nodes.val L.heap0 p π)
    (search : TS.SearchStep L.m π)
    (side : ∀ fs, Reach L.K fs → TS.SideCost w.ctx (Memo.ofEntries (nodeEntries L.fixedL fs)) π)
    (loop : LoopFacts L Lim look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
      mode look.reps look.limit)
    (node : ∀ heap, HeapStepRoom heap → NodeOkAt L look.ctx p Lim heap)
    (charge : SearchCharge L look.ctx p paid)
    (admit : w.ctx.prog.queryRoom A N cells base ≤ AddressWidth.w32.roomLimit)
    (limit : Lim ≤ base + Hq w.ctx.prog A N cells) (request : w.ctx.RequestCostWithin cells)
    (step : L.S = stepRes L.c π) (direct : ConcreteVisit π.expr)
    (word : Usize.max = 2^32 - 1) (noSeed : L.fixedR = []) (wf : WfHeap L.nodes L.heap0)
    (small : CellsSmall L.heap0) (depth : DepthRep L.nodes L.heap0 dt)
    : eval.query.astep.search L.heap0 dt look p mode noFixed (alloc.vec.Vec.new _)
      ⦃ r => SearchPostAt L paid (alloc.vec.Vec.new _) r ∧ SearchRun look p mode L.heap0 dt r ⦄ :=
  search_run_at start hyp ann ctx fixed context valid input delta records sites good rep search side
    loop node charge ((Nat.mul_le_mul_right _ limit).trans (requestHeapCharge admit))
    (fun env wit dom place work ranges size used => step_ranges_of_plan hyp env wit dom records
      sites good place work ranges size (used.trans limit) search admit request)
    step direct word noSeed wf small depth

end Lemma.Link.QuerySearch
