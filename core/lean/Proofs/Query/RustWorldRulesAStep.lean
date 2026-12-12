module
public import Proofs.Query.RustWorldRulesBody
public import Proofs.Query.RustWorldRulesElems
public import Proofs.Query.RustWorldEnsure

/-! Part C9b of goal 5: **`World::astep`** (`world.rs`), the runs of the abstract step for a place:
first the sets of the places that earlier runs needed (loop 0, each finished), then runs of
`abstract_step` until it gives a result or needs a place that is not finished (loop 1), each run
giving the sets of the places the run before needed (the inner loop). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record

variable {nodes : List ir.program.Node} {w : World} {wid : Bool} {g : Nat → Nat}

/-! ## `World::rep` with `RecallFSpec` -/

/-- **`World::rep`** with `RecallFSpec`: `rep_R`, and the only id it finishes is that of the place,
and it keeps `CellsSmall`. -/
theorem rep_F (hR : RecallFSpec nodes w wid g) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} (hw : WfHeap nodes heap)
    (h : WorldRep nodes heap W w wid ps T) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) (hroom : recF g (load W heap ps) + 2 ≤ Usize.max) :
    eval.query.world.World.rep W heap p ⦃ q => ∃ ps', StpR nodes w wid T W heap ps q.2.1 q.2.2 ps' ∧
      π ∈ ps' ∧ load q.2.1 q.2.2 ps' ≤ recF g (load W heap ps) ∧
      (∀ r, q.1 = .Ok r → ∃ a, RepRep nodes q.2.2 r a.rep ∧ FinRec nodes q.2.1 q.2.2 ps' π a) ∧
      (∀ e, q.1 = .Err e → e = p ∧ Unfin q.2.1 ps' π) ∧
      (∀ i : Nat, W.finished.val[i]? = some false → q.2.1.finished.val[i]? = some true →
        ps'[i]? = some π) ∧
      (CellsSmall heap → CellsSmall q.2.2) ⦄ := by
  unfold eval.query.world.World.rep
  step with hR W heap ps T p π hw h hp hroom as ⟨r, W1, heap1, ps1, hst, hmem, hl, hok, herr, hfo, hcs⟩
  cases r with
  | Ok v =>
    rw [branch_ok', bind_ok]
    obtain ⟨a, hra, haF⟩ := hok v rfl
    refine (spec_ok _).mpr ⟨ps1, hst, hmem, hl, fun r e => ?_, fun e he => ?_, hfo, hcs⟩
    · injection e with e
      subst e
      exact ⟨a, hra.1, haF⟩
    · cases he
  | Err e =>
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok]
    refine (spec_ok _).mpr ⟨ps1, hst, hmem, hl, fun r e => ?_, fun e' he => ?_, hfo, hcs⟩
    · cases e
    · injection he with he
      subst he
      exact herr e rfl

/-- A place finished in a world of the model is not `Unfin` in it. -/
theorem not_unfin {W : eval.query.world.World} {ps : List Place} {σ : Place} {j : Nat}
    (hj : ps[j]? = some σ) (hf : W.finished.val[j]? = some true) : ¬ Unfin W ps σ := by
  intro hu
  have := hu j hj
  rw [hf] at this
  cases this

/-! ## Loop 0: the sets of the places asked for before -/

theorem nodup_not_mem_take {α : Type} {l : List α} (h : l.Nodup) {i : Nat} {x : α}
    (hx : l[i]? = some x) : x ∉ l.take i := by
  intro hm
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem hm
  have hki : k < i := by simp at hk; omega
  have e' : l[k]? = some x := by
    rw [← e, List.getElem_take]; exact List.getElem?_eq_getElem _
  have hil : i < l.length := (List.getElem?_eq_some_iff.mp hx).1
  have := (List.Nodup.getElem?_inj (by omega) h).mp (e'.trans hx.symm)
  omega

/-- The map of the records does not read the counters. -/
theorem recOf_gives (W : eval.query.world.World) (s : Usize) (heap : eval.heap.Heap)
    (ps : List Place) : recOf nodes { W with gives := s } heap ps = recOf nodes W heap ps := rfl

/-- A world of the model does not read the counters. -/
theorem worldRep_gives {heap : eval.heap.Heap} {W : eval.query.world.World} {ps : List Place}
    {T : List Key} (h : WorldRep nodes heap W w wid ps T) (s : Usize) :
    WorldRep nodes heap { W with gives := s } w wid ps T :=
  ⟨h.kind, h.table, h.canonLen, h.swapsLen, h.finishedLen, h.waitingLen, h.askedLen, h.undecided,
    h.canon, h.finished, h.classes, h.reached, h.renamer, h.swapsLe, h.askedDem, h.askedFin,
    h.depths, h.rowsLimit, h.depthLimit, h.askedNodup, h.globals, h.finCanon, h.canonFin⟩

theorem stpR_gives {T : List Key} {W0 W : eval.query.world.World} {heap0 heap : eval.heap.Heap}
    {ps0 ps : List Place} (h : StpR nodes w wid T W0 heap0 ps0 W heap ps) (s : Usize) :
    StpR nodes w wid T W0 heap0 ps0 { W with gives := s } heap ps :=
  ⟨⟨h.1.ext, h.1.wf, h.1.ctx, h.1.keeps, h.1.classes, h.1.reached, h.1.pre,
    worldRep_gives h.1.rep s⟩, h.2⟩

/-- The state of loop 0 of `astep` after `i` places of `asked` (`gs` as places of the model): the
world after the step, the sets of the first `i` given (their records, finished, at the map of the
world), no id finished that was not, `CellsSmall` kept. -/
abbrev Ask0Inv (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (g : Nat → Nat) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (gs : List Place)
    (x : WTup (eval.heap.Heap × eval.query.astep.ReadReps × Usize)) : Prop :=
  ∃ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (reps : eval.query.astep.ReadReps) (i : Usize),
    x = tup W (heap, reps, i) ∧ i.val ≤ gs.length ∧
    StpR nodes w wid T W0 heap0 ps0 W heap ps ∧ CellsSmall heap ∧
    load W heap ps ≤ (recF g)^[i.val] (load W0 heap0 ps0) ∧
    QuerySearch.ReadRepsRep nodes heap reps (gs.take i.val) (recOf nodes W heap ps) ∧
    (∀ ρ ∈ gs.take i.val, ∃ a, FinRec nodes W heap ps ρ a) ∧
    (∀ j : Nat, W0.finished.val[j]? = some false → W.finished.val[j]? = some false)

/-- What loop 0 of `astep` gives: `Ask0Inv` with every place given. -/
abbrev Ask0Post (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (g : Nat → Nat) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (gs : List Place)
    (x : WTup (eval.heap.Heap × eval.query.astep.ReadReps)) : Prop :=
  ∃ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (reps : eval.query.astep.ReadReps),
    x = tup W (heap, reps) ∧
    StpR nodes w wid T W0 heap0 ps0 W heap ps ∧ CellsSmall heap ∧
    load W heap ps ≤ (recF g)^[gs.length] (load W0 heap0 ps0) ∧
    QuerySearch.ReadRepsRep nodes heap reps gs (recOf nodes W heap ps) ∧
    (∀ ρ ∈ gs, ∃ a, FinRec nodes W heap ps ρ a) ∧
    (∀ j : Nat, W0.finished.val[j]? = some false → W.finished.val[j]? = some false)

/-- **Loop 0 of `World::astep`**: every place asked for, each finished, has its set given. -/
theorem astep_loop0_spec (hR : RecallFSpec nodes w wid g) (hg : Grows g) (hwe : WfExprs nodes)
    {T : List Key} {W0 : eval.query.world.World} {heap0 : eval.heap.Heap} {ps0 : List Place}
    (hw0 : WfHeap nodes heap0) (h0 : WorldRep nodes heap0 W0 w wid ps0 T)
    (hcs0 : CellsSmall heap0)
    {asked : alloc.vec.Vec eval.outcome.Place} {gs : List Place}
    (hgs : List.Forall₂ (PlaceRep nodes heap0) asked.val gs) (hnd : gs.Nodup)
    (hfin : AllFin nodes heap0 W0 ps0 asked.val)
    {reps0 : eval.query.astep.ReadReps}
    (hr0 : QuerySearch.ReadRepsRep nodes heap0 reps0 [] (recOf nodes W0 heap0 ps0))
    (hroom : (recF g)^[gs.length] (load W0 heap0 ps0) + 2 ≤ Usize.max) :
    eval.query.world.World.astep_loop0 W0.ctx.program W0.ctx.annotations W0.ctx.tables
      W0.ctx.request W0.kind W0.rows_limit W0.depth_limit W0.table W0.canon W0.swaps W0.finished
      W0.waiting W0.asked W0.wanted W0.runs W0.gives W0.classes W0.reached W0.renamer W0.depths
      W0.globals W0.global_sets heap0 reps0 asked 0#usize
      ⦃ Ask0Post nodes w wid T g W0 heap0 ps0 gs ⦄ := by
  have hF := grows_recF hg
  obtain ⟨B, hB⟩ : ∃ B, B = (recF g)^[gs.length] (load W0 heap0 ps0) := ⟨_, rfl⟩
  rw [← hB] at hroom
  have hlen : asked.val.length = gs.length := hgs.length_eq
  unfold eval.query.world.World.astep_loop0
  apply loop.spec_decr_nat
    (measure := fun q => gs.length + 1 - (wx q).2.2.val)
    (inv := Ask0Inv nodes w wid T g W0 heap0 ps0 gs)
  · rintro x ⟨W1, heap1, ps1, reps1, i, rfl, hi, hS1, hcs1, hl1, hrr1, hfin1, hff1⟩
    dsimp only [tup]
    unfold eval.query.world.World.astep_loop0.body
    have hlB : load W1 heap1 ps1 ≤ B := hl1.trans (hB ▸ iterate_le_iterate hF hi _)
    by_cases hlt : i < alloc.vec.Vec.len asked
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < gs.length := by
        have : i.val < asked.val.length := by simpa using hlt
        omega
      obtain ⟨p, ρ, hpa, hρ, hpρ⟩ := forall₂_getElem?_both hgs (i := i.val) (by omega)
      rw [alloc.vec.Vec.index_slice_index, (vec_index_usize_eq_ok_iff _ _ _).mpr hpa, bind_ok]
      have hp1 : PlaceRep nodes heap1 p ρ := placeRep_mono (nodesMono_refl nodes) hS1.1.ext hpρ
      have hrF : recF g (load W1 heap1 ps1) ≤ (recF g)^[i.val + 1] (load W0 heap0 ps0) := by
        rw [Function.iterate_succ_apply']; exact hF.1 hl1
      have hrB : (recF g)^[i.val + 1] (load W0 heap0 ps0) ≤ B :=
        hB ▸ iterate_le_iterate hF (show i.val + 1 ≤ gs.length by omega) _
      step with rep_F hR hS1.1.wf hS1.1.rep hp1 (by omega) as
        ⟨r2, W2, heap2, ps2, hS2, hmem2, hl2, hok, herr, hfo, hcs⟩
      -- the place is finished from the start
      obtain ⟨ρ', j, hp', hj, hfj⟩ := hfin p (List.mem_of_getElem? hpa)
      have hρρ : ρ' = ρ := placeRep_eq hp' hpρ
      subst hρρ
      have hS12 := hS1.trans hS2
      have hfj2 : W2.finished.val[j]? = some true := hS12.keepsR.1.1.1 j hfj
      have hj2 : ps2[j]? = some ρ' := getElem?_of_prefix hS12.1.pre hj
      cases r2 with
      | Err x =>
        exact absurd ((herr x rfl).2) (not_unfin hj2 hfj2)
      | Ok r3 =>
        obtain ⟨a, hra, haF⟩ := hok r3 rfl
        simp only
        have hext : HeapExtends heap1 heap2 := hS2.1.ext
        have hnd1 : ps1.Nodup := hS1.1.rep.table.2.1
        have hnd2 : ps2.Nodup := hS2.1.rep.table.2.1
        have hagree : ∀ σ ∈ gs.take i.val, recOf nodes W2 heap2 ps2 σ = recOf nodes W1 heap1 ps1 σ := by
          intro σ hσ
          obtain ⟨b, hb⟩ := hfin1 σ hσ
          exact (recOf_stable hS2.keepsR hext hS2.1.pre hnd1 hnd2 hb).2
        have hrr2 : QuerySearch.ReadRepsRep nodes heap2 reps1 (gs.take i.val)
            (recOf nodes W2 heap2 ps2) :=
          readRepsRep_congr (QuerySearch.readRepsRep_mono hext hrr1) hagree
        have hra' : RepRep nodes heap2 r3 (recOf nodes W2 heap2 ps2 ρ').rep := by
          rw [recOf_eq hnd2 haF]; exact hra
        have hp2 : PlaceRep nodes heap2 p ρ' := placeRep_mono (nodesMono_refl nodes) hext hp1
        have hglen : (gs.take i.val).length + 2 ≤ Usize.max := by
          have : (gs.take i.val).length ≤ ps2.length := by
            have hsub : gs.take i.val ⊆ ps2 := fun σ hσ => by
              obtain ⟨b, k, r, hk, -⟩ := (hfin1 σ hσ)
              exact (List.mem_of_getElem? (getElem?_of_prefix hS2.1.pre hk))
            exact List.Nodup.length_le_of_subset (List.Nodup.sublist (List.take_sublist _ _) hnd) hsub
          have : ps2.length ≤ load W2 heap2 ps2 := by unfold load; omega
          omega
        step with readReps_give_spec hwe hS2.1.wf hrr2 hp2 (nodup_not_mem_take hnd hρ) hra' hglen
          as ⟨reps2, hrr3⟩
        simp only [lift, bind_ok]
        have hgsB : gs.length ≤ B := by
          have h1 : gs.length ≤ ps0.length := by
            have hsub : gs ⊆ ps0 := fun σ hσ => by
              obtain ⟨k, hk⟩ := List.getElem?_of_mem hσ
              obtain ⟨q, hq, hqσ⟩ := Lists.forall₂_getElem?_right hgs hk
              obtain ⟨σ', k', hq', hk', -⟩ := hfin q (List.mem_of_getElem? hq)
              rw [placeRep_eq hqσ hq'] 
              exact List.mem_of_getElem? hk'
            exact List.Nodup.length_le_of_subset hnd hsub
          have h2 : ps0.length ≤ load W0 heap0 ps0 := by unfold load; omega
          have h3 := iterate_le_iterate hF (Nat.zero_le gs.length) (load W0 heap0 ps0)
          simp only [Function.iterate_zero, id] at h3
          omega
        obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
        rw [hi2, bind_ok, spec_ok]
        have htake := take_succ_of hρ
        refine ⟨⟨{ W2 with gives := core.num.Usize.saturating_add W2.gives 1#usize }, heap2, ps2,
          reps2, i2, rfl, by simp at hi2v; omega, stpR_gives hS12 _, hcs hcs1, ?_, ?_, ?_, ?_⟩, ?_⟩
        · simp at hi2v; rw [hi2v]; show load W2 heap2 ps2 ≤ _; omega
        · simp at hi2v; rw [recOf_gives, hi2v, htake]; exact hrr3
        · simp at hi2v
          rw [hi2v, htake]
          intro σ hσ
          rcases List.mem_append.mp hσ with hσ | hσ
          · obtain ⟨b, hb⟩ := hfin1 σ hσ
            exact ⟨b, (recOf_stable hS2.keepsR hext hS2.1.pre hnd1 hnd2 hb).1⟩
          · simp only [List.mem_singleton] at hσ; subst hσ; exact ⟨a, haF⟩
        · intro k hk
          have hk1 := hff1 k hk
          have hkl : k < W2.finished.val.length := by
            have a1 := (List.getElem?_eq_some_iff.mp hk1).1
            have a2 := hS1.1.rep.finishedLen
            have a3 := hS2.1.rep.finishedLen
            have a4 := hS2.1.pre.length_le
            omega
          obtain ⟨b, e⟩ : ∃ b, W2.finished.val[k]? = some b := ⟨_, List.getElem?_eq_getElem hkl⟩
          show W2.finished.val[k]? = some false
          cases b with
          | false => exact e
          | true =>
            have hps := hfo k hk1 e
            have hkj : k = j := by
              have hkl' : k < ps2.length := (List.getElem?_eq_some_iff.mp hps).1
              exact (List.Nodup.getElem?_inj hkl' hnd2).mp (hps.trans hj2.symm)
            subst hkj
            rw [hfj] at hk
            cases hk
        · show gs.length + 1 - i2.val < gs.length + 1 - i.val
          simp at hi2v
          omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : i.val = gs.length := by
        have : ¬ i.val < asked.val.length := by simpa using hlt
        omega
      rw [hie, List.take_length] at hrr1 hfin1
      rw [hie] at hl1
      exact ⟨W1, heap1, ps1, reps1, rfl, hS1, hcs1, hl1, hrr1, hfin1, hff1⟩
  · refine ⟨W0, heap0, ps0, reps0, 0#usize, rfl, by simp, StpR.refl hw0 h0, hcs0, by simp,
      by simpa using hr0, by simp, fun j h => h⟩

/-! ## What `astep` keeps -/

/-- What `World::astep` keeps between two worlds: what `StpR` keeps, but for the places asked for
by the id `id`. -/
structure AStp (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key) (id : Nat)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (W' : eval.query.world.World) (heap' : eval.heap.Heap) (ps' : List Place) : Prop where
  ext : HeapExtends heap heap'
  wf : WfHeap nodes heap'
  ctx : W'.ctx = W.ctx
  keeps : Keeps W W'
  memo : MemoKeep W W'
  recs : RecKeep W W'
  asked : AskedKeep W W' (fun i => i ≠ id)
  classes : W'.classes = W.classes
  reached : W'.reached = W.reached
  pre : ps <+: ps'
  rep : WorldRep nodes heap' W' w wid ps' T

theorem AStp.refl {T : List Key} {id : Nat} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T) :
    AStp nodes w wid T id W heap ps W heap ps :=
  ⟨heapExtends_refl _, hw, rfl, keeps_refl W, MemoKeep.refl W, recKeep_same rfl, askedKeep_refl W _, rfl, rfl,
    List.prefix_refl _, h⟩

theorem AStp.trans {T : List Key} {id : Nat} {W W1 W2 : eval.query.world.World}
    {heap heap1 heap2 : eval.heap.Heap} {ps ps1 ps2 : List Place}
    (a : AStp nodes w wid T id W heap ps W1 heap1 ps1)
    (b : AStp nodes w wid T id W1 heap1 ps1 W2 heap2 ps2) :
    AStp nodes w wid T id W heap ps W2 heap2 ps2 :=
  ⟨heapExtends_trans a.ext b.ext, b.wf, b.ctx.trans a.ctx, keeps_trans a.keeps b.keeps, a.memo.trans b.memo,
    recKeep_trans a.recs a.keeps.1 b.recs, askedKeep_trans a.asked b.asked, b.classes.trans a.classes,
    b.reached.trans a.reached, a.pre.trans b.pre, b.rep⟩

theorem AStp.of_stpR {T : List Key} {id : Nat} {W W' : eval.query.world.World}
    {heap heap' : eval.heap.Heap} {ps ps' : List Place}
    (h : StpR nodes w wid T W heap ps W' heap' ps') : AStp nodes w wid T id W heap ps W' heap' ps' :=
  ⟨h.1.ext, h.1.wf, h.1.ctx, h.1.keeps.1.1, h.1.keeps.2.2, h.1.keeps.2.1, askedKeep_sub h.1.keeps.1.2 (fun _ _ => trivial),
    h.1.classes, h.1.reached, h.1.pre, h.1.rep⟩

/-- **`AStp` with the flags of the places decided and finished** (rd-run-26): every place finished
on the way was materialized (`FinMat`) and no place is decided (`NoDec`), as `StpF`. -/
structure AStpF (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key) (id : Nat)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (W' : eval.query.world.World) (heap' : eval.heap.Heap) (ps' : List Place) : Prop
    extends AStp nodes w wid T id W heap ps W' heap' ps' where
  fm : FinMat W W'
  nd : NoDec W W'

theorem AStpF.refl {T : List Key} {id : Nat} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T) :
    AStpF nodes w wid T id W heap ps W heap ps :=
  ⟨AStp.refl hw h, (keepsF_refl W).2.1, (keepsF_refl W).2.2⟩

theorem AStpF.trans {T : List Key} {id : Nat} {W W1 W2 : eval.query.world.World}
    {heap heap1 heap2 : eval.heap.Heap} {ps ps1 ps2 : List Place}
    (a : AStpF nodes w wid T id W heap ps W1 heap1 ps1)
    (b : AStpF nodes w wid T id W1 heap1 ps1 W2 heap2 ps2) :
    AStpF nodes w wid T id W heap ps W2 heap2 ps2 := by
  refine ⟨a.toAStp.trans b.toAStp, fun i hi => ?_, fun i c hc => a.nd i c (b.nd i c hc)⟩
  rcases b.fm i hi with h1 | ⟨c, hc, hne⟩
  · rcases a.fm i h1 with h2 | ⟨c, hc, hne⟩
    · exact Or.inl h2
    · exact Or.inr ⟨c, b.keeps.2.1 i c hc, hne⟩
  · exact Or.inr ⟨c, hc, hne⟩

theorem AStpF.of_stpF {T : List Key} {id : Nat} {W W' : eval.query.world.World}
    {heap heap' : eval.heap.Heap} {ps ps' : List Place}
    (h : StpF nodes w wid T W heap ps W' heap' ps') : AStpF nodes w wid T id W heap ps W' heap' ps' :=
  ⟨AStp.of_stpR h.toR, h.fm, h.nd⟩

/-- `FinMat` and `NoDec` read only `finished` and `canon`. -/
theorem finMat_wanted {W W' : eval.query.world.World} {v : alloc.vec.Vec eval.outcome.Place} :
    FinMat W { W' with wanted := v } ↔ FinMat W W' := Iff.rfl

theorem noDec_wanted {W W' : eval.query.world.World} {v : alloc.vec.Vec eval.outcome.Place} :
    NoDec W { W' with wanted := v } ↔ NoDec W W' := Iff.rfl

/-- The places asked for by the id `id` of `π`, which waits, with one more that `π` demands and
that they do not hold. -/
theorem worldRep_askPush {heap : eval.heap.Heap} {W : eval.query.world.World} {ps : List Place}
    {T : List Key} (h : WorldRep nodes heap W w wid ps T) {id : Usize} {π : Place}
    (hid : ps[id.val]? = some π) (hwt : W.waiting.val[id.val]? = some true)
    {v : alloc.vec.Vec eval.outcome.Place} (hv : W.asked.val[id.val]? = some v)
    {x : eval.outcome.Place} {ρ : Place} (hx : PlaceRep nodes heap x ρ) (hd : Demands w π ρ)
    (hn : x ∉ v.val) {v' : alloc.vec.Vec eval.outcome.Place} (hv' : v'.val = v.val ++ [x]) :
    WorldRep nodes heap { W with asked := alloc.vec.Vec.set W.asked id v' } w wid ps T := by
  have hl : id.val < W.asked.val.length := (List.getElem?_eq_some_iff.mp hv).1
  have hget : ∀ i, (alloc.vec.Vec.set W.asked id v').val[i]? =
      if i = id.val then some v' else W.asked.val[i]? := by
    intro i
    simp only [alloc.vec.Vec.set_val_eq]
    rw [List.getElem?_set]
    by_cases e : i = id.val
    · subst e; simp [hl]
    · simp [Ne.symm e, e]
  refine ⟨h.kind, h.table, h.canonLen, h.swapsLen, h.finishedLen, h.waitingLen, ?_, h.undecided,
    h.canon, h.finished, h.classes, h.reached, h.renamer, h.swapsLe, ?_, ?_, h.depths, h.rowsLimit,
    h.depthLimit, ?_, h.globals, h.finCanon, h.canonFin⟩
  · simp only [alloc.vec.Vec.set_val_eq, List.length_set]; exact h.askedLen
  · intro i σ u hσ hu p hp
    rw [hget] at hu
    split at hu
    · rename_i e
      subst e
      cases hu
      rw [hid] at hσ
      cases hσ
      rw [hv'] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact h.askedDem _ _ _ hid hv p hp
      · simp only [List.mem_singleton] at hp; subst hp; exact ⟨ρ, hx, hd⟩
    · exact h.askedDem i σ u hσ hu p hp
  · intro i u hw hf hu
    rw [hget] at hu
    split at hu
    · rename_i e
      subst e
      rw [hwt] at hw
      cases hw
    · exact h.askedFin i u hw hf hu
  · intro i u hu
    rw [hget] at hu
    split at hu
    · cases hu
      rw [hv']
      exact List.nodup_append.mpr ⟨h.askedNodup _ _ hv, List.nodup_singleton _,
        fun a ha b hb e => by simp only [List.mem_singleton] at hb; subst hb; subst e; exact hn ha⟩
    · exact h.askedNodup i u hu

/-- The push keeps what `astep` keeps. -/
theorem aStp_askPush {T : List Key} {heap : eval.heap.Heap} {W : eval.query.world.World}
    {ps : List Place} (hw : WfHeap nodes heap) {id : Usize}
    {v' : alloc.vec.Vec eval.outcome.Place}
    (h' : WorldRep nodes heap { W with asked := alloc.vec.Vec.set W.asked id v' } w wid ps T) :
    AStp nodes w wid T id.val W heap ps { W with asked := alloc.vec.Vec.set W.asked id v' } heap ps := by
  refine ⟨heapExtends_refl _, hw, rfl, keeps_same rfl rfl rfl rfl, MemoKeep.refl W, recKeep_same rfl, ?_, rfl, rfl,
    List.prefix_refl _, h'⟩
  intro i u hi hu
  show (alloc.vec.Vec.set W.asked id v').val[i]? = some u
  simp only [alloc.vec.Vec.set_val_eq]
  rw [List.getElem?_set]
  simp [Ne.symm hi, hu]

theorem aStp_gives {T : List Key} {id : Nat} {W0 W : eval.query.world.World}
    {heap0 heap : eval.heap.Heap} {ps0 ps : List Place}
    (h : AStp nodes w wid T id W0 heap0 ps0 W heap ps) (s : Usize) :
    AStp nodes w wid T id W0 heap0 ps0 { W with gives := s } heap ps :=
  ⟨h.ext, h.wf, h.ctx, h.keeps, h.memo, h.recs, h.asked, h.classes, h.reached, h.pre, worldRep_gives h.rep s⟩

/-! ## The inner loop of loop 1: the sets of the places the run needed -/

/-- The state of the inner loop after `j` of the places `needed` (`ns` as places of the model):
each pushed to the places asked for by `id`; those finished given (`oks`), the others `missing`,
each not finished. -/
abbrev NeedInv (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (g : Nat → Nat) (id : Usize) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap)
    (ps0 : List Place) (A : alloc.vec.Vec eval.outcome.Place) (gs : List Place)
    (needed : alloc.vec.Vec eval.outcome.Place) (ns : List Place)
    (x : WTup (eval.heap.Heap × eval.query.astep.ReadReps × alloc.vec.Vec eval.outcome.Place ×
      Usize)) : Prop :=
  ∃ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (reps : eval.query.astep.ReadReps) (missing : alloc.vec.Vec eval.outcome.Place) (j : Usize)
    (oks : List Place),
    x = tup W (heap, reps, missing, j) ∧ j.val ≤ ns.length ∧
    AStp nodes w wid T id.val W0 heap0 ps0 W heap ps ∧ CellsSmall heap ∧
    load W heap ps ≤ (recF g)^[j.val] (load W0 heap0 ps0) ∧
    (∃ v : alloc.vec.Vec eval.outcome.Place, W.asked.val[id.val]? = some v ∧
      v.val = A.val ++ needed.val.take j.val) ∧
    oks.Sublist (ns.take j.val) ∧
    QuerySearch.ReadRepsRep nodes heap reps (gs ++ oks) (recOf nodes W heap ps) ∧
    (∀ ρ ∈ gs ++ oks, ∃ a, FinRec nodes W heap ps ρ a) ∧
    (∀ (k : Nat) (p : eval.outcome.Place) (σ : Place), k < j.val → needed.val[k]? = some p →
      ns[k]? = some σ → p ∈ missing.val ∨ σ ∈ oks) ∧
    (∀ p ∈ missing.val, ∃ σ ∈ ns.take j.val, PlaceRep nodes heap p σ ∧
      ∃ k : Nat, ps[k]? = some σ ∧ W.finished.val[k]? = some false) ∧
    missing.val.length ≤ j.val

/-- What the inner loop gives: `NeedInv` with every place of `needed` done. -/
abbrev NeedPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (g : Nat → Nat) (id : Usize) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap)
    (ps0 : List Place) (A : alloc.vec.Vec eval.outcome.Place) (gs : List Place)
    (needed : alloc.vec.Vec eval.outcome.Place) (ns : List Place)
    (x : WTup (eval.heap.Heap × eval.query.astep.ReadReps × alloc.vec.Vec eval.outcome.Place)) :
    Prop :=
  ∃ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (reps : eval.query.astep.ReadReps) (missing : alloc.vec.Vec eval.outcome.Place)
    (oks : List Place),
    x = tup W (heap, reps, missing) ∧
    AStp nodes w wid T id.val W0 heap0 ps0 W heap ps ∧ CellsSmall heap ∧
    load W heap ps ≤ (recF g)^[ns.length] (load W0 heap0 ps0) ∧
    (∃ v : alloc.vec.Vec eval.outcome.Place, W.asked.val[id.val]? = some v ∧
      v.val = A.val ++ needed.val) ∧
    oks.Sublist ns ∧
    QuerySearch.ReadRepsRep nodes heap reps (gs ++ oks) (recOf nodes W heap ps) ∧
    (∀ ρ ∈ gs ++ oks, ∃ a, FinRec nodes W heap ps ρ a) ∧
    (∀ (k : Nat) (p : eval.outcome.Place) (σ : Place), needed.val[k]? = some p →
      ns[k]? = some σ → p ∈ missing.val ∨ σ ∈ oks) ∧
    (∀ p ∈ missing.val, ∃ σ ∈ ns, PlaceRep nodes heap p σ ∧
      ∃ k : Nat, ps[k]? = some σ ∧ W.finished.val[k]? = some false) ∧
    missing.val.length ≤ ns.length

/-- The length of a list of places whose places of the model, no two equal, are in `ps`. -/
theorem length_le_of_mem {xs ps : List Place} (hnd : xs.Nodup) (h : ∀ σ ∈ xs, σ ∈ ps) :
    xs.length ≤ ps.length :=
  List.Nodup.length_le_of_subset hnd h

theorem finRec_mem {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {ρ : Place} {a : ARec} (h : FinRec nodes W heap ps ρ a) : ρ ∈ ps := by
  obtain ⟨i, r, hi, -⟩ := h
  exact List.mem_of_getElem? hi

theorem finRec_fin {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {ρ : Place} {a : ARec} (h : FinRec nodes W heap ps ρ a) :
    ∃ i : Nat, ps[i]? = some ρ ∧ W.finished.val[i]? = some true := by
  obtain ⟨i, r, hi, hf, -⟩ := h
  exact ⟨i, hi, hf⟩

/-- A place not finished stays so when `rep` finishes only the id of another place. -/
theorem unfin_keep {W W' : eval.query.world.World} {ps ps' : List Place}
    (hp : ps <+: ps') (hlen : W'.finished.val.length = ps'.length) {σ ν : Place} (hne : σ ≠ ν)
    (hfo : ∀ i : Nat, W.finished.val[i]? = some false → W'.finished.val[i]? = some true →
      ps'[i]? = some ν)
    {k : Nat} (hk : ps[k]? = some σ) (hf : W.finished.val[k]? = some false) :
    ps'[k]? = some σ ∧ W'.finished.val[k]? = some false := by
  have hk' := getElem?_of_prefix hp hk
  refine ⟨hk', ?_⟩
  have hkl : k < W'.finished.val.length := by
    rw [hlen]; exact (List.getElem?_eq_some_iff.mp hk').1
  obtain ⟨b, e⟩ : ∃ b, W'.finished.val[k]? = some b := ⟨_, List.getElem?_eq_getElem hkl⟩
  cases b with
  | false => exact e
  | true =>
    have := hfo k hf e
    rw [hk'] at this
    cases this
    exact absurd rfl hne

/-- **The inner loop of loop 1 of `World::astep`**: each place the run needed is pushed to the
places asked for by `id` and given when it is finished, or else kept as missing. -/
theorem astep_need_spec (hR : RecallFSpec nodes w wid g) (hg : Grows g) (hwe : WfExprs nodes)
    {T : List Key} {W0 : eval.query.world.World} {heap0 : eval.heap.Heap} {ps0 : List Place}
    (hw0 : WfHeap nodes heap0) (h0 : WorldRep nodes heap0 W0 w wid ps0 T)
    (hcs0 : CellsSmall heap0) {id : Usize} {π : Place} (hid : ps0[id.val]? = some π)
    (hwt : W0.waiting.val[id.val]? = some true)
    {A : alloc.vec.Vec eval.outcome.Place} (hA : W0.asked.val[id.val]? = some A) {gs : List Place}
    (hgs : List.Forall₂ (PlaceRep nodes heap0) A.val gs)
    (hgf : ∀ ρ ∈ gs, ∃ a, FinRec nodes W0 heap0 ps0 ρ a)
    {reps0 : eval.query.astep.ReadReps}
    (hr0 : QuerySearch.ReadRepsRep nodes heap0 reps0 gs (recOf nodes W0 heap0 ps0))
    {needed : alloc.vec.Vec eval.outcome.Place} {ns : List Place}
    (hns : List.Forall₂ (PlaceRep nodes heap0) needed.val ns) (hnnd : ns.Nodup)
    (hnot : ∀ σ ∈ ns, σ ∉ gs) (hdem : ∀ σ ∈ ns, Demands w π σ)
    {missing0 : alloc.vec.Vec eval.outcome.Place} (hm0 : missing0.val = [])
    (hroom : (recF g)^[ns.length] (load W0 heap0 ps0) + 2 ≤ Usize.max) :
    eval.query.world.World.astep_loop1_loop0 W0.ctx.program W0.ctx.annotations W0.ctx.tables
      W0.ctx.request W0.kind W0.rows_limit W0.depth_limit W0.table W0.canon W0.swaps W0.finished
      W0.waiting W0.asked W0.wanted W0.runs W0.gives W0.classes W0.reached W0.renamer W0.depths
      W0.globals W0.global_sets heap0 id reps0 needed missing0 0#usize
      ⦃ NeedPost nodes w wid T g id W0 heap0 ps0 A gs needed ns ⦄ := by
  have hF := grows_recF hg
  obtain ⟨B, hB⟩ : ∃ B, B = (recF g)^[ns.length] (load W0 heap0 ps0) := ⟨_, rfl⟩
  rw [← hB] at hroom
  have hlen : needed.val.length = ns.length := hns.length_eq
  have hgnd : gs.Nodup := hr0.1.2.1
  unfold eval.query.world.World.astep_loop1_loop0
  apply loop.spec_decr_nat
    (measure := fun q => ns.length + 1 - (wx q).2.2.2.val)
    (inv := NeedInv nodes w wid T g id W0 heap0 ps0 A gs needed ns)
  · rintro x ⟨W1, heap1, ps1, reps1, miss1, j, oks, rfl, hj, hS1, hcs1, hl1, ⟨v, hv, hvv⟩,
      hsub1, hrr1, hfin1, hcov1, hmiss1, hml1⟩
    dsimp only [tup]
    unfold eval.query.world.World.astep_loop1_loop0.body
    have hlB : load W1 heap1 ps1 ≤ B := hl1.trans (hB ▸ iterate_le_iterate hF hj _)
    have hnd1 : ps1.Nodup := hS1.rep.table.2.1
    have hnlen := alloc.vec.Vec.len_ineq needed
    by_cases hlt : j < alloc.vec.Vec.len needed
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < ns.length := by
        have : j.val < needed.val.length := by simpa using hlt
        omega
      obtain ⟨p, σ, hpn, hσ, hpσ⟩ := forall₂_getElem?_both hns (i := j.val) (by omega)
      have hid1 : ps1[id.val]? = some π := getElem?_of_prefix hS1.pre hid
      have hwt1 : W1.waiting.val[id.val]? = some true := by
        obtain ⟨k, hk⟩ := hS1.keeps.2.2.1
        rw [hk]; exact getElem?_append_of hwt
      have hpσ1 : PlaceRep nodes heap1 p σ := placeRep_mono (nodesMono_refl nodes) hS1.ext hpσ
      have hσns : σ ∈ ns := List.mem_of_getElem? hσ
      have hσgs : σ ∉ gs := hnot σ hσns
      have hσtake : σ ∉ ns.take j.val := nodup_not_mem_take hnnd hσ
      -- the places of the model of `needed.take j` and their Rust places
      have hof : ∀ k p' τ, k < j.val → needed.val[k]? = some p' → ns[k]? = some τ →
          PlaceRep nodes heap1 p' τ := fun k p' τ _ hk hτ => by
        obtain ⟨τ', hτ', hr⟩ := Lists.forall₂_getElem?_left hns hk
        rw [hτ] at hτ'; cases hτ'
        exact placeRep_mono (nodesMono_refl nodes) hS1.ext hr
      have hpv : p ∉ v.val := by
        rw [hvv]
        intro hm
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨k, hk⟩ := List.getElem?_of_mem hm
          obtain ⟨τ, hτ, hr⟩ := Lists.forall₂_getElem?_left hgs hk
          have e : τ = σ := placeRep_eq hr hpσ
          subst e
          exact hσgs (List.mem_of_getElem? hτ)
        · obtain ⟨k, hk⟩ := List.getElem?_of_mem hm
          have hkj : k < j.val := by
            have := (List.getElem?_eq_some_iff.mp hk).1
            simp at this; omega
          rw [List.getElem?_take] at hk; simp only [hkj, ↓reduceIte] at hk
          obtain ⟨τ, hτ, hr⟩ := Lists.forall₂_getElem?_left hns hk
          have e : τ = σ := placeRep_eq hr hpσ
          subst e
          have hl : j.val < ns.length := hlt'
          have := (List.Nodup.getElem?_inj (by omega) hnnd).mp (hτ.trans hσ.symm)
          omega
      -- the places asked for are places of the table
      have hcov : ∀ τ ∈ gs ++ ns.take j.val, τ ∈ ps1 := by
        intro τ hτ
        rcases List.mem_append.mp hτ with hτ | hτ
        · obtain ⟨a, ha⟩ := hfin1 τ (List.mem_append_left _ hτ)
          exact finRec_mem ha
        · obtain ⟨k, hk⟩ := List.getElem?_of_mem hτ
          have hkj : k < j.val := by
            have := (List.getElem?_eq_some_iff.mp hk).1
            simp at this; omega
          rw [List.getElem?_take] at hk; simp only [hkj, ↓reduceIte] at hk
          obtain ⟨p', hp', hr⟩ := Lists.forall₂_getElem?_right hns hk
          rcases hcov1 k p' τ hkj hp' hk with hm | hm
          · obtain ⟨τ', -, hr', k', hk', -⟩ := hmiss1 p' hm
            have e : τ' = τ := placeRep_eq hr' (hof k p' τ hkj hp' hk)
            subst e
            exact List.mem_of_getElem? hk'
          · obtain ⟨a, ha⟩ := hfin1 τ (List.mem_append_right _ hm)
            exact finRec_mem ha
      have hgtnd : (gs ++ ns.take j.val).Nodup :=
        List.nodup_append.mpr ⟨hgnd, List.Nodup.sublist (List.take_sublist _ _) hnnd,
          fun a ha b hb e => by subst e; exact hnot a (List.mem_of_mem_take hb) ha⟩
      have hps1B : ps1.length ≤ B := by
        have : ps1.length ≤ load W1 heap1 ps1 := by unfold load; omega
        omega
      have hvl : v.val.length < Usize.max := by
        have h1 := List.Nodup.length_le_of_subset hgtnd hcov
        have h2 : v.val.length = gs.length + (ns.take j.val).length := by
          rw [hvv, List.length_append, List.length_take, List.length_take, hgs.length_eq, hlen]
        simp only [List.length_append] at h1
        omega
      obtain ⟨v8, hv8, hv8v⟩ := vpush_ok v p hvl
      simp only [vec_index_mut_ok hv, vec_index_ok hpn, bind_ok]
      show (do
        let v8 ← alloc.vec.Vec.push v p
        _) ⦃ _ ⦄
      simp only [hv8, bind_ok]
      have hW' := worldRep_askPush hS1.rep hid1 hwt1 hv hpσ1 (hdem σ hσns) hpv hv8v
      have hA' := aStp_askPush hS1.wf hW'
      have hrF : recF g (load W1 heap1 ps1) ≤ (recF g)^[j.val + 1] (load W0 heap0 ps0) := by
        rw [Function.iterate_succ_apply']; exact hF.1 hl1
      have hrB : (recF g)^[j.val + 1] (load W0 heap0 ps0) ≤ B :=
        hB ▸ iterate_le_iterate hF (show j.val + 1 ≤ ns.length by omega) _
      step with rep_F hR hS1.wf hW' hpσ1 (show recF g (load W1 heap1 ps1) + 2 ≤ Usize.max by omega)
        as ⟨r2, W2, heap2, ps2, hS2, hmem2, hl2, hok, herr, hfo, hcs⟩
      have hS12 := (hS1.trans hA').trans (AStp.of_stpR hS2)
      have hext : HeapExtends heap1 heap2 := hS2.1.ext
      have hnd2 : ps2.Nodup := hS2.1.rep.table.2.1
      have hidl : id.val < W1.asked.val.length := (List.getElem?_eq_some_iff.mp hv).1
      have hask2 : W2.asked.val[id.val]? = some v8 := by
        refine hS2.1.keeps.1.2 id.val v8 trivial ?_
        show (alloc.vec.Vec.set W1.asked id v8).val[id.val]? = some v8
        simp [alloc.vec.Vec.set_val_eq, hidl]
      have hagree : ∀ ρ ∈ gs ++ oks, recOf nodes W2 heap2 ps2 ρ = recOf nodes W1 heap1 ps1 ρ := by
        intro ρ hρ
        obtain ⟨b, hb⟩ := hfin1 ρ hρ
        exact (recOf_stable hS2.keepsR hext hS2.1.pre hnd1 hnd2 hb).2
      have hfin2 : ∀ ρ ∈ gs ++ oks, ∃ a, FinRec nodes W2 heap2 ps2 ρ a := by
        intro ρ hρ
        obtain ⟨b, hb⟩ := hfin1 ρ hρ
        exact ⟨b, (recOf_stable hS2.keepsR hext hS2.1.pre hnd1 hnd2 hb).1⟩
      have hrr2 : QuerySearch.ReadRepsRep nodes heap2 reps1 (gs ++ oks)
          (recOf nodes W2 heap2 ps2) :=
        readRepsRep_congr (QuerySearch.readRepsRep_mono hext hrr1) hagree
      have htakeN := take_succ_of hpn
      have htakeS := take_succ_of hσ
      have hl2' : load W2 heap2 ps2 ≤ (recF g)^[j.val + 1] (load W0 heap0 ps0) :=
        le_trans hl2 hrF
      have hmissK : ∀ p' ∈ miss1.val, ∃ τ ∈ ns.take (j.val + 1), PlaceRep nodes heap2 p' τ ∧
          ∃ k : Nat, ps2[k]? = some τ ∧ W2.finished.val[k]? = some false := by
        intro p' hp'
        obtain ⟨τ, hτ, hr, k, hk, hfk⟩ := hmiss1 p' hp'
        have hne : τ ≠ σ := fun e => hσtake (e ▸ hτ)
        obtain ⟨hk2, hf2⟩ := unfin_keep (W := { W1 with asked := alloc.vec.Vec.set W1.asked id v8 })
          hS2.1.pre hS2.1.rep.finishedLen hne hfo hk hfk
        exact ⟨τ, by rw [htakeS]; exact List.mem_append_left _ hτ,
          placeRep_mono (nodesMono_refl nodes) hext hr, k, hk2, hf2⟩
      obtain ⟨j2, hj2, hj2v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; omega)
      have hj2' : j2.val = j.val + 1 := by simpa using hj2v
      cases r2 with
      | Ok r3 =>
        obtain ⟨a, hra, haF⟩ := hok r3 rfl
        simp only
        have hra' : RepRep nodes heap2 r3 (recOf nodes W2 heap2 ps2 σ).rep := by
          rw [recOf_eq hnd2 haF]; exact hra
        have hp2 : PlaceRep nodes heap2 p σ := placeRep_mono (nodesMono_refl nodes) hext hpσ1
        have hσo : σ ∉ gs ++ oks := by
          intro hm
          rcases List.mem_append.mp hm with hm | hm
          · exact hσgs hm
          · exact hσtake (hsub1.subset hm)
        have hgonnd : (gs ++ oks).Nodup :=
          List.Nodup.sublist (List.Sublist.append_left hsub1 gs) (List.Nodup.sublist
            (List.Sublist.append (List.Sublist.refl _) (List.Sublist.refl _)) hgtnd)
        have hglen : (gs ++ oks).length + 2 ≤ Usize.max := by
          have h1 := List.Nodup.length_le_of_subset hgonnd
            (fun ρ hρ => finRec_mem (hfin2 ρ hρ).choose_spec)
          have : ps2.length ≤ load W2 heap2 ps2 := by unfold load; omega
          omega
        step with readReps_give_spec hwe hS2.1.wf hrr2 hp2 hσo hra' hglen as ⟨reps2, hrr3⟩
        simp only [lift, bind_ok, hj2]
        rw [spec_ok]
        refine ⟨⟨{ W2 with gives := core.num.Usize.saturating_add W2.gives 1#usize }, heap2, ps2,
          reps2, miss1, j2, oks ++ [σ], rfl, by omega, aStp_gives hS12 _, hcs hcs1,
          by rw [hj2']; exact hl2', ⟨v8, hask2, by rw [hj2', hv8v, hvv, htakeN]; simp⟩,
          by rw [hj2', htakeS]; exact hsub1.append (List.Sublist.refl _),
          by rw [recOf_gives, ← List.append_assoc]; exact hrr3, ?_, ?_, ?_, by omega⟩, ?_⟩
        · intro ρ hρ
          rw [← List.append_assoc] at hρ
          rcases List.mem_append.mp hρ with hρ | hρ
          · exact hfin2 ρ hρ
          · simp only [List.mem_singleton] at hρ; subst hρ; exact ⟨a, haF⟩
        · intro k p' τ hk hp' hτ
          rw [hj2'] at hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
          · rcases hcov1 k p' τ hk hp' hτ with h | h
            · exact Or.inl h
            · exact Or.inr (List.mem_append_left _ h)
          · rw [hσ] at hτ; cases hτ
            exact Or.inr (List.mem_append_right _ (List.mem_singleton_self _))
        · intro p' hp'
          rw [hj2']
          exact hmissK p' hp'
        · show ns.length + 1 - j2.val < ns.length + 1 - j.val
          omega
      | Err x =>
        obtain ⟨rfl, hu⟩ := herr x rfl
        simp only
        have hml : miss1.val.length < Usize.max := by omega
        obtain ⟨m2, hm2, hm2v⟩ := vpush_ok miss1 x hml
        simp only [hm2, bind_ok, hj2]
        show (ok (cont (tup W2 (heap2, reps1, m2, j2))) : Result _) ⦃ _ ⦄
        rw [spec_ok]
        refine ⟨⟨W2, heap2, ps2, reps1, m2, j2, oks, rfl, by omega, hS12, hcs hcs1,
          by rw [hj2']; exact hl2', ⟨v8, hask2, by rw [hj2', hv8v, hvv, htakeN]; simp⟩,
          by rw [hj2', htakeS]; exact hsub1.trans (List.sublist_append_left _ _),
          hrr2, hfin2, ?_, ?_, by rw [hm2v, hj2']; simp; omega⟩, ?_⟩
        · intro k p' τ hk hp' hτ
          rw [hj2'] at hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
          · rcases hcov1 k p' τ hk hp' hτ with h | h
            · exact Or.inl (by rw [hm2v]; exact List.mem_append_left _ h)
            · exact Or.inr h
          · rw [hpn] at hp'; cases hp'
            exact Or.inl (by rw [hm2v]; exact List.mem_append_right _ (List.mem_singleton_self _))
        · intro p' hp'
          rw [hm2v] at hp'
          rw [hj2']
          rcases List.mem_append.mp hp' with hp' | hp'
          · exact hmissK p' hp'
          · simp only [List.mem_singleton] at hp'
            subst hp'
            obtain ⟨k, hk⟩ := List.getElem?_of_mem hmem2
            exact ⟨σ, by rw [htakeS]; exact List.mem_append_right _ (List.mem_singleton_self _),
              placeRep_mono (nodesMono_refl nodes) hext hpσ1, k, hk, hu k hk⟩
        · show ns.length + 1 - j2.val < ns.length + 1 - j.val
          omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : j.val = ns.length := by
        have : ¬ j.val < needed.val.length := by simpa using hlt
        omega
      have hie' : j.val = needed.val.length := by omega
      refine ⟨W1, heap1, ps1, reps1, miss1, oks, rfl, hS1, hcs1, by rw [← hie]; exact hl1,
        ⟨v, hv, by rw [hvv, hie', List.take_length]⟩, by rw [hie, List.take_length] at hsub1; exact hsub1,
        hrr1, hfin1, fun k p' τ hp' hτ => hcov1 k p' τ ?_ hp' hτ, ?_, by omega⟩
      · have := (List.getElem?_eq_some_iff.mp hp').1; omega
      · intro p' hp'
        obtain ⟨τ, hτ, h⟩ := hmiss1 p' hp'
        exact ⟨τ, List.mem_of_mem_take hτ, h⟩
  · refine ⟨W0, heap0, ps0, reps0, missing0, 0#usize, [], rfl, by simp, AStp.refl hw0 h0, hcs0,
      by simp, ⟨A, hA, by simp⟩, by simp, by simpa using hr0, by simpa using hgf, ?_, ?_, ?_⟩
    · intro k p σ hk; simp at hk
    · intro p hp; rw [hm0] at hp; cases hp
    · rw [hm0]; simp

/-! ## Loop 1: the runs of the abstract step -/

/-- The load after one run of the abstract step (the heap grows by `ga` of the heap and the places
given, which are at most the places of the table). -/
def runG (ga : Nat → Nat) (n : Nat) : Nat := ga (2 * n) + n

/-- The load after one round: a run, then the places it needed recalled. -/
def roundH (g ga : Nat → Nat) (n : Nat) : Nat := recF g (runG ga n)

theorem grows_runG {ga : Nat → Nat} (hga : Grows ga) : Grows (runG ga) := by
  refine ⟨fun a b hab => ?_, fun n => ?_⟩
  · have := hga.1 (show 2 * a ≤ 2 * b by omega)
    unfold runG; omega
  · unfold runG; omega

theorem grows_roundH {ga : Nat → Nat} (hg : Grows g) (hga : Grows ga) : Grows (roundH g ga) := by
  have hR := grows_recF hg
  have hG := grows_runG hga
  refine ⟨fun a b hab => hR.1 (hG.1 hab), fun n => (hG.2 n).trans (hR.2 _)⟩

/-- `m ≥ 1` recalls after a run are within `m` rounds. -/
theorem recF_iter_le {ga : Nat → Nat} (hg : Grows g) (hga : Grows ga) :
    ∀ (m : Nat) (y : Nat), (recF g)^[m + 1] (runG ga y) ≤ (roundH g ga)^[m + 1] y
  | 0, y => le_refl _
  | m + 1, y => by
    have hR := grows_recF hg
    have hG := grows_runG hga
    have ih := recF_iter_le hg hga m y
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (f := roundH g ga)]
    exact (hR.1 ih).trans (hR.1 (hG.2 _))

/-- A world of the model with the counters and the depths of a run of the abstract step. -/
theorem worldRep_run {heap : eval.heap.Heap} {W : eval.query.world.World} {ps : List Place}
    {T : List Key} (h : WorldRep nodes heap W w wid ps T) (s : Usize)
    {dt : eval.query.table.DepthTable} (hd : DepthRep nodes heap dt) :
    WorldRep nodes heap { W with runs := s, depths := dt } w wid ps T :=
  ⟨h.kind, h.table, h.canonLen, h.swapsLen, h.finishedLen, h.waitingLen, h.askedLen, h.undecided,
    h.canon, h.finished, h.classes, h.reached, h.renamer, h.swapsLe, h.askedDem, h.askedFin,
    hd, h.rowsLimit, h.depthLimit, h.askedNodup, h.globals, h.finCanon, h.canonFin⟩

/-- The places given cover the places needed when none is missing. -/
theorem oks_eq {needed : List eval.outcome.Place} {ns oks : List Place}
    (hlen : needed.length = ns.length) (hnd : ns.Nodup) (hsub : oks.Sublist ns)
    (hcov : ∀ (k : Nat) (p : eval.outcome.Place) (σ : Place), needed[k]? = some p →
      ns[k]? = some σ → p ∈ ([] : List eval.outcome.Place) ∨ σ ∈ oks) : oks = ns := by
  have hsubset : ns ⊆ oks := by
    intro σ hσ
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hσ
    have hkl : k < needed.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hk).1
    rcases hcov k _ σ (List.getElem?_eq_getElem hkl) hk with h | h
    · cases h
    · exact h
  exact hsub.eq_of_length_le (List.Nodup.length_le_of_subset hnd hsubset)

theorem forall₂_placeRep_fun {heap : eval.heap.Heap} {xs : List eval.outcome.Place}
    {ys zs : List Place} (h : List.Forall₂ (PlaceRep nodes heap) xs ys)
    (h' : List.Forall₂ (PlaceRep nodes heap) xs zs) : ys = zs := by
  induction h generalizing zs with
  | nil => cases h'; rfl
  | cons hr _ ih =>
    cases h' with
    | cons hr' t' => rw [placeRep_eq hr hr', ih t']

theorem extend_places_spec (v : alloc.vec.Vec eval.outcome.Place) (s : Slice eval.outcome.Place)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice eval.outcome.Place.Insts.CoreCloneClone v s
      ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  have hl : v.length + s.length ≤ Usize.max := by simpa using h
  simp only [hl, ↓reduceDIte]
  have hc := List.clone_spec (clone := eval.outcome.Place.Insts.CoreCloneClone.clone) (l := s.val)
    (fun x _ => rfl)
  refine spec_bind hc ?_
  intro s' hs'
  simp [hs'.1]

theorem le_recF (hg : Grows g) (n : Nat) : n + 1 ≤ recF g n := by
  have := recF_ge hg n
  nlinarith

theorem iterate_roundH_ge {ga : Nat → Nat} (hg : Grows g) (hga : Grows ga) :
    ∀ (k x : Nat), x + k ≤ (roundH g ga)^[k] x
  | 0, x => by simp
  | k + 1, x => by
    have ih := iterate_roundH_ge hg hga k x
    rw [Function.iterate_succ_apply']
    have h1 := le_recF hg (runG ga ((roundH g ga)^[k] x))
    have h2 := (grows_runG hga).2 ((roundH g ga)^[k] x)
    show x + (k + 1) ≤ recF g (runG ga _)
    omega

/-- The length of a list of places, no two equal, each in a finite set. -/
theorem length_le_card {xs : List Place} {F : Finset Place} (hnd : xs.Nodup) (h : ∀ σ ∈ xs, σ ∈ F) :
    xs.length ≤ F.card := by
  rw [← List.toFinset_card_of_nodup hnd]
  exact Finset.card_le_card fun σ hσ => h σ (List.mem_toFinset.mp hσ)

/-- What a state of loop 1 holds, by whether the run gave a result (`out`) or needs a place that
is not finished (`need`); `L` bounds the load at the start of the round with `gs` given. -/
def RunState (nodes : List ir.program.Node) (w : World) (g ga : Nat → Nat) (π : Place)
    (W0 : eval.query.world.World) (L : Nat) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) (reps : eval.query.astep.ReadReps) (gs : List Place)
    (Av : alloc.vec.Vec eval.outcome.Place) :
    Option eval.query.astep.AResult → Option eval.outcome.Place → Prop
  | none, none => W.wanted = W0.wanted ∧
      QuerySearch.ReadRepsRep nodes heap reps gs (recOf nodes W heap ps) ∧
      (∀ ρ ∈ gs, ∃ a, FinRec nodes W heap ps ρ a) ∧
      load W heap ps ≤ (roundH g ga)^[gs.length] L
  | some r, none => W.wanted = W0.wanted ∧ QueryAStep.AStepOk nodes w π heap r ∧
      (∀ ρ ∈ gs, ∃ a, FinRec nodes W heap ps ρ a) ∧
      load W heap ps ≤ runG ga ((roundH g ga)^[gs.length] L)
  | _, some x => (∃ σ, PlaceRep nodes heap x σ ∧ Demands w π σ ∧ Unfin W ps σ) ∧
      (∀ y ∈ W.wanted.val, ∃ σ', PlaceRep nodes heap y σ' ∧ Demands w π σ') ∧
      W.wanted.val.length ≤ (roundH g ga)^[gs.length] L ∧
      FinOr nodes heap W ps Av.val (x :: W.wanted.val) ∧
      load W heap ps ≤ (roundH g ga)^[gs.length] L

/-- The state of loop 1 of `astep`: the world kept but for the places asked for by `id` (and the
places wanted, which it sets when it stops), the places asked for by `id` are those given (`gs`),
each demanded by `π`, no two equal, and `RunState`. -/
abbrev Run1Inv (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (g ga : Nat → Nat) (id : Usize) (π : Place) (W0 : eval.query.world.World)
    (heap0 : eval.heap.Heap) (ps0 : List Place)
    (x : WTup (eval.heap.Heap × eval.query.astep.ReadReps ×
      Option eval.query.astep.AResult × Option eval.outcome.Place)) : Prop :=
  ∃ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (reps : eval.query.astep.ReadReps) (out : Option eval.query.astep.AResult)
    (need : Option eval.outcome.Place) (gs : List Place) (Av : alloc.vec.Vec eval.outcome.Place),
    x = tup W (heap, reps, out, need) ∧
    AStp nodes w wid T id.val W0 heap0 ps0 { W with wanted := W0.wanted } heap ps ∧
    CellsSmall heap ∧ W.asked.val[id.val]? = some Av ∧
    List.Forall₂ (PlaceRep nodes heap) Av.val gs ∧ gs.Nodup ∧ (∀ ρ ∈ gs, Demands w π ρ) ∧
    RunState nodes w g ga π W0 (load W0 heap0 ps0) W heap ps reps gs Av out need

/-- What loop 1 gives: a state with a result or a place needed. -/
abbrev Run1Post (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (g ga : Nat → Nat) (id : Usize) (π : Place) (W0 : eval.query.world.World)
    (heap0 : eval.heap.Heap) (ps0 : List Place)
    (x : WTup (eval.heap.Heap × Option eval.query.astep.AResult × Option eval.outcome.Place)) :
    Prop :=
  ∃ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (reps : eval.query.astep.ReadReps) (out : Option eval.query.astep.AResult)
    (need : Option eval.outcome.Place) (gs : List Place) (Av : alloc.vec.Vec eval.outcome.Place),
    x = tup W (heap, out, need) ∧ (out.isSome ∨ need.isSome) ∧
    AStp nodes w wid T id.val W0 heap0 ps0 { W with wanted := W0.wanted } heap ps ∧
    CellsSmall heap ∧ W.asked.val[id.val]? = some Av ∧
    List.Forall₂ (PlaceRep nodes heap) Av.val gs ∧ gs.Nodup ∧ (∀ ρ ∈ gs, Demands w π ρ) ∧
    RunState nodes w g ga π W0 (load W0 heap0 ps0) W heap ps reps gs Av out need

/-- The measure of loop 1: two for each place that `π` demands and is not asked for yet, one more
while it runs. -/
def runMeasure (K : Nat) (id : Usize)
    (q : WTup (eval.heap.Heap × eval.query.astep.ReadReps ×
      Option eval.query.astep.AResult × Option eval.outcome.Place)) : Nat :=
  match (wx q).2.2.1, (wx q).2.2.2 with
  | none, none =>
    2 * (K + 1 - (match q.2.2.2.2.2.2.2.2.2.2.2.2.1.val[id.val]? with
      | some v => v.val.length
      | none => 0)) + 1
  | _, _ => 0

theorem runMeasure_run (K : Nat) (id : Usize) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {reps : eval.query.astep.ReadReps}
    {v : alloc.vec.Vec eval.outcome.Place} (h : W.asked.val[id.val]? = some v) :
    runMeasure K id (tup W (heap, reps, none, none)) = 2 * (K + 1 - v.val.length) + 1 := by
  simp [runMeasure, wx, tup, h]

theorem runMeasure_out (K : Nat) (id : Usize) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (reps : eval.query.astep.ReadReps) (r : eval.query.astep.AResult)
    (n : Option eval.outcome.Place) :
    runMeasure K id (tup W (heap, reps, some r, n)) = 0 := by
  simp [runMeasure, wx, tup]

theorem runMeasure_need (K : Nat) (id : Usize) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (reps : eval.query.astep.ReadReps) (x : eval.outcome.Place) :
    runMeasure K id (tup W (heap, reps, none, some x)) = 0 := by
  simp [runMeasure, wx, tup]

theorem with_wanted_self {W : eval.query.world.World} {x : alloc.vec.Vec eval.outcome.Place}
    (h : W.wanted = x) : { W with wanted := x } = W := by
  cases W; cases h; rfl

theorem aStp_wanted {T : List Key} {id : Nat} {W0 W : eval.query.world.World}
    {heap0 heap : eval.heap.Heap} {ps0 ps : List Place}
    (h : AStp nodes w wid T id W0 heap0 ps0 W heap ps) {x : alloc.vec.Vec eval.outcome.Place}
    (hw : W.wanted = x) : AStp nodes w wid T id W0 heap0 ps0 { W with wanted := x } heap ps := by
  rw [with_wanted_self hw]; exact h

theorem aStp_rewanted {T : List Key} {id : Nat} {W0 W : eval.query.world.World}
    {heap0 heap : eval.heap.Heap} {ps0 ps : List Place}
    (h : AStp nodes w wid T id W0 heap0 ps0 W heap ps) {x : alloc.vec.Vec eval.outcome.Place}
    (hw : W.wanted = x) (v : alloc.vec.Vec eval.outcome.Place) :
    AStp nodes w wid T id W0 heap0 ps0 { { W with wanted := v } with wanted := x } heap ps := by
  cases W; cases hw; exact h

/-- A run of the abstract step: the heap grows, the counter of runs and the depths change. -/
theorem aStp_run {T : List Key} {id : Nat} {W : eval.query.world.World}
    {heap heap' : eval.heap.Heap} {ps : List Place} (hw : WfHeap nodes heap')
    (he : HeapExtends heap heap') (h : WorldRep nodes heap W w wid ps T) (s : Usize)
    {dt : eval.query.table.DepthTable} (hd : DepthRep nodes heap' dt) :
    AStp nodes w wid T id W heap ps { W with runs := s, depths := dt } heap' ps :=
  ⟨he, hw, rfl, keeps_same rfl rfl rfl rfl, MemoKeep.refl W, recKeep_same rfl, askedKeep_refl W _, rfl, rfl,
    List.prefix_refl _, worldRep_run (worldRep_mono he h) s hd⟩

/-- `m ≥ 1` recalls after a run in round `n` are within round `n + m`. -/
theorem iter_round {ga : Nat → Nat} (hg : Grows g) (hga : Grows ga) {m n L z : Nat} (hm : 1 ≤ m)
    (hz : z ≤ runG ga ((roundH g ga)^[n] L)) : (recF g)^[m] z ≤ (roundH g ga)^[n + m] L := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h1 := ((grows_recF hg).1.iterate (m' + 1)) hz
  have h2 := recF_iter_le hg hga m' ((roundH g ga)^[n] L)
  rw [← Function.iterate_add_apply, Nat.add_comm (m' + 1) n] at h2
  exact h1.trans h2

/-- **Loop 1 of `World::astep`**: runs of the abstract step at `π` until one gives a result or
needs a place that is not finished; after a run that needs only finished places, their sets are
given and the next run has them. -/
theorem astep_loop1_spec (hR : RecallFSpec nodes w wid g) (hg : Grows g) {ga : Nat → Nat}
    (hga : Grows ga) (hwe : WfExprs nodes) {Ann : Annotations} {T : List Key}
    {W0 : eval.query.world.World} {heap0 : eval.heap.Heap} {ps0 : List Place}
    (hAS : AbstractStepSpec nodes W0.ctx w Ann ga)
    (hw0 : WfHeap nodes heap0) (h0 : WorldRep nodes heap0 W0 w wid ps0 T)
    (hcs0 : CellsSmall heap0) (hreq : RequestRep heap0 W0.ctx.request w.ctx.req)
    {id : Usize} {π : Place} {p : eval.outcome.Place} (hid : ps0[id.val]? = some π)
    (hp : PlaceRep nodes heap0 p π) (hwt : W0.waiting.val[id.val]? = some true) (hreach : OutcomeReach.Reached w Ann π)
    {F : Finset Place} (hF : ∀ σ, Demands w π σ → σ ∈ F)
    {A0 : alloc.vec.Vec eval.outcome.Place} (hA0 : W0.asked.val[id.val]? = some A0)
    {gs0 : List Place} (hgs0 : List.Forall₂ (PlaceRep nodes heap0) A0.val gs0)
    (hgd0 : ∀ ρ ∈ gs0, Demands w π ρ) {reps0 : eval.query.astep.ReadReps}
    (hr0 : QuerySearch.ReadRepsRep nodes heap0 reps0 gs0 (recOf nodes W0 heap0 ps0))
    (hfin0 : ∀ ρ ∈ gs0, ∃ a, FinRec nodes W0 heap0 ps0 ρ a)
    (hroom : (roundH g ga)^[F.card + 1] (load W0 heap0 ps0) + 2 ≤ Usize.max) :
    eval.query.world.World.astep_loop1 W0.ctx.program W0.ctx.annotations W0.ctx.tables
      W0.ctx.request W0.kind W0.rows_limit W0.depth_limit W0.table W0.canon W0.swaps W0.finished
      W0.waiting W0.asked W0.wanted W0.runs W0.gives W0.classes W0.reached W0.renamer W0.depths
      W0.globals W0.global_sets heap0 p id reps0 none none
      ⦃ Run1Post nodes w wid T g ga id π W0 heap0 ps0 ⦄ := by
  have hH := grows_roundH hg hga
  have hRF := grows_recF hg
  unfold eval.query.world.World.astep_loop1
  apply loop.spec_decr_nat
    (measure := runMeasure F.card id)
    (inv := Run1Inv nodes w wid T g ga id π W0 heap0 ps0)
  · rintro x ⟨W, heap, ps, reps, out, need, gs, Av, rfl, hS, hcs, hAv, hgs, hgnd, hgd, hst⟩
    dsimp only [tup]
    unfold eval.query.world.World.astep_loop1.body
    cases out with
    | some r =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨W, heap, ps, reps, some r, need, gs, Av, rfl, Or.inl rfl, hS, hcs, hAv, hgs, hgnd,
        hgd, hst⟩
    | none =>
    cases need with
    | some x =>
      simp only [core.option.Option.is_none, Option.isNone_some, Option.isNone_none, Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨W, heap, ps, reps, none, some x, gs, Av, rfl, Or.inr rfl, hS, hcs, hAv, hgs, hgnd,
        hgd, hst⟩
    | none =>
    obtain ⟨hwW, hrr, hfin, hl⟩ := hst
    rw [with_wanted_self hwW] at hS
    simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, lift, bind_ok]
    have hnd : ps.Nodup := hS.rep.table.2.1
    have hgsK : gs.length ≤ F.card := length_le_card hgnd fun σ hσ => hF σ (hgd σ hσ)
    have hid1 : ps[id.val]? = some π := getElem?_of_prefix hS.pre hid
    have hwt1 : W.waiting.val[id.val]? = some true := by
      obtain ⟨k, hk⟩ := hS.keeps.2.2.1
      rw [hk]; exact getElem?_append_of hwt
    have hp1 : PlaceRep nodes heap p π := placeRep_mono (nodesMono_refl nodes) hS.ext hp
    have hreq1 : RequestRep heap W.ctx.request w.ctx.req := by
      rw [hS.ctx]; exact gv_requestRep_ext hS.ext hreq
    have hrep : ∀ ρ ∈ gs, ARec.Rep w ρ (recOf nodes W heap ps ρ) := by
      intro ρ hρ
      obtain ⟨a, ha⟩ := hfin ρ hρ
      obtain ⟨i, hi, hf⟩ := finRec_fin ha
      exact (finRec_of hS.rep hi hf).2
    have hgps : gs.length ≤ ps.length :=
      List.Nodup.length_le_of_subset hgnd (fun ρ hρ => finRec_mem (hfin ρ hρ).choose_spec)
    obtain ⟨y, hy⟩ : ∃ y, y = (roundH g ga)^[gs.length] (load W0 heap0 ps0) := ⟨_, rfl⟩
    rw [← hy] at hl
    have hlarg : heap.cells.val.length + kidsSum heap heap.cells.val.length + gs.length ≤
        2 * y := by
      have : heap.cells.val.length + kidsSum heap heap.cells.val.length + gs.length ≤
          2 * load W heap ps := by unfold load; omega
      omega
    have hga1 := hga.1 hlarg
    have hyK : roundH g ga y ≤ (roundH g ga)^[F.card + 1] (load W0 heap0 ps0) := by
      rw [hy, ← Function.iterate_succ_apply' (f := roundH g ga)]
      exact iterate_le_iterate hH (by omega) _
    have hrun : runG ga y ≤ roundH g ga y := hRF.2 _
    have hroomA : ga (heap.cells.val.length + kidsSum heap heap.cells.val.length + gs.length) +
        (alloc.vec.Vec.new eval.outcome.Place).val.length + 2 ≤ Usize.max := by
      have : ga (2 * y) ≤ runG ga y := by unfold runG; omega
      have h0 : (alloc.vec.Vec.new eval.outcome.Place).val.length = 0 := rfl
      omega
    have hAS' : AbstractStepSpec nodes W.ctx w Ann ga := by rw [hS.ctx]; exact hAS
    step with hAS' heap W.depths W.depth_limit reps gs (recOf nodes W heap ps) p π
      (alloc.vec.Vec.new _) hreq1 hS.wf hcs hS.rep.depths hS.rep.depthLimit hrr hrep hgd hp1
      hreach hroomA as ⟨r2, heap1, dt1, more, hP, hcl, hml, hEP⟩
    have herr2 := QueryAStep.astepErr_demanded hreach hP hEP
    obtain ⟨hext, hwf1, hcs1, hdr1, hErr, hOk⟩ := hP
    generalize core.num.Usize.saturating_add W.runs 1#usize = s1
    have hS1 := hS.trans (aStp_run hwf1 hext hS.rep s1 hdr1)
    have hgs1 : List.Forall₂ (PlaceRep nodes heap1) Av.val gs :=
      hgs.imp fun _ _ h => placeRep_mono (nodesMono_refl nodes) hext h
    have hl1 : load { W with runs := s1, depths := dt1 }
        heap1 ps ≤ runG ga y := by
      have : W.renamer.memo.entries.val.length + ps.length ≤ load W heap ps := by
        unfold load; omega
      show heap1.cells.val.length + kidsSum heap1 heap1.cells.val.length +
        W.renamer.memo.entries.val.length + ps.length ≤ ga (2 * y) + y
      omega
    have hmeas0 := runMeasure_run F.card id (heap := heap) (reps := reps) hAv
    cases r2 with
    | Ok r3 =>
      obtain ⟨-, hok⟩ := hOk r3 rfl
      simp only
      rw [spec_ok]
      refine ⟨⟨{ W with runs := s1, depths := dt1 },
        heap1, ps, reps, some r3, none, gs, Av, rfl, ?_, hcs1, hAv, hgs1, hgnd, hgd, hwW, hok,
        fun ρ hρ => ?_, by rw [← hy]; exact hl1⟩, ?_⟩
      · exact aStp_wanted hS1 hwW
      · obtain ⟨a, i, rr, hi, hf, hr, hra⟩ := hfin ρ hρ
        exact ⟨a, i, rr, hi, hf, hr, recordRep_mono hext hra⟩
      · show runMeasure F.card id (tup { W with runs := s1, depths := dt1 } (heap1, reps, some r3, none)) <
          runMeasure F.card id (tup W (heap, reps, none, none))
        rw [runMeasure_out, hmeas0]
        omega
    | Err q =>
      obtain ⟨σ, σs, hqσ, hdσ, hσs, hdσs, hnn⟩ := herr2 q rfl
      obtain ⟨σ', tl, σs', hqσ', hσ'gs, hmore, htl, hσs'gs, -⟩ := hErr q rfl
      have hnew : (alloc.vec.Vec.new eval.outcome.Place).val = [] := rfl
      rw [hnew, List.nil_append] at hmore
      rw [hnew, List.length_nil, List.drop_zero, hmore] at hσs
      rw [hnew, List.length_nil] at hml
      have e1 : σ' = σ := placeRep_eq hqσ' hqσ
      subst e1
      have e2 : σs' = σs := forall₂_placeRep_fun htl hσs
      subst e2
      obtain ⟨n1, hn1, hn1v⟩ := vpush_ok (alloc.vec.Vec.new eval.outcome.Place) q (by
        rw [hnew]; simp only [List.length_nil]; omega)
      simp only [hn1, bind_ok]
      have hderef : more.deref.val = more.val := by simp [alloc.vec.Vec.deref]
      have hxroom : n1.val.length + more.deref.val.length ≤ Usize.max := by
        rw [hderef, hn1v, hnew]
        have : ga (2 * y) ≤ runG ga y := by unfold runG; omega
        simp only [List.nil_append, List.length_singleton]
        omega
      step with extend_places_spec n1 more.deref hxroom as ⟨needed1, hneed1⟩
      rw [hderef, hn1v, hnew, List.nil_append] at hneed1
      have hns : List.Forall₂ (PlaceRep nodes heap1) needed1.val (σ' :: σs') := by
        rw [hneed1, hmore]; exact .cons hqσ htl
      have hnot : ∀ τ ∈ σ' :: σs', τ ∉ gs := by
        intro τ hτ
        rcases List.mem_cons.mp hτ with rfl | hτ
        · exact hσ'gs
        · exact hσs'gs τ hτ
      have hdem : ∀ τ ∈ σ' :: σs', Demands w π τ := by
        intro τ hτ
        rcases List.mem_cons.mp hτ with rfl | hτ
        · exact hdσ
        · exact hdσs τ hτ
      have hgnn : (gs ++ σ' :: σs').Nodup :=
        List.nodup_append.mpr ⟨hgnd, hnn, fun a ha b hb e => by subst e; exact hnot a hb ha⟩
      have hgn : (gs ++ σ' :: σs').length ≤ F.card := by
        refine length_le_card hgnn fun τ hτ => hF τ ?_
        rcases List.mem_append.mp hτ with hτ | hτ
        · exact hgd τ hτ
        · exact hdem τ hτ
      have hfin1 : ∀ ρ ∈ gs, ∃ a, FinRec nodes { W with runs := s1, depths := dt1 } heap1 ps ρ a := by
        intro ρ hρ
        obtain ⟨a, ha⟩ := hfin ρ hρ
        exact ⟨a, (recOf_stable (keepsR_refl W) hext (List.prefix_refl _) hnd hnd ha).1⟩
      have hr1 : QuerySearch.ReadRepsRep nodes heap1 reps gs
          (recOf nodes { W with runs := s1, depths := dt1 } heap1 ps) :=
        readRepsRep_congr (QuerySearch.readRepsRep_mono hext hrr) fun ρ hρ => by
          obtain ⟨a, ha⟩ := hfin ρ hρ
          exact (recOf_stable (keepsR_refl W) hext (List.prefix_refl _) hnd hnd ha).2
      have hbd : (recF g)^[(σ' :: σs').length]
          (load { W with runs := s1, depths := dt1 } heap1 ps) ≤
          (roundH g ga)^[(gs ++ σ' :: σs').length] (load W0 heap0 ps0) := by
        rw [List.length_append]
        exact iter_round hg hga (by simp) (by rw [← hy]; exact hl1)
      have hbK : (roundH g ga)^[(gs ++ σ' :: σs').length] (load W0 heap0 ps0) ≤
          (roundH g ga)^[F.card + 1] (load W0 heap0 ps0) :=
        iterate_le_iterate hH (by omega) _
      refine spec_bind (astep_need_spec hR hg hwe hwf1 hS1.rep hcs1 hid1 hwt1 hAv hgs1 hfin1 hr1 hns
        hnn hnot hdem rfl (le_trans (Nat.add_le_add_right (hbd.trans hbK) 2) hroom)) ?_
      rintro _ ⟨W3, heap3, ps3, reps3, miss, oks, rfl, hN, hcs3, hl3, ⟨v, hv, hvv⟩, hsub, hrr3,
        hfin3, hcov, hmiss, hmlen⟩
      show (do
        let b2 ← alloc.vec.Vec.is_empty miss
        if b2 = true then
          ok (cont (tup W3 (heap3, reps3, (none : Option eval.query.astep.AResult),
            (none : Option eval.outcome.Place))))
        else _) ⦃ _ ⦄
      simp only [alloc.vec.Vec.is_empty, bind_ok]
      have hS3 := hS1.trans hN
      have hwant3 : W3.wanted = W0.wanted := hS3.keeps.2.2.2
      have hext3 : HeapExtends heap heap3 := heapExtends_trans hext hN.ext
      have hnd3 : ps3.Nodup := hN.rep.table.2.1
      have hlen1 : needed1.val.length = (σ' :: σs').length := hns.length_eq
      have hgs3 : List.Forall₂ (PlaceRep nodes heap3) v.val (gs ++ σ' :: σs') := by
        rw [hvv]
        exact List.rel_append (hgs.imp fun _ _ h => placeRep_mono (nodesMono_refl nodes) hext3 h)
          (hns.imp fun _ _ h => placeRep_mono (nodesMono_refl nodes) hN.ext h)
      have hgd3 : ∀ ρ ∈ gs ++ σ' :: σs', Demands w π ρ := by
        intro τ hτ
        rcases List.mem_append.mp hτ with hτ | hτ
        · exact hgd τ hτ
        · exact hdem τ hτ
      have hl3' : load W3 heap3 ps3 ≤ (roundH g ga)^[(gs ++ σ' :: σs').length] (load W0 heap0 ps0) :=
        hl3.trans hbd
      have hvlen : v.val.length = gs.length + (σ' :: σs').length := by
        rw [hvv, List.length_append, hgs.length_eq, hlen1]
      by_cases hme : miss.val = []
      · have hz : alloc.vec.Vec.length miss = 0 := by simp [alloc.vec.Vec.length, hme]
        simp only [hz, decide_true, ↓reduceIte, spec_ok]
        have hoks : oks = σ' :: σs' := oks_eq hlen1 hnn hsub (by
          intro k p' τ hp' hτ; rw [← hme]; exact hcov k p' τ hp' hτ)
        subst hoks
        refine ⟨⟨W3, heap3, ps3, reps3, none, none, gs ++ σ' :: σs', v, rfl, aStp_wanted hS3 hwant3,
          hcs3, hv, hgs3, hgnn, hgd3, hwant3, hrr3, hfin3, hl3'⟩, ?_⟩
        show runMeasure F.card id (tup W3 (heap3, reps3, none, none)) <
          runMeasure F.card id (tup W (heap, reps, none, none))
        rw [runMeasure_run F.card id hv, hmeas0, hvlen]
        have := hgs.length_eq
        simp only [List.length_append, List.length_cons] at hgn ⊢
        omega
      · obtain ⟨x0, rest, hxr⟩ : ∃ x0 rest, miss.val = x0 :: rest := by
          cases h : miss.val with
          | nil => exact absurd h hme
          | cons a l => exact ⟨a, l, rfl⟩
        have hnz : ¬ alloc.vec.Vec.length miss = 0 := by simp [alloc.vec.Vec.length, hxr]
        simp only [hnz, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [(vec_index_usize_eq_ok_iff _ _ _).mpr (show miss.val[(0#usize).val]? = some x0 by
          simp [hxr]), bind_ok]
        have hix : alloc.vec.Vec.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice eval.outcome.Place) miss
            { start := 1#usize } = ok (Slice.drop miss.slice 1#usize) := by
          simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
          split
          · rfl
          · rename_i hb
            exfalso
            apply hb
            show (1#usize).val ≤ miss.val.length
            simp [hxr]
        rw [hix, bind_ok]
        refine spec_bind (alloc.slice.Slice.to_vec_spec _ _ (fun x _ => rfl)) ?_
        intro v14 hv14
        have hv14v : v14.val = rest := by
          have := congrArg Slice.val hv14
          show v14.slice.val = _
          rw [← this]
          simp
          show miss.val.tail = rest
          rw [hxr]; rfl
        rw [spec_ok]
        have hx0 : x0 ∈ miss.val := by rw [hxr]; exact List.mem_cons_self
        obtain ⟨τ0, hτ0, hr0', k0, hk0, hf0⟩ := hmiss x0 hx0
        refine ⟨⟨{ W3 with wanted := v14 }, heap3, ps3, reps3, none, some x0, gs ++ σ' :: σs', v,
          rfl, aStp_rewanted hS3 hwant3 v14, hcs3, hv, hgs3, hgnn, hgd3,
          ⟨τ0, hr0', hdem τ0 hτ0, unfin_of hnd3 hk0 hf0⟩, ?_, ?_, ?_, hl3'⟩, ?_⟩
        · intro y hy
          rw [hv14v] at hy
          obtain ⟨τ, hτ, hr, -⟩ := hmiss y (by rw [hxr]; exact List.mem_cons_of_mem _ hy)
          exact ⟨τ, hr, hdem τ hτ⟩
        · rw [hv14v]
          have h1 := iterate_roundH_ge hg hga (gs ++ σ' :: σs').length (load W0 heap0 ps0)
          have h2 : rest.length < miss.val.length := by rw [hxr]; simp
          simp only [List.length_append, List.length_cons] at h1 hmlen ⊢
          omega
        · intro p' hp'
          rw [hvv] at hp'
          rcases List.mem_append.mp hp' with hp' | hp'
          · obtain ⟨k, hk⟩ := List.getElem?_of_mem hp'
            obtain ⟨ρ, hρ, hr⟩ := Lists.forall₂_getElem?_left hgs hk
            obtain ⟨a, ha⟩ := hfin3 ρ (List.mem_append_left _ (List.mem_of_getElem? hρ))
            obtain ⟨i, hi, hfi⟩ := finRec_fin ha
            exact Or.inr ⟨ρ, i, placeRep_mono (nodesMono_refl nodes) hext3 hr, hi, hfi⟩
          · obtain ⟨k, hk⟩ := List.getElem?_of_mem hp'
            obtain ⟨τ, hτ, hr⟩ := Lists.forall₂_getElem?_left hns hk
            rcases hcov k p' τ hk hτ with hm | hm
            · left
              rw [hxr] at hm
              rw [hv14v]; exact hm
            · obtain ⟨a, ha⟩ := hfin3 τ (List.mem_append_right _ hm)
              obtain ⟨i, hi, hfi⟩ := finRec_fin ha
              exact Or.inr ⟨τ, i, placeRep_mono (nodesMono_refl nodes) hN.ext hr, hi, hfi⟩
        · show runMeasure F.card id (tup { W3 with wanted := v14 } (heap3, reps3, none, some x0)) <
            runMeasure F.card id (tup W (heap, reps, none, none))
          rw [runMeasure_need, hmeas0]
          omega
  · refine ⟨W0, heap0, ps0, reps0, none, none, gs0, A0, rfl, ?_, hcs0, hA0, hgs0,
      hr0.1.2.1, hgd0, rfl, hr0, hfin0,
      by have := iterate_roundH_ge hg hga gs0.length (load W0 heap0 ps0); omega⟩
    rw [with_wanted_self rfl]
    exact AStp.refl hw0 h0

/-! ## `World::astep` -/

/-- Places of the model, no two equal, of Rust places no two equal. -/
theorem forall₂_placeRep_nodup (hwe : WfExprs nodes) {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {xs : List eval.outcome.Place} {ys : List Place}
    (h : List.Forall₂ (PlaceRep nodes heap) xs ys) (hnd : xs.Nodup) : ys.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @cons x y xs ys hr t ih =>
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨fun hy => ?_, ih hnd'⟩
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hy
    obtain ⟨x', hx', hr'⟩ := Lists.forall₂_getElem?_right t hk
    obtain ⟨hf, he⟩ := Machine.placeRep_inj hwe hw hr hr'
    have e : x = x' := place_ext (by rw [hf]) (by rw [he])
    subst e
    exact hx (List.mem_of_getElem? hx')

/-- Places of the model for Rust places that each have one with a property. -/
theorem exists_forall₂_placeRep {heap : eval.heap.Heap} {Q : Place → Prop} :
    ∀ {xs : List eval.outcome.Place}, (∀ p ∈ xs, ∃ ρ, PlaceRep nodes heap p ρ ∧ Q ρ) →
      ∃ ys, List.Forall₂ (PlaceRep nodes heap) xs ys ∧ ∀ ρ ∈ ys, Q ρ
  | [], _ => ⟨[], .nil, fun _ h => by cases h⟩
  | x :: xs, h => by
    obtain ⟨ρ, hρ, hq⟩ := h x List.mem_cons_self
    obtain ⟨ys, hys, hq'⟩ := exists_forall₂_placeRep (xs := xs) fun p hp =>
      h p (List.mem_cons_of_mem _ hp)
    refine ⟨ρ :: ys, .cons hρ hys, fun σ hσ => ?_⟩
    rcases List.mem_cons.mp hσ with rfl | hσ
    · exact hq
    · exact hq' σ hσ

/-- The bound of the load after `World::astep` at a place that demands at most `K` places, from
the load `L`. -/
def astepB (g ga : Nat → Nat) (K L : Nat) : Nat := (roundH g ga)^[K + 1] ((recF g)^[K] (L + 1))

/-- What `World::astep` at `π` gives from the world `W` of the places `ps`: the world kept but for
the places asked for by the id of `π` and the places wanted (`AStp`), within the bound `B`; a
result of the abstract step (`AStepOk`) with the places wanted kept, or a place that `π` demands
and that is not finished, with the places wanted, each demanded by `π`, and every place asked for
by `π` finished, the place or one of the places wanted. -/
abbrev AStepWPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (π : Place) (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (B : Nat)
    (r : core.result.Result eval.query.astep.AResult eval.outcome.Place ×
      eval.query.world.World × eval.heap.Heap) : Prop :=
  ∃ (id : Nat) (ps' : List Place), ps'[id]? = some π ∧
    AStp nodes w wid T id W heap ps { r.2.1 with wanted := W.wanted } r.2.2 ps' ∧
    CellsSmall r.2.2 ∧ load r.2.1 r.2.2 ps' ≤ B ∧
    match r.1 with
    | .Ok res => r.2.1.wanted = W.wanted ∧ QueryAStep.AStepOk nodes w π r.2.2 res ∧
        ∀ v : alloc.vec.Vec eval.outcome.Place, r.2.1.asked.val[id]? = some v →
          AllFin nodes r.2.2 r.2.1 ps' v.val
    | .Err x => (∃ σ, PlaceRep nodes r.2.2 x σ ∧ Demands w π σ ∧ Unfin r.2.1 ps' σ) ∧
        (∀ y ∈ r.2.1.wanted.val, ∃ σ', PlaceRep nodes r.2.2 y σ' ∧ Demands w π σ') ∧
        r.2.1.wanted.val.length ≤ B ∧
        ∀ v : alloc.vec.Vec eval.outcome.Place, r.2.1.asked.val[id]? = some v →
          FinOr nodes r.2.2 r.2.1 ps' v.val (x :: r.2.1.wanted.val)

/-- **`World::astep`**: the sets of the places that earlier runs needed (each finished), then runs
of the abstract step until one gives a result or needs a place that is not finished. The place
waits (`ensure` sets it), every place its earlier runs asked for is finished, the place is reached
(`OutcomeReach.Reached`) and what it demands lies in `F`; the reads of the world are complete at
reached places (`OutcomeReach.reachedThrough`, part OE, no premise), so what an error of the abstract step
reports (`AStepErrPost`) is demanded (`astepErr_demanded`). -/
theorem astep_spec (hR : RecallFSpec nodes w wid g) (hg : Grows g) {ga : Nat → Nat}
    (hga : Grows ga) (hwe : WfExprs nodes) {Ann : Annotations} {T : List Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hAS : AbstractStepSpec nodes W.ctx w Ann ga)
    (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T) (hcs : CellsSmall heap)
    (hreq : RequestRep heap W.ctx.request w.ctx.req)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (hπ : π ∈ ps)
    (hwt : ∀ i : Nat, ps[i]? = some π → W.waiting.val[i]? = some true)
    (hfa : ∀ (i : Nat) (v : alloc.vec.Vec eval.outcome.Place), ps[i]? = some π →
      W.asked.val[i]? = some v → AllFin nodes heap W ps v.val) (hreach : OutcomeReach.Reached w Ann π)
    {F : Finset Place} (hF : ∀ σ, Demands w π σ → σ ∈ F)
    (hroom : astepB g ga F.card (load W heap ps) + 2 ≤ Usize.max) :
    eval.query.world.World.astep W heap p
      ⦃ AStepWPost nodes w wid T π W heap ps (astepB g ga F.card (load W heap ps)) ⦄ := by
  have hRF := grows_recF hg
  have hH := grows_roundH hg hga
  have hnd : ps.Nodup := h.table.2.1
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hπ
  have hjl : j < ps.length := (List.getElem?_eq_some_iff.mp hj).1
  have hB1 : (recF g)^[F.card] (load W heap ps + 1) ≤ astepB g ga F.card (load W heap ps) := by
    have := iterate_roundH_ge hg hga (F.card + 1) ((recF g)^[F.card] (load W heap ps + 1))
    unfold astepB; omega
  have hB0 : load W heap ps + 1 ≤ (recF g)^[F.card] (load W heap ps + 1) :=
    iterate_le_iterate hRF (Nat.zero_le _) _
  have hpsl : ps.length ≤ load W heap ps := by unfold load; omega
  unfold eval.query.world.World.astep
  step with id_R hwe hw h hp (by omega) as ⟨id, W1, ps1, hS1, hid1, hl1⟩
  have hA1 : AStp nodes w wid T id.val W heap ps W1 heap ps1 := AStp.of_stpR hS1
  have hnd1 : ps1.Nodup := hA1.rep.table.2.1
  have hj1 : ps1[j]? = some π := getElem?_of_prefix hA1.pre hj
  have hidj : id.val = j := by
    have hl : id.val < ps1.length := (List.getElem?_eq_some_iff.mp hid1).1
    exact (List.Nodup.getElem?_inj hl hnd1).mp (hid1.trans hj1.symm)
  subst hidj
  have hwt1 : W1.waiting.val[id.val]? = some true := by
    obtain ⟨k, hk⟩ := hA1.keeps.2.2.1
    rw [hk]; exact getElem?_append_of (hwt _ hj)
  obtain ⟨A, hA⟩ : ∃ A, W.asked.val[id.val]? = some A :=
    ⟨_, List.getElem?_eq_getElem (by rw [h.askedLen]; exact hjl)⟩
  have hA' : W1.asked.val[id.val]? = some A := hS1.1.keeps.1.2 id.val A trivial hA
  have hfin1 : AllFin nodes heap W1 ps1 A.val :=
    allFin_mono (heapExtends_refl _) hA1.pre hA1.keeps.1 (hfa _ A hj hA)
  obtain ⟨gs, hgs, hgd⟩ := exists_forall₂_placeRep (Q := Demands w π)
    (hA1.rep.askedDem id.val π A hid1 hA')
  have hgnd : gs.Nodup := forall₂_placeRep_nodup hwe hw hgs (hA1.rep.askedNodup _ _ hA')
  have hgK : gs.length ≤ F.card := length_le_card hgnd fun σ hσ => hF σ (hgd σ hσ)
  step with readReps_new_spec (nodes := nodes) (heap := heap) (recOf nodes W1 heap ps1)
    as ⟨reps, hr⟩
  rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hA', bind_ok]
  refine spec_bind (alloc.slice.Slice.to_vec_spec _ _ (fun x _ => rfl)) ?_
  intro asked hasked
  have haskv : asked.val = A.val := by
    have := congrArg Slice.val hasked
    show asked.slice.val = _
    rw [← this]
    simp [alloc.vec.Vec.deref]
  have hgsA : List.Forall₂ (PlaceRep nodes heap) asked.val gs := by rw [haskv]; exact hgs
  have hroom0 : (recF g)^[gs.length] (load W1 heap ps1) + 2 ≤ Usize.max := by
    have h1 : (recF g)^[gs.length] (load W1 heap ps1) ≤ (recF g)^[F.card] (load W heap ps + 1) :=
      ((hRF.1.iterate gs.length) hl1).trans (iterate_le_iterate hRF hgK _)
    omega
  refine spec_bind (astep_loop0_spec hR hg hwe hA1.wf hA1.rep hcs hgsA hgnd
    (by rw [haskv]; exact hfin1) hr hroom0) ?_
  rintro _ ⟨W2, heap2, ps2, reps2, rfl, hS2, hcs2, hl2, hrr2, hfin2, -⟩
  have hA2 : AStp nodes w wid T id.val W1 heap ps1 W2 heap2 ps2 := AStp.of_stpR hS2
  have hL2 : load W2 heap2 ps2 ≤ (recF g)^[F.card] (load W heap ps + 1) :=
    hl2.trans (((hRF.1.iterate gs.length) hl1).trans (iterate_le_iterate hRF hgK _))
  have hctx2 : W2.ctx = W.ctx := hA2.ctx.trans hA1.ctx
  have hAS2 : AbstractStepSpec nodes W2.ctx w Ann ga := by rw [hctx2]; exact hAS
  have hreq2 : RequestRep heap2 W2.ctx.request w.ctx.req := by
    rw [hctx2]; exact gv_requestRep_ext hA2.ext hreq
  have hwt2 : W2.waiting.val[id.val]? = some true := by
    obtain ⟨k, hk⟩ := hA2.keeps.2.2.1
    rw [hk]; exact getElem?_append_of hwt1
  have hask2 : W2.asked.val[id.val]? = some A := hS2.1.keeps.1.2 id.val A trivial hA'
  have hroom1 : (roundH g ga)^[F.card + 1] (load W2 heap2 ps2) + 2 ≤ Usize.max := by
    have := (hH.1.iterate (F.card + 1)) hL2
    unfold astepB at hroom
    omega
  refine spec_bind (astep_loop1_spec hR hg hga hwe hAS2 hA2.wf hA2.rep hcs2 hreq2
    (getElem?_of_prefix hA2.pre hid1) (placeRep_mono (nodesMono_refl nodes) hA2.ext hp) hwt2 hreach
    hF hask2 (hgs.imp fun _ _ h => placeRep_mono (nodesMono_refl nodes) hA2.ext h) hgd hrr2 hfin2
    hroom1) ?_
  rintro _ ⟨W3, heap3, ps3, reps3, out, need, gs3, Av, rfl, hdone, hA3, hcs3, hAv, hgs3, hgnd3,
    hgd3, hst⟩
  have hc := (hA1.trans hA2).trans hA3
  have hw2 : W2.wanted = W.wanted := (hA1.trans hA2).keeps.2.2.2
  rw [hw2] at hc
  have hpid : ps3[id.val]? = some π :=
    getElem?_of_prefix hA3.pre (getElem?_of_prefix hA2.pre hid1)
  have hg3 : gs3.length ≤ F.card := length_le_card hgnd3 fun σ hσ => hF σ (hgd3 σ hσ)
  have hb1 : (roundH g ga)^[gs3.length] (load W2 heap2 ps2) ≤
      astepB g ga F.card (load W heap ps) := by
    unfold astepB
    exact (iterate_le_iterate hH (by omega : gs3.length ≤ F.card + 1) _).trans
      ((hH.1.iterate _) hL2)
  have hb2 : runG ga ((roundH g ga)^[gs3.length] (load W2 heap2 ps2)) ≤
      astepB g ga F.card (load W heap ps) := by
    have e : runG ga ((roundH g ga)^[gs3.length] (load W2 heap2 ps2)) ≤
        (roundH g ga)^[gs3.length + 1] (load W2 heap2 ps2) := by
      rw [Function.iterate_succ_apply']; exact hRF.2 _
    unfold astepB
    exact e.trans ((iterate_le_iterate hH (by omega) _).trans ((hH.1.iterate _) hL2))
  have herr : ∀ x : eval.outcome.Place,
      RunState nodes w g ga π W2 (load W2 heap2 ps2) W3 heap3 ps3 reps3 gs3 Av none (some x) →
      (ok (core.result.Result.Err x, W3, heap3) : Result _)
        ⦃ AStepWPost nodes w wid T π W heap ps (astepB g ga F.card (load W heap ps)) ⦄ := by
    intro x hst
    obtain ⟨hσ, hwd, hwl, hfo, hl⟩ := hst
    rw [spec_ok]
    refine ⟨id.val, ps3, hpid, hc, hcs3, hl.trans hb1, hσ, hwd, hwl.trans hb1, fun v hv => ?_⟩
    rw [hAv] at hv
    cases hv
    exact hfo
  cases need with
  | none =>
    cases out with
    | none => simp at hdone
    | some r =>
      obtain ⟨hwant, hok, hfin3, hl⟩ := hst
      show (ok (core.result.Result.Ok r, W3, heap3) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      refine ⟨id.val, ps3, hpid, hc, hcs3, hl.trans hb2, hwant.trans hw2, hok, fun v hv => ?_⟩
      rw [hAv] at hv
      cases hv
      intro q hq
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hq
      obtain ⟨ρ, hρ, hr⟩ := Lists.forall₂_getElem?_left hgs3 hk
      obtain ⟨a, ha⟩ := hfin3 ρ (List.mem_of_getElem? hρ)
      obtain ⟨i, hi, hfi⟩ := finRec_fin ha
      exact ⟨ρ, i, hr, hi, hfi⟩
  | some x =>
    show (ok (core.result.Result.Err x, W3, heap3) : Result _) ⦃ _ ⦄
    cases out with
    | none => exact herr x hst
    | some r => exact herr x hst

/-! ## The steps of `astep` with the flags of the places decided and finished (rd-run-26) -/

theorem stpF_gives {T : List Key} {W0 W : eval.query.world.World} {heap0 heap : eval.heap.Heap}
    {ps0 ps : List Place} (h : StpF nodes w wid T W0 heap0 ps0 W heap ps) (s : Usize) :
    StpF nodes w wid T W0 heap0 ps0 { W with gives := s } heap ps :=
  ⟨(stpR_gives h.toR s).1, h.rk, h.fm, h.nd⟩

theorem aStpF_gives {T : List Key} {id : Nat} {W0 W : eval.query.world.World}
    {heap0 heap : eval.heap.Heap} {ps0 ps : List Place}
    (h : AStpF nodes w wid T id W0 heap0 ps0 W heap ps) (s : Usize) :
    AStpF nodes w wid T id W0 heap0 ps0 { W with gives := s } heap ps :=
  ⟨aStp_gives h.toAStp s, h.fm, h.nd⟩

theorem aStpF_askPush {T : List Key} {heap : eval.heap.Heap} {W : eval.query.world.World}
    {ps : List Place} (hw : WfHeap nodes heap) {id : Usize}
    {v' : alloc.vec.Vec eval.outcome.Place}
    (h' : WorldRep nodes heap { W with asked := alloc.vec.Vec.set W.asked id v' } w wid ps T) :
    AStpF nodes w wid T id.val W heap ps { W with asked := alloc.vec.Vec.set W.asked id v' } heap
      ps :=
  ⟨aStp_askPush hw h', (keepsF_refl W).2.1, (keepsF_refl W).2.2⟩

theorem aStpF_wanted {T : List Key} {id : Nat} {W0 W : eval.query.world.World}
    {heap0 heap : eval.heap.Heap} {ps0 ps : List Place}
    (h : AStpF nodes w wid T id W0 heap0 ps0 W heap ps) {x : alloc.vec.Vec eval.outcome.Place}
    (hw : W.wanted = x) : AStpF nodes w wid T id W0 heap0 ps0 { W with wanted := x } heap ps := by
  rw [with_wanted_self hw]; exact h

theorem aStpF_rewanted {T : List Key} {id : Nat} {W0 W : eval.query.world.World}
    {heap0 heap : eval.heap.Heap} {ps0 ps : List Place}
    (h : AStpF nodes w wid T id W0 heap0 ps0 W heap ps) {x : alloc.vec.Vec eval.outcome.Place}
    (hw : W.wanted = x) (v : alloc.vec.Vec eval.outcome.Place) :
    AStpF nodes w wid T id W0 heap0 ps0 { { W with wanted := v } with wanted := x } heap ps := by
  cases W; cases hw; exact h

theorem aStpF_run {T : List Key} {id : Nat} {W : eval.query.world.World}
    {heap heap' : eval.heap.Heap} {ps : List Place} (hw : WfHeap nodes heap')
    (he : HeapExtends heap heap') (h : WorldRep nodes heap W w wid ps T) (s : Usize)
    {dt : eval.query.table.DepthTable} (hd : DepthRep nodes heap' dt) :
    AStpF nodes w wid T id W heap ps { W with runs := s, depths := dt } heap' ps :=
  ⟨aStp_run hw he h s hd, (keepsF_refl W).2.1, (keepsF_refl W).2.2⟩

end Lemma.Link.QueryWorld
