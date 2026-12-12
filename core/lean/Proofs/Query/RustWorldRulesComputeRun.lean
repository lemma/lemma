module
public import Proofs.Query.RustWorldRulesComputeOk
public import Proofs.Query.RustWorldGlobalRowsSmall

/-! Part C9b of goal 5, run 16: **`World::compute`** (world.rs) as a chain of its parts (`compute_R`):
`astep`, the reads of the abstract step (`compute_loop`), `given_rules`, `element_rules`,
`pick_rules`, `body_rules`, `key_rules`, `elements`, and the family of a `Top` record
(`rows_given`, `id`). Each part's post is stated at the map of the world it leaves; the places each
part finishes keep their records (`recOf_agree`), so the record is that of `aCompute` at the map of
the end (`compOk_model`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record

variable {nodes : List ir.program.Node} {w : World} {wid : Bool}

/-! ## Small parts -/

theorem compute_loop_R (hwe : WfExprs nodes) {T : List Key} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hw : WfHeap nodes heap)
    (h : WorldRep nodes heap W w wid ps T) {v : alloc.vec.Vec eval.outcome.Place}
    {rds : List Place} (hv : List.Forall₂ (PlaceRep nodes heap) v.val rds)
    (hroom : load W heap ps + rds.length + 2 ≤ Usize.max) {reads : eval.query.table.IdSet}
    (hr : IdSetRep reads []) :
    eval.query.world.World.compute_loop W v reads 0#usize
      ⦃ CLoopPost nodes w wid T W heap ps rds ⦄ := by
  unfold eval.query.world.World.compute_loop
  exact compute_loop_spec hwe hv hroom _ ⟨by simp, ps, StpR.refl hw h,
    placesOf_iff (placesOf_nil hr) (fun σ => by simp), by simp⟩

/-- An exact record of the pending elements of a `Top` list of `unique`/`index` stays exact when
the list place is finished. -/
theorem keyExact_mono {T : List Key} {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} (h0 : WorldRep nodes heap W w wid ps T)
    (hS : StpR nodes w wid T W heap ps W' heap' ps') {π : Place}
    (hfin : ∀ ρ ∈ keyFin π, ∃ a, FinRec nodes W heap ps ρ a)
    (hK : KeyExact w (recOf nodes W heap ps) π) : KeyExact w (recOf nodes W' heap' ps') π := by
  have ag := (recOf_agree h0 hS hfin).2
  intro l hl ht t htm e Ψ he
  have hmem : (⟨π.frame, l⟩ : Place) ∈ keyFin π := by simp [keyFin, hl]
  rw [ag _ hmem] at ht htm
  exact recOf_exact_mono h0 hS (hK l hl ht t htm e Ψ he)

/-- **`compute` stops with a place of a rule** after `astep` gave a result: the world kept since
`astep` (`StpR`), the places wanted none. -/
theorem compErr {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {π : Place} {id : Nat} {W1 Wz : eval.query.world.World}
    {heap1 heapz : eval.heap.Heap} {ps1 psz : List Place} {B : Nat}
    (hid : ps1[id]? = some π) (hA : AStp nodes w wid T id W heap ps W1 heap1 ps1)
    (hwq : W1.wanted = W.wanted) (hW0 : W.wanted.val = [])
    (hS : StpR nodes w wid T W1 heap1 ps1 Wz heapz psz) (hcs : CellsSmall heapz)
    (hl : load Wz heapz psz ≤ B)
    (hfa : ∀ v : alloc.vec.Vec eval.outcome.Place, W1.asked.val[id]? = some v →
      AllFin nodes heap1 W1 ps1 v.val)
    {x : eval.outcome.Place} {σ : Place} (hx : PlaceRep nodes heapz x σ) (hd : DemE w π σ)
    (hu : Unfin Wz psz σ) :
    CompPost nodes w wid T π W heap ps B (.Err x, Wz, heapz) := by
  have hwz : Wz.wanted = W.wanted := hS.1.keeps.1.1.2.2.2.trans hwq
  have hil : id < W1.asked.val.length := by
    rw [hA.rep.askedLen]; exact (List.getElem?_eq_some_iff.mp hid).1
  refine ⟨id, psz, getElem?_of_prefix hS.1.pre hid, ?_, hcs, hl, ⟨σ, hx, hd, hu⟩, ?_, ?_, ?_⟩
  · rw [with_wanted_self hwz]
    exact hA.trans (AStp.of_stpR hS)
  · intro y hy
    rw [hwz, hW0] at hy
    cases hy
  · rw [hwz, hW0]; exact Nat.zero_le _
  · intro v hv
    have h0 : W1.asked.val[id]? = some W1.asked.val[id] := List.getElem?_eq_getElem hil
    have e := (hS.1.keeps.1.2 id _ trivial h0).symm.trans hv
    cases e
    exact finOr_of_allFin (allFin_mono hS.1.ext hS.1.pre hS.1.keeps.1.1.1 (hfa _ h0)) _

theorem pickFin_eq (R : Place → ARec) (π : Place) :
    pickFin R π = (π.expr.picksFrom?.map fun l => (⟨π.frame, l⟩ : Place)).toList ++ pickReads R π := by
  unfold pickFin pickReads
  rcases π.expr.picksFrom? with _ | l <;> simp

theorem keyFin_mem {π ρ : Place} (h : ρ ∈ keyFin π) : ∃ l, keyList? π.expr = some l ∧ ρ = ⟨π.frame, l⟩ := by
  unfold keyFin at h
  rcases hk : keyList? π.expr with _ | l
  · simp [hk] at h
  · simp only [hk, Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at h
    exact ⟨l, rfl, h⟩

/-- **`compute` gives a record** after `astep` gave a result: the world kept since `astep`, the
record `CompOk`. -/
theorem compOkPost {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {π : Place} {id : Nat} {W1 Wz : eval.query.world.World}
    {heap1 heapz : eval.heap.Heap} {ps1 psz : List Place} {B : Nat}
    (hid : ps1[id]? = some π) (hA : AStp nodes w wid T id W heap ps W1 heap1 ps1)
    (hwq : W1.wanted = W.wanted)
    (hS : StpR nodes w wid T W1 heap1 ps1 Wz heapz psz) (hcs : CellsSmall heapz)
    (hl : load Wz heapz psz ≤ B)
    (hfa : ∀ v : alloc.vec.Vec eval.outcome.Place, W1.asked.val[id]? = some v →
      AllFin nodes heap1 W1 ps1 v.val)
    {C : ARep} {rds : List Place} (hsets : QueryAStep.AStepSets w π C rds)
    {rc : eval.query.table.Record} (hok : CompOk nodes w π Wz heapz psz C rds rc) :
    CompPost nodes w wid T π W heap ps B (.Ok rc, Wz, heapz) := by
  have hwz : Wz.wanted = W.wanted := hS.1.keeps.1.1.2.2.2.trans hwq
  have hil : id < W1.asked.val.length := by
    rw [hA.rep.askedLen]; exact (List.getElem?_eq_some_iff.mp hid).1
  refine ⟨id, psz, getElem?_of_prefix hS.1.pre hid, ?_, hcs, hl, hwz, fun v hv => ?_,
    C, rds, hsets, hok⟩
  · rw [with_wanted_self hwz]
    exact hA.trans (AStp.of_stpR hS)
  · have h0 : W1.asked.val[id]? = some W1.asked.val[id] := List.getElem?_eq_getElem hil
    have e := (hS.1.keeps.1.2 id _ trivial h0).symm.trans hv
    cases e
    exact allFin_mono hS.1.ext hS.1.pre hS.1.keeps.1.1.1 (hfa _ h0)

/-- **The record of `compute` at the end**, from what each rule gave at the world it left: the
worlds of `given_rules` (2), `element_rules` (3), `pick_rules` (4), `body_rules` (5), `key_rules`
(6), `elements` (7) and the end (`z`). -/
theorem compute_final {T : List Key} {π : Place} {C : ARep} {rds rd : List Place}
    {W2 W3 W4 W5 W6 W7 Wz : eval.query.world.World}
    {heap2 heap3 heap4 heap5 heap6 heap7 heapz : eval.heap.Heap}
    {ps2 ps3 ps4 ps5 ps6 ps7 psz : List Place}
    (h2 : WorldRep nodes heap2 W2 w wid ps2 T) (h3 : WorldRep nodes heap3 W3 w wid ps3 T)
    (h4 : WorldRep nodes heap4 W4 w wid ps4 T) (h5 : WorldRep nodes heap5 W5 w wid ps5 T)
    (h6 : WorldRep nodes heap6 W6 w wid ps6 T) (h7 : WorldRep nodes heap7 W7 w wid ps7 T)
    (S23 : StpR nodes w wid T W2 heap2 ps2 W3 heap3 ps3)
    (S34 : StpR nodes w wid T W3 heap3 ps3 W4 heap4 ps4)
    (S45 : StpR nodes w wid T W4 heap4 ps4 W5 heap5 ps5)
    (S56 : StpR nodes w wid T W5 heap5 ps5 W6 heap6 ps6)
    (S67 : StpR nodes w wid T W6 heap6 ps6 W7 heap7 ps7)
    (S7z : StpR nodes w wid T W7 heap7 ps7 Wz heapz psz)
    (fin2 : ∀ ρ ∈ fallbackFin w π, ∃ a, FinRec nodes W2 heap2 ps2 ρ a)
    (fin3 : ∀ ρ ∈ elemFin (recOf nodes W3 heap3 ps3) π, ∃ a, FinRec nodes W3 heap3 ps3 ρ a)
    (fin4 : ∀ ρ ∈ pickFin (recOf nodes W4 heap4 ps4) π, ∃ a, FinRec nodes W4 heap4 ps4 ρ a)
    (fin5 : ∀ ρ ∈ bodyFin (recOf nodes W5 heap5 ps5) π, ∃ a, FinRec nodes W5 heap5 ps5 ρ a)
    (fin6 : ∀ ρ ∈ keyFin π, ∃ a, FinRec nodes W6 heap6 ps6 ρ a)
    (hKx6 : KeyExact w (recOf nodes W6 heap6 ps6) π)
    (fin7 : ∀ ρ ∈ elemsFin w (recOf nodes W7 heap7 ps7) π rd, ∃ a, FinRec nodes W7 heap7 ps7 ρ a)
    (hsup : ∀ σ, SupRead w π σ → σ ∈ ps2)
    (hrd : ∀ σ, σ ∈ rd ↔ RdOf w rds (recOf nodes W3 heap3 ps3) (recOf nodes W4 heap4 ps4)
      (recOf nodes W5 heap5 ps5) (recOf nodes W6 heap6 ps6) π σ)
    {CG CE CP CB : ARep} (sG : ARep.Same CG (givenRep w π C))
    (sE : ARep.Same CE (elementRep (recOf nodes W3 heap3 ps3) π CG))
    (sP : ARep.Same CP (pickRep (recOf nodes W4 heap4 ps4) π CE))
    (sB : ARep.Same CB (bodyRep (recOf nodes W5 heap5 ps5) π CP))
    {rep : eval.query.table.Rep} (hCB : RepRep nodes heap7 rep CB)
    {els fams reads : eval.query.table.IdSet}
    (hel : ThunksOf nodes heap7 els (fun t => ((((False ∨ t ∈ suppliedEls w π ∨
      t ∈ givenRowsEls w C π ∨ ∃ ρ ∈ fallbackSrc w (recOf nodes W2 heap2 ps2) π,
        t ∈ (recOf nodes W2 heap2 ps2 ρ).elems) ∨ t ∈ mapEls (recOf nodes W5 heap5 ps5) π) ∨
      t ∈ elemsOfVals (listsOf CB)) ∨ ∃ ρ ∈ srcL w (recOf nodes W7 heap7 ps7) π rd,
        t ∈ (recOf nodes W7 heap7 ps7 ρ).elems)))
    (hfam : PlacesOf psz fams (fun σ => (((False ∨ ∃ ρ ∈ fallbackSrc w (recOf nodes W2 heap2 ps2) π,
        σ ∈ (recOf nodes W2 heap2 ps2 ρ).families) ∨
      ∃ ρ ∈ srcL w (recOf nodes W7 heap7 ps7) π rd, σ ∈ (recOf nodes W7 heap7 ps7 ρ).families) ∨
      ((∃ P, CB = .top P) ∧ ¬ QueryDepthW.Family.RowsGiven w π) ∧ σ = π)))
    (hreads : PlacesOf ps6 reads (fun σ => RdOf w rds (recOf nodes W3 heap3 ps3)
      (recOf nodes W4 heap4 ps4) (recOf nodes W5 heap5 ps5) (recOf nodes W6 heap6 ps6) π σ))
    {b : Bool} (hb : b = true ↔ OpenGiven w π) :
    CompOk nodes w π Wz heapz psz C rds
      { rep := rep, elems := els, families := fams, reads := reads, global := b } := by
  have S2z := S23.trans (S34.trans (S45.trans (S56.trans (S67.trans S7z))))
  have S3z := S34.trans (S45.trans (S56.trans (S67.trans S7z)))
  have S4z := S45.trans (S56.trans (S67.trans S7z))
  have S5z := S56.trans (S67.trans S7z)
  have S6z := S67.trans S7z
  obtain ⟨f2, a2⟩ := recOf_agree h2 S2z fin2
  obtain ⟨f3, a3⟩ := recOf_agree h3 S3z fin3
  obtain ⟨f4, a4⟩ := recOf_agree h4 S4z fin4
  obtain ⟨f5, a5⟩ := recOf_agree h5 S5z fin5
  obtain ⟨f6, a6⟩ := recOf_agree h6 S6z fin6
  obtain ⟨f7, a7⟩ := recOf_agree h7 S7z fin7
  have hKz : KeyExact w (recOf nodes Wz heapz psz) π := keyExact_mono h6 S6z fin6 hKx6
  have hsupz : ∀ σ, SupRead w π σ → σ ∈ psz := fun σ hσ => S2z.1.pre.subset (hsup σ hσ)
  obtain ⟨sR, hrdz, hE, hF⟩ := compOk_model a2 a3 a4 a5 a6 hKz hsupz hrd sG sE sP sB
  obtain ⟨eF7, eS7⟩ := elems_congr a7
  have eE3 := (elem_congr a3).1
  have eP4 := (pick_congr a4).1
  have eB5 := (body_congr a5).1
  have hsrc : ∀ ρ ∈ srcL w (recOf nodes W7 heap7 ps7) π rd, recOf nodes Wz heapz psz ρ = recOf nodes W7 heap7 ps7 ρ :=
    fun ρ hρ => a7 ρ (elemsSrc_sub hρ)
  have eS : srcL w (recOf nodes Wz heapz psz) π rd = srcL w (recOf nodes W7 heap7 ps7) π rd := eS7
  refine ⟨⟨CB, repRep_mono S7z.1.ext hCB, sR⟩, ?_, ?_, ?_, ?_, ?_, hKz, hsupz⟩
  · refine thunksOf_iff (thunksOf_mono S7z.1.ext hel) fun t => ?_
    rw [← hE t, eS]
    refine or_congr Iff.rfl ⟨fun ⟨ρ, hρ, ht⟩ => ⟨ρ, hρ, by rw [hsrc ρ hρ]; exact ht⟩,
      fun ⟨ρ, hρ, ht⟩ => ⟨ρ, hρ, by rw [← hsrc ρ hρ]; exact ht⟩⟩
  · refine placesOf_iff hfam fun σ => ?_
    rw [← hF σ, eS]
    refine or_congr (or_congr Iff.rfl ⟨fun ⟨ρ, hρ, ht⟩ => ⟨ρ, hρ, by rw [hsrc ρ hρ]; exact ht⟩,
      fun ⟨ρ, hρ, ht⟩ => ⟨ρ, hρ, by rw [← hsrc ρ hρ]; exact ht⟩⟩) Iff.rfl
  · exact placesOf_iff (placesOf_mono S6z.1.pre hreads) fun σ =>
      (rdOf_iff a3 a4 a5 a6 hKz hsupz σ)
  · exact Bool.eq_iff_iff.mpr (hb.trans decide_eq_true_iff.symm)
  · intro σ hσ
    simp only [cFin, List.mem_append] at hσ
    rcases hσ with ((((h | h) | h) | h) | h) | h
    · rw [eE3] at h; exact f3 σ h
    · rw [eP4] at h; exact f4 σ h
    · rw [eB5] at h; exact f5 σ h
    · exact f6 σ h
    · exact f2 σ h
    · have h' := (elemsFin_rd (fun ρ => (hrdz ρ).symm) σ).mp h
      rw [eF7] at h'
      exact f7 σ h'

/-- What `rows_given` gives, with the heap small. -/
def RGPost (nodes : List ir.program.Node) (w : World) (π : Place) (heap : eval.heap.Heap)
    (r : Bool × eval.heap.Heap) : Prop :=
  HeapStep nodes heap r.2 ∧ (r.1 = true ↔ QueryDepthW.Family.RowsGiven w π) ∧ CellsSmall r.2

/-! ## The chain -/

open Lemma.Ir.OutcomeReach in
/-- **`World::compute`** at `π` (world.rs): `CompPost` within `compB`, for a place that waits, whose
earlier runs' places are finished, that is reached and demands at most the places of `F`, in a
world with no place wanted. The rule specs' premises are world facts: `Demand.Env`, a world of a
query (`QWorld`), the families unobserved, `Setup`, the context representable with `δRust`, `KidsSpec`, `RecallFSpec`, the cost of
the request values (`Kq`), the keys (`KeyFit Kk`), and `AbstractStepSpec`; `rows_given` keeps the heap
small (`rowsGivenSmall_holds`). -/
theorem compute_R {A : Annotations} {L : Limits} (E : Demand.Env w A L)
    (hQW : QueryAStep.QWorld w A) (hFU : QueryDepthW.Family.FamilyUnobserved w A)
    (hrep : w.ctx.Representable) (hδ : w.ctx.δ = δRust) (hset : Setup w.ctx w.ctx.ann L)
    {g ga : Nat → Nat} (hg : Grows g) (hga : Grows ga) (hK : KidsSpec nodes g)
    (hR : RecallFSpec nodes w wid g) {Kq Kk : Nat}
    (hKc : ∀ k rv, w.ctx.req k = some rv → rv.cost ≤ Kq) (hKF : KeyFit w A Kk)
    {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hAS : AbstractStepSpec nodes W.ctx w A ga) (hc : WCtx nodes W.ctx w)
    (hH : WHeap nodes W.ctx heap w) (hreq : RequestRep heap W.ctx.request w.ctx.req)
    (ho : OpenOf w wid) (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T)
    (hcs : CellsSmall heap) {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π)
    (hπ : π ∈ ps) (hwt : ∀ i : Nat, ps[i]? = some π → W.waiting.val[i]? = some true)
    (hfa : ∀ (i : Nat) (v : alloc.vec.Vec eval.outcome.Place), ps[i]? = some π →
      W.asked.val[i]? = some v → AllFin nodes heap W ps v.val)
    (hreach : Reached w A π) (hW0 : W.wanted.val = []) {F : Finset Place}
    (hF : ∀ σ, Demands w π σ → σ ∈ F)
    (hroom : compRoom g ga Kq Kk F.card (load W heap ps) ≤ Usize.max) :
    eval.query.world.World.compute W heap p
      ⦃ CompPost nodes w wid T π W heap ps (compB g ga Kq Kk F.card (load W heap ps)) ⦄ := by
  have hwe : WfExprs nodes := hH.wfExprs
  set L0 := load W heap ps with hL0
  set X1 := astepB g ga F.card L0 + F.card with hX1
  set X2 := givF g Kq X1 with hX2
  set X3 := pickF g X2 with hX3
  set X4 := pickF g X3 with hX4
  set X5 := bodyF g X4 with hX5
  set X6 := keyRulesF g Kk X5 with hX6
  set X7 := elemsF g X6 with hX7
  have hB : compB g ga Kq Kk F.card L0 = X7 + 3 := rfl
  rw [hB]
  have gG := grows_givF hg Kq
  have gP := grows_pickF hg
  have gB := grows_bodyF hg
  have gK := grows_keyRulesF hg Kk
  have gL := grows_elemsF hg
  have gW := grows_walkG hg
  have x12 : X1 ≤ X2 := gG.2 _
  have x23 : X2 ≤ X3 := gP.2 _
  have x34 : X3 ≤ X4 := gP.2 _
  have x45 : X4 ≤ X5 := gB.2 _
  have x56 : X5 ≤ X6 := gK.2 _
  have x67 : X6 ≤ X7 := gL.2 _
  have hWr : 12 * walkG g (X7 + 3) + 2 ^ 34 + 8 ≤ Usize.max := hroom
  have hWge : X7 + 3 ≤ walkG g (X7 + 3) := gW.2 _
  have room : ∀ n, n ≤ X7 + 3 → 12 * walkG g n + 2 ^ 34 + 8 ≤ Usize.max := fun n hn => by
    have := gW.1 hn; omega
  have room1 : ∀ n, n ≤ X7 + 3 → 12 * n + 2 ^ 34 + 8 ≤ Usize.max := fun n hn => by
    have := gW.1 hn; have := gW.2 n; omega
  -- `astep`
  have hBA : astepB g ga F.card L0 + 2 ≤ Usize.max := by have := room1 _ (show astepB g ga F.card L0 ≤ X7 + 3 by omega); omega
  unfold eval.query.world.World.compute
  step with astep_spec hR hg hga hwe hAS hw h hcs hreq hp hπ hwt hfa hreach hF hBA
    as ⟨r1, W1, heap1, id, ps1, hid1, hA1, hcs1, hl1, hm1⟩
  change load W1 heap1 ps1 ≤ astepB g ga F.card L0 at hl1
  cases r1 with
  | Err x =>
    obtain ⟨⟨σ, hx, hd, hu⟩, hwd, hwl, hfo⟩ := hm1
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok, spec_ok]
    change W1.wanted.val.length ≤ astepB g ga F.card L0 at hwl
    exact ⟨id, ps1, hid1, hA1, hcs1, le_trans hl1 (by omega), ⟨σ, hx, Or.inl hd, hu⟩, hwd,
      le_trans hwl (by omega), hfo⟩
  | Ok res =>
    obtain ⟨hwq, ⟨C, rds, hC, hrv, hnd, hsets⟩, hafin⟩ := hm1
    rw [with_wanted_self hwq] at hA1
    have h1 := hA1.rep
    have hw1 := hA1.wf
    rw [branch_ok', bind_ok]
    have hSH := stepHyp_of_sets hFU hsets
    have hrdl : rds.length ≤ F.card := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact Finset.card_le_card fun σ hσ => hF σ (stepHyp_demands hSH (List.mem_toFinset.mp hσ))
    have hL1 : load W1 heap1 ps1 ≤ astepB g ga F.card L0 := hl1
    have hcl1 : heap1.cells.val.length ≤ load W1 heap1 ps1 := by unfold load; omega
    have hCs := repSize_le hC
    step with rep_copy_spec hC (by have := room1 (load W1 heap1 ps1) (by omega); omega)
      as ⟨rep0, hrep0⟩
    step with idSet_new_spec as ⟨rs0, hrs0⟩
    step with compute_loop_R hwe hw1 h1 hrv
        (by have := room1 (load W1 heap1 ps1 + rds.length) (by omega); omega) hrs0
      as ⟨p0, a0, t0, r0, k0, i0, j0, pt0, v0, v1, v2, v3, v4, v5, i2, i3, kt0, kt1, rn0, dt0, kt2,
        v6, reads1, hpost⟩
    obtain ⟨Wl, readsl, heq, psl, hSl, hPl, hll⟩ := hpost
    simp only [worldFields, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩ := heq
    rw [world_eta]
    have hctxl : Wl.ctx = W.ctx := hSl.1.ctx.trans hA1.ctx
    have hLl : load Wl heap1 psl ≤ X1 := by omega
    have hp1 : PlaceRep nodes heap1 p π := heapExtends_place hA1.ext hp
    have hcl : WCtx nodes Wl.ctx w := by rw [hctxl]; exact hc
    have hHl : WHeap nodes Wl.ctx heap1 w := by rw [hctxl]; exact wHeap_mono hA1.ext hH
    have hreql : RequestRep heap1 Wl.ctx.request w.ctx.req := by
      rw [hctxl]; exact Lemma.Machine.requestRep_mono hA1.ext hw.2.1 hreq hH.wfReq
    have hG2 : givF g Kq (load Wl heap1 psl) ≤ X2 := gG.1 hLl
    -- `given_rules`
    step with given_rules_R E hrep hδ hset hg hK hR hcl hHl hreql hSl.1.rep.kind ho hSl.1.wf
        hSl.1.rep hcs1 hp1 hreach hC hrep0 hPl (el := { elems := rs0, families := rs0 })
        (thunksOf_nil hrs0) (placesOf_nil hrs0) hKc
        (room _ (by omega))
      as ⟨r2, W2, heap2, rep1, reads2, el, hq2⟩
    obtain ⟨ps2, hS2, hl2, hcs2, hok2, herr2⟩ := hq2
    have hL2 : load W2 heap2 ps2 ≤ X2 := hl2.trans hG2
    have h2 : WorldRep nodes heap2 W2 w wid ps2 T := hS2.1.rep
    have hw2 := hS2.1.wf
    have hctx2 : W2.ctx = W.ctx := hS2.1.ctx.trans hctxl
    have hp2 := heapExtends_place hS2.1.ext hp1
    have hS12 := hSl.trans hS2
    cases r2 with
    | Err e =>
      obtain ⟨σ, hx, hu, hd⟩ := herr2 e rfl
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      exact compErr hid1 hA1 hwq hW0 hS12 hcs2 (le_trans hL2 (by omega)) hafin hx (Or.inl hd) hu
    | Ok b =>
    obtain ⟨hb, ⟨CG, hCG, sG⟩, hP2, fin2, hel2, hfam2⟩ := hok2 b rfl
    have hsup2 : ∀ σ, SupRead w π σ → σ ∈ ps2 := fun σ hσ => placesOf_mem hP2 (Or.inr hσ)
    rw [branch_ok', bind_ok]
    have hN2 : W2.ctx.program.exprs.nodes.val = nodes := by rw [hctx2]; exact hc.nodes.symm
    -- `element_rules`
    have hP3b : pickF g (load W2 heap2 ps2) ≤ X3 := gP.1 hL2
    have hr3 : 6 * pickF g (load W2 heap2 ps2) + 3 ≤ Usize.max := by
      have := room1 _ (show pickF g (load W2 heap2 ps2) ≤ X7 + 3 by omega); omega
    step with element_rules_R hR hg hwe hN2 hw2 h2 hp2 hCG hP2
        hr3
      as ⟨r3, W3, heap3, rep2, reads3, hq3⟩
    obtain ⟨ps3, hS3, hl3, hcs3, hok3, herr3⟩ := hq3
    have hL3 : load W3 heap3 ps3 ≤ X3 := hl3.trans hP3b
    have h3 : WorldRep nodes heap3 W3 w wid ps3 T := hS3.1.rep
    have hw3 := hS3.1.wf
    have hcs3' := hcs3 hcs2
    have hctx3 : W3.ctx = W.ctx := hS3.1.ctx.trans hctx2
    have hp3 := heapExtends_place hS3.1.ext hp2
    have hS13 := hS12.trans hS3
    cases r3 with
    | Err e =>
      obtain ⟨σ, hx, hu, hd⟩ := herr3 e rfl
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      exact compErr hid1 hA1 hwq hW0 hS13 hcs3' (le_trans hL3 (by omega)) hafin hx
        (elementErr_demE h3 hd) hu
    | Ok u3 =>
    obtain ⟨⟨CE, hCE, sE⟩, fin3, hP3⟩ := hok3 rfl
    rw [branch_ok', bind_ok]
    have hN3 : W3.ctx.program.exprs.nodes.val = nodes := by rw [hctx3]; exact hc.nodes.symm
    -- `pick_rules`
    have hP4b : pickF g (load W3 heap3 ps3) ≤ X4 := gP.1 hL3
    have hr4 : 6 * pickF g (load W3 heap3 ps3) + 3 ≤ Usize.max := by
      have := room1 _ (show pickF g (load W3 heap3 ps3) ≤ X7 + 3 by omega); omega
    step with pick_rules_R hR hg hwe hN3 hw3 h3 hp3 hCE hP3
        hr4
      as ⟨r4, W4, heap4, rep3, reads4, hq4⟩
    obtain ⟨ps4, hS4, hl4, hcs4, hok4, herr4⟩ := hq4
    have hL4 : load W4 heap4 ps4 ≤ X4 := hl4.trans hP4b
    have h4 : WorldRep nodes heap4 W4 w wid ps4 T := hS4.1.rep
    have hw4 := hS4.1.wf
    have hcs4' := hcs4 hcs3'
    have hctx4 : W4.ctx = W.ctx := hS4.1.ctx.trans hctx3
    have hp4 := heapExtends_place hS4.1.ext hp3
    have hS14 := hS13.trans hS4
    cases r4 with
    | Err e =>
      obtain ⟨σ, hx, hu, hd⟩ := herr4 e rfl
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      exact compErr hid1 hA1 hwq hW0 hS14 hcs4' (le_trans hL4 (by omega)) hafin hx
        (Or.inl (pickErr_demands h4 hreach hd)) hu
    | Ok u4 =>
    obtain ⟨⟨CP, hCP, sP⟩, fin4, hP4⟩ := hok4 rfl
    rw [branch_ok', bind_ok]
    have hN4 : W4.ctx.program.exprs.nodes.val = nodes := by rw [hctx4]; exact hc.nodes.symm
    -- `body_rules`
    have hB5 : bodyF g (load W4 heap4 ps4) ≤ X5 := gB.1 hL4
    have hr5 : 6 * bodyF g (load W4 heap4 ps4) + 3 ≤ Usize.max := by
      have := room1 _ (show bodyF g (load W4 heap4 ps4) ≤ X7 + 3 by omega); omega
    step with body_rules_R hR hg hwe hN4 hw4 h4 hp4 hCP hP4
        (thunksOf_mono (hS3.trans hS4).1.ext hel2)
        hr5
      as ⟨r5, W5, heap5, rep4, reads5, el1, hq5⟩
    obtain ⟨ps5, hS5, hl5, hcs5, hfam5, hok5, herr5⟩ := hq5
    have hL5 : load W5 heap5 ps5 ≤ X5 := hl5.trans hB5
    have h5 : WorldRep nodes heap5 W5 w wid ps5 T := hS5.1.rep
    have hw5 := hS5.1.wf
    have hcs5' := hcs5 hcs4'
    have hctx5 : W5.ctx = W.ctx := hS5.1.ctx.trans hctx4
    have hp5 := heapExtends_place hS5.1.ext hp4
    have hS15 := hS14.trans hS5
    cases r5 with
    | Err e =>
      obtain ⟨σ, hx, hu, hd⟩ := herr5 e rfl
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      exact compErr hid1 hA1 hwq hW0 hS15 hcs5' (le_trans hL5 (by omega)) hafin hx
        (Or.inl (bodyErr_demands h5 hreach hd)) hu
    | Ok u5 =>
    obtain ⟨⟨CB, hCB, sB⟩, fin5, hP5, hel5⟩ := hok5 rfl
    rw [branch_ok', bind_ok]
    have hc5 : WCtx nodes W5.ctx w := by rw [hctx5]; exact hc
    -- `key_rules`
    have hK6 : keyRulesF g Kk (load W5 heap5 ps5) ≤ X6 := gK.1 hL5
    have hr6 : keyRulesF g Kk (load W5 heap5 ps5) + 5 ≤ Usize.max := by
      have := room1 _ (show keyRulesF g Kk (load W5 heap5 ps5) ≤ X7 + 3 by omega); omega
    step with key_rules_R E hg hK hwe hR hKF hc5 hw5 h5 hcs5' hp5 (OutcomeReach.reached_good hreach) hP5
        hr6
      as ⟨r6, W6, heap6, reads6, hq6⟩
    obtain ⟨ps6, hS6, hl6, hcs6, hok6, herr6⟩ := hq6
    have hL6 : load W6 heap6 ps6 ≤ X6 := hl6.trans hK6
    have h6 : WorldRep nodes heap6 W6 w wid ps6 T := hS6.1.rep
    have hw6 := hS6.1.wf
    have hctx6 : W6.ctx = W.ctx := hS6.1.ctx.trans hctx5
    have hp6 := heapExtends_place hS6.1.ext hp5
    have hS16 := hS15.trans hS6
    cases r6 with
    | Err e =>
      obtain ⟨σ, hx, hu, hd⟩ := herr6 e rfl
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      exact compErr hid1 hA1 hwq hW0 hS16 hcs6 (le_trans hL6 (by omega)) hafin hx
        (Or.inl (keyErr_demands h6 hreach hd)) hu
    | Ok u6 =>
    obtain ⟨fin6', hP6, hKx6⟩ := hok6 rfl
    have fin6 : ∀ ρ ∈ keyFin π, ∃ a, FinRec nodes W6 heap6 ps6 ρ a := fun ρ hρ => by
      obtain ⟨l, hl, rfl⟩ := keyFin_mem hρ
      exact fin6' l hl
    rw [branch_ok', bind_ok]
    have hc6 : WCtx nodes W6.ctx w := by rw [hctx6]; exact hc
    -- the reads given to `elements`
    have a36 := (recOf_agree h3 (hS4.trans (hS5.trans hS6)) fin3).2
    have a46 := (recOf_agree h4 (hS5.trans hS6) fin4).2
    have a56 := (recOf_agree h5 hS6 fin5).2
    have hsup6 : ∀ σ, SupRead w π σ → σ ∈ ps6 := fun σ hσ =>
      (hS3.trans (hS4.trans (hS5.trans hS6))).1.pre.subset (hsup2 σ hσ)
    set rd := readsOf w rds (urOf w π ps6) (recOf nodes W6 heap6 ps6) π with hrdd
    have hrd : ∀ σ, σ ∈ rd ↔ RdOf w rds (recOf nodes W3 heap3 ps3) (recOf nodes W4 heap4 ps4)
        (recOf nodes W5 heap5 ps5) (recOf nodes W6 heap6 ps6) π σ := fun σ =>
      (rdOf_iff a36 (fun ρ hρ => a46 ρ (by rw [pickFin_eq] at hρ; exact hρ)) a56
        (fun _ _ => rfl) hKx6 hsup6 σ).symm
    have hPrd : PlacesOf ps6 reads6 (· ∈ rd) := placesOf_iff hP6 fun σ => (hrd σ).symm
    have hrdD : ∀ ρ ∈ rd, Demands w π ρ := fun ρ hρ =>
      rdOf_demands hreach hSH h3 h4 h5 h6 ρ ((hrd ρ).mp hρ)
    have hfam6 := placesOf_mono (hS3.trans (hS4.trans (hS5.trans hS6))).1.pre hfam2
    rw [← hfam5] at hfam6
    -- `elements`
    have hL7b : elemsF g (load W6 heap6 ps6) ≤ X7 := gL.1 hL6
    have hr7 : 2 * elemsF g (load W6 heap6 ps6) + 3 ≤ Usize.max := by
      have := room1 _ (show elemsF g (load W6 heap6 ps6) ≤ X7 + 3 by omega); omega
    step with elements_R hR hg hwe hc6 hw6 h6 hcs6 hp6 hPrd (repRep_mono hS6.1.ext hCB)
        (thunksOf_mono hS6.1.ext hel5) hfam6
        hr7
      as ⟨r7, W7, heap7, el2, hq7⟩
    obtain ⟨ps7, hS7, hl7, hcs7, hok7, herr7⟩ := hq7
    have hL7 : load W7 heap7 ps7 ≤ X7 := hl7.trans hL7b
    have h7 : WorldRep nodes heap7 W7 w wid ps7 T := hS7.1.rep
    have hw7 := hS7.1.wf
    have hcs7' := hcs7 hcs6
    have hctx7 : W7.ctx = W.ctx := hS7.1.ctx.trans hctx6
    have hp7 := heapExtends_place hS7.1.ext hp6
    have hS17 := hS16.trans hS7
    cases r7 with
    | Err e =>
      obtain ⟨σ, hx, hu, hd⟩ := herr7 e rfl
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      exact compErr hid1 hA1 hwq hW0 hS17 hcs7' (le_trans hL7 (by omega)) hafin hx
        (Or.inl (elemsFin_demands hQW h7 hreach hrdD hd)) hu
    | Ok u7 =>
    obtain ⟨fin7, hel7, hfam7⟩ := hok7 rfl
    rw [branch_ok', bind_ok]
    have hCB7 : RepRep nodes heap7 rep4 CB := repRep_mono (hS6.trans hS7).1.ext hCB
    have fin4' : ∀ ρ ∈ pickFin (recOf nodes W4 heap4 ps4) π, ∃ a, FinRec nodes W4 heap4 ps4 ρ a :=
      fun ρ hρ => by rw [pickFin_eq] at hρ; exact fin4 ρ hρ
    step with rep_is_top_spec hCB7 as ⟨bt, hbt⟩
    have hext7 : HeapExtends heap heap7 := heapExtends_trans hA1.ext hS17.1.ext
    have hreq7 : RequestRep heap7 W7.ctx.request w.ctx.req := by
      rw [hctx7]; exact Lemma.Machine.requestRep_mono hext7 hw.2.1 hreq hH.wfReq
    have hc7 : WCtx nodes W7.ctx w := by rw [hctx7]; exact hc
    have hcl7 : heap7.cells.val.length ≤ load W7 heap7 ps7 := by unfold load; omega
    have hr8 : heap7.cells.val.length + 2 ≤ Usize.max := by
      have := room1 _ (show heap7.cells.val.length ≤ X7 + 3 by omega); omega
    by_cases hbtt : bt = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hbtt)]
      have htop : ∃ P, CB = .top P := hbt.mp hbtt
      have hrg : eval.query.world.World.rows_given W7 heap7 p ⦃ RGPost nodes w π heap7 ⦄ :=
        spec_mono (spec_and (rows_given_spec hwe hc7.nodes hc7.agree hw7 hreq7 hp7 hr8)
          (rowsGivenSmall_holds hH.wfExprs w W7 heap7 p π hc7.nodes hc7.agree hw7 hreq7 hp7 hr8 hcs7'))
          fun _ h => ⟨h.1.1, h.1.2, h.2⟩
      step with hrg as ⟨b1, heap8, hq8⟩
      obtain ⟨hHS8, hb1, hcs8⟩ := hq8
      obtain ⟨hS78, hl78⟩ := stpR_heap h7 hHS8
      replace hl78 : load W7 heap8 ps7 ≤ load W7 heap7 ps7 + 2 := hl78
      by_cases hb1t : b1 = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hb1t), spec_ok]
        have hRGv := hb1.mp hb1t
        exact compOkPost hid1 hA1 hwq (hS17.trans hS78) hcs8 (le_trans hl78 (by omega)) hafin hsets
          (compute_final (C := C) (rds := rds) (π := π) (rd := rd) h2 h3 h4 h5 h6 h7 hS3 hS4 hS5 hS6 hS7
            hS78 fin2 fin3 fin4' fin5 fin6 hKx6 fin7 hsup2 hrd sG sE sP sB hCB7 hel7
            (placesOf_iff (placesOf_mono hS78.1.pre hfam7) fun σ =>
              ⟨fun h => Or.inl h, fun h => h.resolve_right fun ⟨⟨_, hng⟩, _⟩ => hng hRGv⟩)
            hP6 hb)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hb1t)]
        have hnRG : ¬ QueryDepthW.Family.RowsGiven w π := fun h => hb1t (hb1.mpr h)
        have h8 := hS78.1.rep
        have hw8 := hS78.1.wf
        have hp8 := heapExtends_place hS78.1.ext hp7
        have hpl8 : ps7.length ≤ load W7 heap8 ps7 := by unfold load; omega
        have hr9 : ps7.length + 2 ≤ Usize.max := by
          have := room1 _ (show ps7.length ≤ X7 + 3 by omega); omega
        step with id_R hwe hw8 h8 hp8 hr9
          as ⟨i4, W8, ps8, hS89, hid9, hl9⟩
        replace hl9 : load W8 heap8 ps8 ≤ load W7 heap8 ps7 + 1 := hl9
        have hpl9 : ps8.length ≤ load W8 heap8 ps8 := by unfold load; omega
        have hr10 : ps8.length + 2 ≤ Usize.max := by
          have := room1 _ (show ps8.length ≤ X7 + 3 by omega); omega
        step with placesOf_insert (placesOf_mono (hS78.trans hS89).1.pre hfam7) hid9 hr10
          as ⟨u9, fams, hfamz⟩
        exact compOkPost hid1 hA1 hwq ((hS17.trans hS78).trans hS89) hcs8
          (le_trans hl9 (by omega)) hafin hsets
          (compute_final (C := C) (rds := rds) (π := π) (rd := rd) h2 h3 h4 h5 h6 h7 hS3 hS4 hS5 hS6 hS7
            (hS78.trans hS89) fin2 fin3 fin4' fin5 fin6 hKx6 fin7 hsup2 hrd sG sE sP sB hCB7
            hel7 (placesOf_iff hfamz fun σ => or_congr Iff.rfl
              ⟨fun h => ⟨⟨htop, hnRG⟩, h⟩, fun h => h.2⟩) hP6 hb)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hbtt), spec_ok]
      have hntop : ¬ ∃ P, CB = .top P := fun h => hbtt (hbt.mpr h)
      exact compOkPost hid1 hA1 hwq hS17 hcs7' (by omega) hafin hsets
        (compute_final (C := C) (rds := rds) (π := π) (rd := rd) h2 h3 h4 h5 h6 h7 hS3 hS4 hS5 hS6 hS7
            (StpR.refl hw7 h7) fin2 fin3 fin4' fin5 fin6 hKx6 fin7 hsup2 hrd sG sE sP sB hCB7 hel7
          (placesOf_iff hfam7 fun σ =>
            ⟨fun h => Or.inl h, fun h => h.resolve_right fun ⟨⟨ht, _⟩, _⟩ => hntop ht⟩)
          hP6 hb)

end Lemma.Link.QueryWorld
