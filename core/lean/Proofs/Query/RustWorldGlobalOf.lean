module
public import Proofs.Query.RustWorldGlobalCount
public import Proofs.Query.RustWorldGlobalPlaces
public import Proofs.Query.RustWorldEnsure3
public import Proofs.Query.RustWorldGlobalRetry

/-! Part C9d of goal 5: `World::global_reads_of` (`GlobalReadsOfSpec`). A hit of the memo copies
its set (`globals_hit`); otherwise the units of the member (`nameable_units`), the edges of the
sites (`site_edges`) and the definitions that lead to a unit (`leads_to_units`); with no unit, no
global read (`globalRead_of_empty`); else the walk from the root instance (`global_walk_spec`), the
three loops over its instances (`wanted_own_spec`, `wanted_closure_spec`, `wanted_steps_spec`),
whose places with the edges of the walk stand for exactly the global reads (`globals_exact`), and
the write of the memo (`globalsMemo_write`). The bound of the walk is of the program only
(`globB`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomUnit Lemma.Ir.Hnf

/-! ## The bound of `global_reads_of` -/

/-- The bound of the size of the walk of `global_reads_of` from the size `n` of the world: `walkF`
at the counts of the program (`2^60` entries of the table of applications, `allUnits`, `memMax`),
iterated once per instance of the walks (`instBound`), from `n` and the root instance. -/
noncomputable def globB (g : Nat → Nat) (w : World) (n : Nat) : Nat :=
  (walkF (walkG g) (2 ^ 60) (allUnits w.ctx.prog) (memMax w.ctx.prog))^[instBound w] (n + 2)

/-- The growth of the size of the world by `global_reads_of`: the walk, and the room of the loops
after it (`2 M + 2` for `M` places). -/
noncomputable def globF (g : Nat → Nat) (w : World) (n : Nat) : Nat := 2 * globB g w n + 5

theorem grows_globB {g : Nat → Nat} (hg : Grows g) (w : World) : Grows (globB g w) := by
  have hW := grows_walkF (grows_walkG hg) (2 ^ 60) (allUnits w.ctx.prog) (memMax w.ctx.prog)
  refine ⟨fun a b hab => iterate_mono hW _ (by omega), fun n => ?_⟩
  have := le_iterate hW (instBound w) (n + 2)
  unfold globB
  omega

theorem grows_globF {g : Nat → Nat} (hg : Grows g) (w : World) : Grows (globF g w) := by
  have hB := grows_globB hg w
  exact ⟨fun a b hab => by unfold globF; have := hB.1 hab; omega,
    fun n => by unfold globF; have := hB.2 n; omega⟩

/-- **The bound of the walk at the counts of a world** is within `globB`. -/
theorem walkB_le {g : Nat → Nat} (hg : Grows g) (w : World) {NE NU : Nat} (hNE : NE ≤ 2 ^ 60)
    (hNU : NU ≤ allUnits w.ctx.prog) {a b : Nat} (hab : a ≤ b + 2) :
    (walkF (walkG g) NE NU (memMax w.ctx.prog))^[instBound w] a ≤ globB g w b := by
  have hW := grows_walkF (grows_walkG hg) (2 ^ 60) (allUnits w.ctx.prog) (memMax w.ctx.prog)
  exact (iterate_le_of_le (fun x => walkF_le_counts (grows_walkG hg) hNE hNU le_rfl x) hW _ a).trans
    (iterate_mono hW _ hab)

/-! ## The world with a new memo -/

/-- A world of the model with another memo that `GlobalsMemo` holds of. -/
theorem worldRep_memo {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {W : eval.query.world.World} {w : World} {wid : Bool} {ps : List Place} {T : List Key}
    (h : WorldRep nodes heap W w wid ps T) {kt : eval.table.KeyTable}
    {v : alloc.vec.Vec eval.query.world.Globals}
    (hm : GlobalsMemo heap { W with globals := kt, global_sets := v } w ps T) :
    WorldRep nodes heap { W with globals := kt, global_sets := v } w wid ps T :=
  ⟨h.kind, h.table, h.canonLen, h.swapsLen, h.finishedLen, h.waitingLen, h.askedLen, h.undecided,
    h.canon, h.finished, h.classes, h.reached, h.renamer, h.swapsLe, h.askedDem, h.askedFin,
    h.depths, h.rowsLimit, h.depthLimit, h.askedNodup, hm, h.finCanon, h.canonFin⟩

/-! ## The start of the walk -/

/-- **The root instance is an instance of the walks with its roots first.** -/
theorem walkInst_root (w : World) (T : List Key) :
    WalkInst w (.mk w.ctx.prog.root [] []) ∧ RootsFirst w T [] := by
  refine ⟨⟨⟨[], .root⟩, [], w.ctx.prog.root, List.Forall₂.nil,
    (Ctx.sitesRight w.ctx [] w.ctx.prog.root).mpr Site.root⟩, fun n hn => (no_root_nil hn).elim⟩

/-- The index of the root instance alone. -/
theorem instIndex_root {root : Usize} {kt kt1 : eval.table.KeyTable} (hkt : kt.entries.val = [])
    {added : Bool} (hins : Inserted kt (root, 0#usize, 0#usize) 0#usize (added, kt1))
    (hwf : WfKeyTable kt1) : InstIndex [root] kt1 := by
  rcases hins with ⟨-, -, hent⟩ | ⟨-, ⟨e, he, -⟩, -⟩
  · rw [hkt, List.nil_append] at hent
    refine ⟨hwf, by rw [hent]; rfl, fun k i hi => ?_, fun a b c v hv => ?_⟩
    · cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        simp [keyGet, hent]
      | succ k => simp at hi
    · simp only [keyGet, hent, List.find?_cons, List.find?_nil] at hv
      split at hv
      · rename_i hx
        simp only [Bool.and_eq_true, beq_iff_eq] at hx
        simp only [Option.map_some, Option.some.injEq] at hv
        subst hv
        exact ⟨by simpa using hx.1.2.symm, by simpa using hx.2.symm, root, rfl, hx.1.1⟩
      · cases hv
  · rw [hkt] at he
    cases he

/-- **The invariant of the walk at its start** (`TourInv` after no instance): the root instance
alone, indexed, no edge, no step, no own set. -/
theorem tourInv_start {nodes : List ir.program.Node} {w : World} {wid : Bool}
    {G : List Key → Prop} {leads : List Bool} {units : List (Usize × Usize × Usize)}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap) (h : WorldRep nodes heap W w wid ps T)
    (hG : G T) {root : Usize} (hroot : InstanceRep nodes heap root.val (.mk w.ctx.prog.root [] []))
    {v : alloc.vec.Vec Usize} (hv : v.val = [root]) {kt kt1 : eval.table.KeyTable}
    (hkt : kt.entries.val = []) (hktw : WfKeyTable kt) {added : Bool}
    (hins : Inserted kt (root, 0#usize, 0#usize) 0#usize (added, kt1)) (hwf : WfKeyTable kt1)
    (is : eval.query.table.IdSet) :
    TourInv nodes w wid G leads units W heap ps T
      { insts := v, index := kt1, own := alloc.vec.Vec.new eval.query.table.IdSet,
        steps := alloc.vec.Vec.new (Usize × Usize × eval.query.table.IdSet), made := kt }
      { places := is, edges := alloc.vec.Vec.new (Usize × Usize × Usize) } W heap ps T
      { insts := v, index := kt1, own := alloc.vec.Vec.new eval.query.table.IdSet,
        steps := alloc.vec.Vec.new (Usize × Usize × eval.query.table.IdSet), made := kt }
      { places := is, edges := alloc.vec.Vec.new (Usize × Usize × Usize) } 0 := by
  obtain ⟨hwi, hrf⟩ := walkInst_root w T
  refine ⟨Nat.zero_le _, ⟨heapExtends_refl _, hw, hcs, rfl, keepsR_refl W, List.prefix_refl _,
    List.prefix_refl _, hG, h⟩, by rw [hv]; exact instIndex_root hkt hins hwf,
    ⟨hktw, by simp [hkt]⟩, List.prefix_refl _, List.prefix_refl _, rfl,
    fun e he => .inl he, fun i hi => ?_, fun i hi => ?_, fun j h1 h2 => by omega, by simp,
    [], rfl, by simp, fun j mine news h1 h2 => by simp at h2⟩
  · rw [hv, List.mem_singleton] at hi
    subst hi
    exact ⟨_, hroot, hwi, hrf⟩
  · rw [hv, List.mem_singleton] at hi
    subst hi
    exact ⟨_, [], [], hroot, Or.inl ⟨rfl, fun n hn => no_root_nil hn⟩, List.nil_prefix, .nil⟩

theorem le_globB {g : Nat → Nat} (hg : Grows g) (w : World) (n : Nat) : n + 2 ≤ globB g w n :=
  le_iterate (grows_walkF (grows_walkG hg) (2 ^ 60) (allUnits w.ctx.prog) (memMax w.ctx.prog))
    (instBound w) (n + 2)

/-! ## What the finished walk recorded -/

section Tour

variable {nodes : List ir.program.Node} {w : World} {leads : List Bool}
  {units : List (Usize × Usize × Usize)} {T : List Key} {heap : eval.heap.Heap} {ps : List Place}
  {insts : List Usize} {gedges : List (Usize × Usize × Usize)}
  {own : alloc.vec.Vec eval.query.table.IdSet}
  {Ls : List (List (Usize × Usize × eval.query.table.IdSet))}

/-- **An own set of a walked instance holds ids of the table.** -/
theorem tour_own (hLs : Ls.length = own.val.length)
    (hwk : ∀ (j : Usize) mine news, own.val[j.val]? = some mine → Ls[j.val]? = some news →
      Walked nodes w leads units T heap ps insts gedges j mine news)
    {s : eval.query.table.IdSet} (hs : s ∈ own.val) :
    ∃ ys, IdSetRep s ys ∧ ∀ y ∈ ys, y < ps.length := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hs
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨u, rfl⟩ := exists_index own hjl
  obtain ⟨news, hnews⟩ : ∃ news, Ls[u.val]? = some news :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨-, -, -, -, -, ps1, -, -, -, -, -, -, h6, h7, -⟩ := hwk u s news hj hnews
  obtain ⟨xs, hxs, hxl⟩ := h7
  exact ⟨xs, hxs, fun y hy => lt_of_lt_of_le (hxl y hy) h6.length_le⟩

/-- **A step of the walk is from a walked instance to an instance of the walk, and holds ids of the
table.** -/
theorem tour_step (hLs : Ls.length = own.val.length)
    (hwk : ∀ (j : Usize) mine news, own.val[j.val]? = some mine → Ls[j.val]? = some news →
      Walked nodes w leads units T heap ps insts gedges j mine news)
    {st : Usize × Usize × eval.query.table.IdSet} (hst : st ∈ Ls.flatten) :
    st.1.val < own.val.length ∧ st.2.1.val < insts.length ∧
      ∃ ys, IdSetRep st.2.2 ys ∧ ∀ y ∈ ys, y < ps.length := by
  obtain ⟨j, c, news, hj, hc⟩ := mem_flatten_idx hst
  have hjl : j < own.val.length := hLs ▸ (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨u, rfl⟩ := exists_index own hjl
  obtain ⟨mine, hmine⟩ : ∃ mine, own.val[u.val]? = some mine :=
    ⟨_, List.getElem?_eq_getElem hjl⟩
  obtain ⟨ci, I, D, W1, heap1, ps1, chs, -, -, -, -, -, h6, -, -, -, ⟨T1, -, hcf, -⟩, -, h11⟩ :=
    hwk u mine news hmine hj
  obtain ⟨ch, -, hso⟩ := h11 c st hc
  obtain ⟨hst1, I', xs, -, -, ⟨T0, ci', e, -, -, hci', -⟩, ys, hys, hyi⟩ := hso
  refine ⟨by rw [hst1]; exact hjl, (List.getElem?_eq_some_iff.mp hci').1, ys, hys, fun y hy => ?_⟩
  obtain ⟨x, -, j', hj', rfl⟩ := (hyi y).mp hy
  obtain ⟨π, ks, -, -, hp, -⟩ := hcf.1 x j' hj'
  exact lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hp).1 h6.length_le

end Tour

/-! ## `World::global_reads_of` -/

/-- **`GlobalReadsOfSpec` holds** at the bound `globF` of the program, from the planner facts
`Annotations.Representable` (the room of `site_edges`: fewer than `2^60` applications,
`app_entries_lt`) and `Program.HnfRoom` (the room of `nameable_units`). The walk keeps the memo
(`KeepsR` of `TourPost`, `MemoKeep`), so the entry `global_reads_of` inserts is new. -/
theorem globalReadsOfSpec_holds {nodes : List ir.program.Node} {w : World} {A : Annotations}
    {L : Limits} (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) {G : List Key → Prop} (hGM : ∀ T', G T' → GoodMet w T')
    (hReach : wid = true → WorldCheck w A (Reach w))
    (hAR : Annotations.Representable w.ctx.prog w.ctx.ann) (hH : w.ctx.prog.HnfRoom w.ctx.ann) :
    GlobalReadsOfSpec nodes w wid (globF g w) G := by
  intro W heap ps T d l D m hc hh hw hcs h hG hreq hD hm hGc hroom
  have hn : WfExprs nodes := hh.wfExprs
  have h64 : Usize.max = 2 ^ 64 - 1 := room_usize_max hc.repr.1
  have hsh : Shaped w.ctx.prog w.ctx.ann := E.ann ▸ E.shaped
  have hsc : Scoped w.ctx.prog w.ctx.ann := E.ann ▸ E.scope
  have htyped : WellTyped w.ctx.prog w.ctx.ann := E.ann ▸ E.typed
  have hq : wq W heap ps T = load W heap ps + T.length + W.reached.entries.val.length := rfl
  have hBq := le_globB hg w (wq W heap ps T)
  have hFq : globF g w (wq W heap ps T) = 2 * globB g w (wq W heap ps T) + 5 := rfl
  have hld : load W heap ps = heap.cells.val.length + kidsSum heap heap.cells.val.length +
      W.renamer.memo.entries.val.length + ps.length := rfl
  unfold eval.query.world.World.global_reads_of
  obtain ⟨o, hO, ho⟩ := spec_imp_exists (get_spec W.globals (d, l, 0#usize) h.globals.1)
  rw [hO, bind_ok]
  cases o with
  | some k =>
    -- a hit of the memo
    have hk : keyGet W.globals d.val l.val 0 = some k.val := by simpa using ho.symm
    obtain ⟨-, G0, P, E0, h1, h2, h3, h5, h6, h7, -, h4⟩ := h.globals.2.2.2 d.val l.val 0 k.val hk
    dsimp only
    rw [alloc.vec.Vec.index_slice_index, (vec_index_usize_eq_ok_iff _ _ _).mpr h1, bind_ok]
    have hl : P.length ≤ ps.length := length_le_of_rep h2.1 h3
    have hpq : ps.length ≤ wq W heap ps T := by rw [hq, hld]; omega
    refine spec_bind (globals_copy_spec h2 (by omega)) fun r hr => ?_
    rw [spec_ok]
    refine ⟨ps, T, heapExtends_refl _, hw, rfl, ⟨keepsA_refl W, recKeep_same rfl⟩,
      List.prefix_refl _, List.prefix_refl _, hG, h, ?_, ?_, ?_, fun x => x⟩
    · show wq W heap ps T ≤ globF g w (wq W heap ps T) + wq W heap ps T
      omega
    · intro r' hr'
      simp only [core.result.Result.Ok.injEq] at hr'
      subst hr'
      exact ⟨P, E0, hr, h5, h6, h7, h4.2.2⟩
    · intro e he
      simp at he
  | none =>
    have hmiss : keyGet W.globals d.val l.val 0 = none := by simpa using ho.symm
    dsimp only
    have V := vEnv_of_w hc hh hAR
    have hNE : W.ctx.tables.application_of.entries.val.length < 2 ^ 60 :=
      app_entries_lt_w hc hh hAR
    obtain ⟨units, hU1, hu⟩ := spec_imp_exists (nameable_units_spec V hH d l ⟨D, m, hD, hm⟩)
    rw [hU1, bind_ok]
    obtain ⟨edges, hE1, hel, hok, hall, -, -⟩ := spec_imp_exists (site_edges_spec W.ctx w.ctx.prog
      w.ctx.ann V.tables V.prog V.app (by have := V.room; omega))
    rw [hE1, bind_ok]
    have hE : ∀ (d' : Nat) v, (alloc.vec.Vec.deref edges).val[d']? = some v →
        ∀ x ∈ v.val, x.2.val < (alloc.vec.Vec.deref edges).val.length := by
      intro d' v hv x hx
      rw [Lemma.Proofs.deref_val] at hv ⊢
      rw [hel]
      exact siteEdge_lt hsh hsc htyped (edgeOk_siteEdge (hok d' v hv x hx))
    have hUl : ∀ x ∈ (alloc.vec.Vec.deref units).val,
        x.1.val < (alloc.vec.Vec.deref edges).val.length := by
      intro x hx
      rw [Lemma.Proofs.deref_val] at hx ⊢
      rw [hel]
      exact units_def_lt hu x hx
    obtain ⟨leads, hL1, hll, hleads⟩ := spec_imp_exists (leads_to_units_spec _ _ hE hUl)
    rw [hL1, bind_ok]
    obtain ⟨is, hI1, his⟩ := spec_imp_exists idSet_new_spec
    rw [hI1, bind_ok]
    rw [show alloc.vec.Vec.is_empty units = ok (decide (units.val.length = 0)) from rfl, bind_ok]
    have hroomG := globals_room h.globals hc.repr h64
    by_cases hue : units.val = []
    · -- no unit: no global read
      have hdec : decide (units.val.length = 0) = true := by simp [hue]
      simp only [hdec, ↓reduceIte]
      step with insert_spec W.globals (d, l, 0#usize) (alloc.vec.Vec.len W.global_sets)
        h.globals.1 (fun _ => by omega) as ⟨added, kt, hins, hwf⟩
      have hGr : GlobalsRep heap { places := is, edges := alloc.vec.Vec.new (Usize × Usize × Usize) }
          [] [] := ⟨his, by simp⟩
      obtain ⟨g0, hC1, hg0⟩ := spec_imp_exists (globals_copy_spec hGr (by simp; omega))
      rw [hC1, bind_ok]
      obtain ⟨v, hv1, hvv⟩ := vpush_ok W.global_sets g0 (by rw [h.globals.2.1]; omega)
      rw [hv1, bind_ok, spec_ok]
      have hiff : ∀ ρ, GlobalRead w d.val l.val ρ ↔ GlobalsHold ps [] [] ρ := fun ρ =>
        ⟨fun hr => (globalRead_of_empty hu hue hr).elim, fun ⟨x, hx, _⟩ => by cases hx⟩
      have hEw0 : EdgesWf w [] := by
        refine ⟨?_, ?_⟩
        · intro F rel F' hx
          cases hx
        · intro e hx
          cases hx
      have hPw0 : PlacesWf w ps T [] [] := fun x hx => by cases hx
      have hEF0 : EdgesFirstMet w T [] := fun F rel F' hx => by cases hx
      have hM := globalsMemo_write h.globals hD hm hmiss (key := (d, l, 0#usize)) rfl rfl rfl
        (i := alloc.vec.Vec.len W.global_sets) (by simp) hins hwf
        (W' := { W with globals := kt, global_sets := v }) hvv hg0 (by simp) hEw0 hPw0 hEF0
        (fun e he => by cases he) List.nodup_nil (fun e he => by cases he) hiff
      exact ⟨ps, T, heapExtends_refl _, hw, rfl, ⟨keepsA_refl W, recKeep_same rfl⟩,
        List.prefix_refl _, List.prefix_refl _, hG, worldRep_memo h hM, by show wq W heap ps T ≤ _; omega,
        fun r hr => by
          simp only [core.result.Result.Ok.injEq] at hr
          subst hr
          exact ⟨[], [], hGr, hEw0, hPw0, hEF0, hiff⟩,
        fun e he => by simp at he, fun x => x⟩
    · -- the walk
      have hdec : decide (units.val.length = 0) = false := by simp [hue]
      simp only [hdec, Bool.false_eq_true, ↓reduceIte]
      have hrt : NatRep W.ctx.program.root w.ctx.prog.root := hc.agree.prog.2.2.1
      have hp0 : PathRep heap (0#usize).val [] := PathRep.nil hw.1
      have hcl : heap.cells.val.length + 2 ≤ Usize.max := by omega
      obtain ⟨root, heap1, hmk, hstep1, hroot⟩ := make_instance_step hn hw hcl hrt hp0
      have hcs1 : CellsSmall heap1 := make_instance_small hn hw hcl hrt hp0 hmk hcs
      have hmkS : eval.cells.make_instance heap W.ctx.program.root 0#usize
          (alloc.vec.Vec.new eval.heap.Arg) ⦃ r => r = (root, heap1) ⦄ := by
        rw [hmk, spec_ok]
      step with hmkS as ⟨root', heap1', hrr, hrh⟩
      subst root' heap1'
      obtain ⟨kt, hkt, hkte, hktw⟩ := keyTable_new_ok
      rw [hkt, bind_ok]
      obtain ⟨v, hv1, hvv⟩ := vpush_ok (alloc.vec.Vec.new Usize) root (by simp [h64])
      rw [hv1, bind_ok]
      step with insert_spec kt (root, 0#usize, 0#usize) 0#usize hktw (fun _ => by rw [hkte, h64]; simp)
        as ⟨added, kt1, hins1, hwf1⟩
      have hext1 : HeapExtends heap heap1 := hstep1.1
      have hw1 : WfHeap nodes heap1 := hstep1.2.1
      have h1 : WorldRep nodes heap1 W w wid ps T := worldRep_mono hext1 h
      have hreq1 := gv_requestRep_ext hext1 hreq
      have hload1 : load W heap1 ps ≤ load W heap ps + 2 := by
        have := hstep1.2.2
        unfold load
        omega
      have hwalk := walkSpec_holds E hg hK hn hc wid
      have hK' : KidsSpec nodes (walkG g) := kidsSpec_mono (le_walkG hg) hK
      have hsite : SiteSpec nodes W.ctx w := siteSpec_holds hc.agree (fun k dd hk => by
        obtain ⟨D', hD'⟩ := site_def_w E htyped hk
        have := (List.getElem?_eq_some_iff.mp hD').1
        have := hc.repr.2.2.1.1
        omega)
      have hu' : (alloc.vec.Vec.deref units).val.map vals3 =
          if NUGate w.ctx.prog w.ctx.ann d.val l.val then
            nameableUnits w.ctx.prog w.ctx.ann d.val l.val else [] := by
        rw [Lemma.Proofs.deref_val]; exact hu
      have hne' : (alloc.vec.Vec.deref units).val ≠ [] := by rw [Lemma.Proofs.deref_val]; exact hue
      have hok' : ∀ d v, edges.val[d]? = some v → ∀ x ∈ v.val, EdgeOk w.ctx.prog w.ctx.ann d x :=
        hok
      have hleads' : ∀ x b, (alloc.vec.Vec.deref leads).val[x]? = some b →
          (b = true ↔ LeadsE edges.val (UnitDef (alloc.vec.Vec.deref units).val) x) := by
        intro x b hx
        rw [Lemma.Proofs.deref_val] at hx
        have := hleads x b hx
        rwa [Lemma.Proofs.deref_val] at this
      have hlen' : (alloc.vec.Vec.deref leads).val.length = w.ctx.prog.definitions.length := by
        rw [Lemma.Proofs.deref_val, hll, Lemma.Proofs.deref_val, hel]
      have hNU : (alloc.vec.Vec.deref units).val.length ≤ allUnits w.ctx.prog :=
        units_length_le hu'
      have hQ0 : walkQ W heap1 ps T
          { insts := v, index := kt1, own := alloc.vec.Vec.new eval.query.table.IdSet,
            steps := alloc.vec.Vec.new (Usize × Usize × eval.query.table.IdSet), made := kt }
          { places := is, edges := alloc.vec.Vec.new (Usize × Usize × Usize) } ≤
          wq W heap ps T + 2 := by
        simp only [walkQ, wq]
        simp
        omega
      have hB := walkB_le hg w (le_of_lt hNE) hNU hQ0
      obtain ⟨R, hR, hpost⟩ := spec_imp_exists (global_walk_spec hn E (grows_walkG hg) hK' hc
        hwalk hreq1 hsite hGM hGc hReach hok' hall (alloc.vec.Vec.deref units) hu' hne'
        (fun sd => by rw [Lemma.Proofs.deref_val]; exact unitsOk_of hc hu sd)
        (alloc.vec.Vec.deref leads) hleads' hlen' _ _ (by omega)
        (tourInv_start hw1 hcs1 h1 hG hroot hvv hkte hktw hins1 hwf1 is))
      obtain ⟨res, self1, heap2, gw, out⟩ := R
      have hRS : eval.query.world.World.global_walk W heap1 (alloc.vec.Vec.deref units)
          (alloc.vec.Vec.deref leads)
          { insts := v, index := kt1, own := alloc.vec.Vec.new eval.query.table.IdSet,
            steps := alloc.vec.Vec.new (Usize × Usize × eval.query.table.IdSet), made := kt }
          { places := is, edges := alloc.vec.Vec.new (Usize × Usize × Usize) }
          ⦃ r => r = (res, self1, heap2, gw, out) ⦄ := by
        rw [hR, spec_ok]
      step with hRS as ⟨res', self1', heap2', gw', out', e1, e2, e3, e4, e5⟩
      subst res' self1' heap2' gw' out'
      cases res with
      | Err e =>
        dsimp only [TourPost] at hpost
        rw [branch_err', bind_ok]
        dsimp only
        rw [from_residual_err', bind_ok, spec_ok]
        obtain ⟨ps2, T2, ⟨he2, hw2, hcs2, hctx2, hKR2, hps2, hT2, hG2, hrep2⟩, hQ2, σ, hσ, hdem,
          hun⟩ := hpost
        refine ⟨ps2, T2, heapExtends_trans hext1 he2, hw2, hctx2, ⟨hKR2.1, hKR2.2.1⟩, hps2, hT2,
          hG2, hrep2,
          ?_, fun r hr => by simp at hr, fun e' he' => ?_, fun _ => hcs2⟩
        · dsimp only
          omega
        · simp only [core.result.Result.Err.injEq] at he'
          subst he'
          exact ⟨σ, hσ, hdem, hun⟩
      | Ok u =>
        dsimp only [TourPost] at hpost
        rw [branch_ok', bind_ok]
        dsimp only
        obtain ⟨ps2, T2, ⟨hk2, ⟨he2, hw2, hcs2, hctx2, hKR2, hps2, hT2, hG2, hrep2⟩, hix, htab, hpi,
          hpe, hpl, hek, hins, hspl, hnew, hol, Ls, hLsl, hst, hwk⟩, hQ2⟩ := hpost
        have hLs' : Ls.length = gw.own.val.length := by rw [hLsl, hol]
        have hst' : gw.steps.val = Ls.flatten := by rw [hst]; simp
        have hpq2 : ps2.length ≤ walkQ self1 heap2 ps2 T2 gw out := by
          simp only [walkQ, wq, load]; omega
        have hM : 2 * ps2.length + 2 ≤ Usize.max := by omega
        have hP0 : IdSetRep out.places [] := by rw [hpl]; exact his
        step with wanted_own_spec self1 gw.own hM (fun s hs => tour_own hLs' hwk hs) out
          (alloc.vec.Vec.new Bool) 0#usize (by simp) hP0 (by simp) (by simp)
          (fun j s ys hj => by simp at hj) as ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, out1, wanted', hr0, hed1, hwl1, hwv1, P1, hP1, hP1M, hP1i⟩
        simp only [wdone, Prod.mk.injEq] at hr0
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hr0
        have hTS := fun st (hs : st ∈ gw.steps.val) => tour_step hLs' hwk (hst' ▸ hs)
        step with wanted_closure_spec c24.val gw.steps
          (fun st hs => by
            obtain ⟨h1, h2, -⟩ := hTS st hs
            rw [hwl1, hol]; exact ⟨by rw [← hol]; exact h1, h2⟩)
          c24 true rfl (fun _ h => h) (fun _ h => Wanted.own h) (fun h => by cases h)
          as ⟨wanted1, hwl2, hwv2⟩
        step with wanted_steps_spec c23 gw.steps wanted1 hM
          (fun st hs => by
            obtain ⟨-, h2, ys, hys, hysM⟩ := hTS st hs
            exact ⟨by rw [hwl2, hwl1, hol]; exact h2, ys, hys, hysM⟩)
          0#usize (by simp) hP1 hP1M as ⟨out2, hed2, P2, hP2, hP2M, hP2i⟩
        have hmiss1 : keyGet self1.globals d.val l.val 0 = none := by
          rw [hKR2.2.2.1]; exact hmiss
        have hroomG2 := globals_room hrep2.globals hc.repr h64
        step with insert_spec self1.globals (d, l, 0#usize) (alloc.vec.Vec.len self1.global_sets)
          hrep2.globals.1 (fun _ => by omega) as ⟨added2, kt5, hins5, hwf5⟩
        have hek'' : ∀ e ∈ out.edges.val, EdgeKeyOk w T2 heap2 e ∧ EdgeRoot T2 heap2 e :=
          fun e he => (hek e he).resolve_left (by simp)
        have hek' : ∀ e ∈ out.edges.val, EdgeKeyOk w T2 heap2 e := fun e he => (hek'' e he).1
        have hLs2 : Ls.length = gw.own.val.length := hLs'
        have h0 : ∃ ci, gw.insts.val[0]? = some ci ∧
            InstanceRep nodes heap2 ci.val (.mk w.ctx.prog.root [] []) :=
          ⟨root, getElem?_of_prefix hpi (by rw [hvv]; rfl), gv_instanceRep_ext he2 hroot⟩
        have hw0 : ∀ (j : Nat) b, c24.val[j]? = some b →
            ∃ s ys, gw.own.val[j]? = some s ∧ IdSetRep s ys ∧ b = !ys.isEmpty := by
          intro j b hj
          have hjl : j < gw.own.val.length := hwl1 ▸ (List.getElem?_eq_some_iff.mp hj).1
          obtain ⟨ys, hys, -⟩ := tour_own hLs' hwk (List.getElem_mem hjl)
          have := hwv1 j _ ys (List.getElem?_eq_getElem hjl) hys
          rw [hj, Option.some.injEq] at this
          exact ⟨_, ys, List.getElem?_eq_getElem hjl, hys, this⟩
        have hPx : ∀ x, x ∈ P2 ↔ (∃ (i : Nat) (s : eval.query.table.IdSet) (ys : List Nat),
            gw.own.val[i]? = some s ∧ IdSetRep s ys ∧ x ∈ ys) ∨
            ∃ st ∈ Ls.flatten, Wanted c24.val Ls.flatten st.2.1.val ∧
              ∃ ys, IdSetRep st.2.2 ys ∧ x ∈ ys := by
          intro x
          rw [hP2i, hP1i]
          constructor
          · rintro ((h | ⟨i, s, ys, -, h1, h2, h3⟩) | ⟨i, st, ys, -, h1, h2, h3, h4⟩)
            · simp at h
            · exact .inl ⟨i, s, ys, h1, h2, h3⟩
            · have hm := List.mem_of_getElem? h1
              have := (hwv2 _ _ h2).mp rfl
              rw [hst'] at hm this
              exact .inr ⟨st, hm, this, ys, h3, h4⟩
          · rintro (⟨i, s, ys, h1, h2, h3⟩ | ⟨st, hm, hW, ys, h3, h4⟩)
            · exact .inl (.inr ⟨i, s, ys, Nat.zero_le _, h1, h2, h3⟩)
            · have hm' : st ∈ gw.steps.val := hst' ▸ hm
              obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm'
              have hsl : st.2.1.val < wanted1.val.length := by
                rw [hwl2, hwl1, hol]; exact (hTS st hm').2.1
              obtain ⟨b, hb⟩ : ∃ b, wanted1.val[st.2.1.val]? = some b :=
                ⟨_, List.getElem?_eq_getElem hsl⟩
              have hbt : b = true := (hwv2 _ _ hb).mpr (hst' ▸ hW)
              subst hbt
              exact .inr ⟨i, st, ys, Nat.zero_le _, hi, hb, h3, h4⟩
        obtain ⟨Es, hEs, hEw, hiff⟩ := globals_exact E hok' hall hu' hne' hleads' hlen' (hGM T2 hG2) hw2
          hix hek' hins hLs2 hol hwk h0 c24.val hw0 hwl1 hPx
        have hGR : GlobalsRep heap2 out2 P2 Es := ⟨hP2, by rw [hed2, hed1]; exact hEs⟩
        have hPw : PlacesWf w ps2 T2 P2 Es :=
          placesWf_walk E hEs hins hspl hLs2 hwk fun x hx => by
            rcases (hPx x).mp hx with ⟨i, s, ys, h1, h2, h3⟩ | ⟨st, hm, -, ys, h3, h4⟩
            · exact .inl ⟨i, s, ys, h1, h2, h3⟩
            · exact .inr ⟨st, hm, ys, h3, h4⟩
        have hEF : EdgesFirstMet w T2 Es := edgesFirstMet_of_rep hEs hek'
        have hP2l : P2.length ≤ ps2.length := length_le_of_rep hP2 hP2M
        step with globals_copy_spec hGR (by omega) as ⟨g8, hg8⟩
        obtain ⟨v8, hv8, hvv8⟩ := vpush_ok self1.global_sets g8
          (by rw [hrep2.globals.2.1]; omega)
        rw [hv8, bind_ok, spec_ok]
        have hM8 := globalsMemo_write hrep2.globals hD hm hmiss1 (key := (d, l, 0#usize)) rfl rfl rfl
          (i := alloc.vec.Vec.len self1.global_sets) (by simp) hins5 hwf5
          (W' := { self1 with globals := kt5, global_sets := v8 }) hvv8 hg8 hP2M hEw hPw hEF
          (keys_of_edgeRoots hGR fun e he => (hek'' e (by rw [hed2, hed1] at he; exact he)).2)
          (keys_nodup_of_rep hw2 hEs (edges_nodup_of_table htab))
          (keys_globalRoot_of_rep hEs hek') hiff
        have hwq2 : wq self1 heap2 ps2 T2 ≤ walkQ self1 heap2 ps2 T2 gw out := by
          simp only [walkQ]; omega
        refine ⟨ps2, T2, heapExtends_trans hext1 he2, hw2, hctx2, ⟨hKR2.1, hKR2.2.1⟩, hps2, hT2,
          hG2, worldRep_memo hrep2 hM8, ?_, fun r hr => ?_, fun e he => by simp at he, fun _ => hcs2⟩
        · show wq self1 heap2 ps2 T2 ≤ _
          omega
        · simp only [core.result.Result.Ok.injEq] at hr
          subst hr
          exact ⟨P2, Es, hGR, hEw, hPw, hEF, hiff⟩

/-! ## `World::global_reads` -/

/-- **`World::global_reads`**: the global reads of the member `l` of the definition `d`
(`GlobalRead`, over the ids `P` of the table and the keys `E` of its edges), after `ensure` has
finished every place the walk demanded (`GlobalDem`, in the finite set `D`, `ensure` right for
each, lower than the places waiting). The world stays a world of the model and keeps what `ensure`
keeps. Premises of `globalReadsOfSpec_holds`. -/
theorem global_reads_spec {nodes : List ir.program.Node} {w : World} {A : Annotations}
    {L : Limits} (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) {gc : Nat → Nat} (hgc : Monotone gc)
    {G : List Key → Prop} {Ask : List Key → Place → Prop} {DE : Finset Place}
    (hGM : ∀ T', G T' → GoodMet w T') (hReach : wid = true → WorldCheck w A (Reach w))
    (hAR : Annotations.Representable w.ctx.prog w.ctx.ann) (hH : w.ctx.prog.HnfRoom w.ctx.ann)
    {W : eval.query.world.World} (hc : WCtx nodes W.ctx w) {heap : eval.heap.Heap}
    (hh : WHeap nodes W.ctx heap w) (hreq : RequestRep heap W.ctx.request w.ctx.req)
    {ps : List Place} {T : List Key}
    (hw : WfHeap nodes heap) (hsm : CellsSmall heap) (h : WorldRep nodes heap W w wid ps T)
    (hG : G T) (hwant : W.wanted.val = []) {d l : Usize} {Dd : Definition} {m : MemberDecl}
    (hD : w.ctx.prog.definitions[d.val]? = some Dd) (hm : Dd.member l.val = some m)
    (hGc : ∀ T' R, G T' → GlobalRootAt w d.val l.val T' R → G (ins w T' R))
    (D : Finset Place) (hDD : ∀ σ, GlobalDem w d.val l.val σ → σ ∈ D)
    (hens : ∀ σ, GlobalDem w d.val l.val σ → EnsureAt nodes W.ctx w A wid gc G Ask DE σ)
    (hask : ∀ T' σ, G T' → GlobalDem w d.val l.val σ → Ask T' σ)
    (hwait : ∀ σ, GlobalDem w d.val l.val σ → ∀ (i : Nat) (ρ : Place),
      W.waiting.val[i]? = some true → ps[i]? = some ρ → ν w A σ < ν w A ρ)
    (hroom : (retryH (globF g w) gc DE)^[D.card + 1] (wq W heap ps T) ≤ Usize.max) :
    eval.query.world.World.global_reads W heap d l ⦃ r => ∃ ps' T',
      RetryKeeps nodes w wid G (fun heap' => RequestRep heap' W.ctx.request w.ctx.req ∧
        WHeap nodes W.ctx heap' w) W heap ps T r.2.1 r.2.2 ps' T' ∧
      wq r.2.1 r.2.2 ps' T' ≤ (retryH (globF g w) gc DE)^[D.card + 1] (wq W heap ps T) ∧
      ∃ P Es, GlobalsRep r.2.2 r.1 P Es ∧ EdgesWf w Es ∧ PlacesWf w ps' T' P Es ∧
        EdgesFirstMet w T' Es ∧ ∀ ρ, GlobalRead w d.val l.val ρ ↔ GlobalsHold ps' P Es ρ ⦄ := by
  have hloop : eval.query.world.World.global_reads_loop W heap d l none =
      loop (retryBody (fun W' heap' => eval.query.world.World.global_reads_of W' heap' d l))
        (W, heap, none) := by
    unfold eval.query.world.World.global_reads_loop
    congr 1
    funext x
    obtain ⟨a, b, c⟩ := x
    unfold eval.query.world.World.global_reads_loop.body retryBody
    cases c
    · simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      congr 1
      funext y
      obtain ⟨r, s1, h1⟩ := y
      cases r <;> rfl
    · simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      rfl
  unfold eval.query.world.World.global_reads
  rw [hloop]
  have hstart : RetryKeeps nodes w wid G (fun heap' => RequestRep heap' W.ctx.request w.ctx.req ∧
      WHeap nodes W.ctx heap' w) W heap ps T W heap ps T :=
    ⟨heapExtends_refl _, hw, hsm, rfl, keeps_refl W, recKeep_same rfl, hwant, ⟨hreq, hh⟩,
      List.prefix_refl _, List.prefix_refl _, hG, h⟩
  refine spec_bind (retry_loop_spec hgc
    (Hq := fun heap' => RequestRep heap' W.ctx.request w.ctx.req ∧ WHeap nodes W.ctx heap' w)
    (fun _ _ he hq => ⟨gv_requestRep_ext he hq.1, wHeap_mono he hq.2⟩) (fun _ hq => hq.1)
    (P := fun heap' ps' T' (G' : eval.query.world.Globals) => ∃ P Es, GlobalsRep heap' G' P Es ∧
      EdgesWf w Es ∧ PlacesWf w ps' T' P Es ∧ EdgesFirstMet w T' Es ∧
      ∀ ρ, GlobalRead w d.val l.val ρ ↔ GlobalsHold ps' P Es ρ)
    (Dem := GlobalDem w d.val l.val) (grows_globF hg w) ?_ D hDD hens hask rfl hwait hstart hroom) ?_
  · intro W' heap' ps' T' hctx hq hw' hsm' h' hGT hr
    have hc' : WCtx nodes W'.ctx w := by rw [hctx]; exact hc
    have hh' : WHeap nodes W'.ctx heap' w := by rw [hctx]; exact hq.2
    have hreq' : RequestRep heap' W'.ctx.request w.ctx.req := by rw [hctx]; exact hq.1
    exact globalReadsOfSpec_holds E hg hK hGM hReach hAR hH W' heap' ps' T' d l Dd m hc' hh'
      hw' hsm' h' hGT hreq' hD hm hGc hr
  · rintro _ ⟨W', heap', a, ps', T', rfl, hK', hQ', hP'⟩
    show (ok (a, _, heap') : Result _) ⦃ _ ⦄
    rw [spec_ok]
    exact ⟨ps', T', hK', hQ', hP'⟩

end Lemma.Link.QueryWorld
