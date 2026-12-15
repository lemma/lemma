module
public import Proofs.Query.RoomCountRho
public import Proofs.Query.RustGraphKnownRows
public import Proofs.Query.RustWorldGlobalCount
public import Proofs.Query.RustWorldGlobalUnits

/-! Part C6b of goal 5: the site walk of a member in `consults_rows` (`open_walk_spec`): when the
`given` may yet be supplied (`GivenAt::open`) and its member is not yet `walked`, the walk of the
units that `nameable_units` gives; the walks added spell exactly `OpenWalk` of the member, unless it
was walked before (`walked`). The environment of the graphs (`CEnv`): the Rust world stands for the
Lean world of the requests that widen the request, in a heap. Each walk makes
at most one scan per definition and reachable row depth (`wsum_box`), each edge of `site_edges` an application or a `given` list
of rows (`TW`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryGraphKnown

open Lemma.Ir Lemma.Ir.Closure Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable
  Lemma.Link.QueryGraph Lemma.Link.RoomUnit

/-- **The environment of the graphs**: the Rust world `W` stands for the Lean world `w` (of the
requests that widen the request, with the rows of the limits `L`) in the heap, with the places `ps`
of its table. -/
structure CEnv (nodes : List ir.program.Node) (W : eval.query.world.World) (w : World) (L : Limits)
    (heap : eval.heap.Heap) (ps : List Place) : Prop where
  rep : w.ctx.Representable
  δ : w.ctx.δ = δRust
  set : Setup w.ctx w.ctx.ann L
  wc : QueryWorld.WCtx nodes W.ctx w
  wh : QueryWorld.WHeap nodes W.ctx heap w
  hw : WfHeap nodes heap
  req : RequestRep heap W.ctx.request w.ctx.req
  table : PlaceTableRep nodes heap W.table ps
  kind : W.kind = .Widening
  rows : W.rows_limit.val = L.rows

theorem CEnv.mono {nodes : List ir.program.Node} {W : eval.query.world.World} {w : World}
    {L : Limits} {heap heap' : eval.heap.Heap} {ps : List Place} (h : CEnv nodes W w L heap ps)
    (hx : HeapExtends heap heap') (hw : WfHeap nodes heap') : CEnv nodes W w L heap' ps := by
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := h.table
  exact ⟨h.rep, h.δ, h.set, h.wc, QueryWorld.wHeap_mono hx h.wh, hw, gv_requestRep_ext hx h.req,
    ⟨t1.imp fun _ _ hp => placeRep_mono (nodesMono_refl nodes) hx hp, t2, t3, t4, t5, t6⟩,
    h.kind, h.rows⟩

/-- The planner bounds the row depths that can reach a unit. Each definition scans its edges
once at each such depth. -/
noncomputable def TW (W : eval.query.world.World) (c : Ctx) (Lr : Nat) : Nat :=
  (min Lr (Room.rhoU c.prog c.ann Lr) + 1) *
    (W.ctx.tables.application_of.entries.val.length + memBefore c.prog c.prog.definitions.length)

theorem sum_range_getD {α : Type} (f : α → Nat) :
    ∀ l : List α, (l.map f).sum = ∑ d ∈ Finset.range l.length, ((l[d]?).map f).getD 0
  | [] => by simp
  | x :: xs => by
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, sum_range_getD f xs]
    simp [Nat.add_comm]

/-- The steps of the walk: each `(d, rows)` of the box takes the edges of `d`. -/
theorem wsum_box (E : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize))) (Lr : Nat) :
    wsum E (box E Lr) = (Lr + 1) * edgeCount E.val := by
  unfold wsum box edgeCount
  rw [Finset.sum_product, sum_range_getD (fun v => v.val.length) E.val, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  show ∑ y ∈ Finset.range (Lr + 1), deg E d = _
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rfl

section Open

variable {c : Ctx} {L : Limits}

/-- **The open walk of a member is the walk of `nameable_units` when it gives units** (`NUGate`). -/
theorem openWalk_nugate {d l : Nat}
    (hdl : ∃ D m, c.prog.definitions[d]? = some D ∧ D.member l = some m) (sel : Nat → Nat → Prop)
    (k : Key) :
    OpenWalk c L d l sel k ↔
      QueryWorld.NUGate c.prog c.ann d l ∧ WalkSpells c L (OpenUnits c d l) sel k := by
  obtain ⟨D, m, hD, hm⟩ := hdl
  constructor
  · intro h
    obtain ⟨⟨D', m', dim, hD', hm', hdim, -⟩, -⟩ := id h
    rw [hD] at hD'; cases hD'
    rw [hm] at hm'; cases hm'
    obtain ⟨hmem, hw⟩ := (openWalk_member_units hD hm hdim sel k).mp h
    exact ⟨⟨D, m, dim, hD, hm, hdim, hmem⟩, hw⟩
  · rintro ⟨⟨D', m', dim, hD', hm', hdim, hmem⟩, hw⟩
    rw [hD] at hD'; cases hD'
    rw [hm] at hm'; cases hm'
    exact (openWalk_member_units hD hm hdim sel k).mpr ⟨hmem, hw⟩

/-- With no unit, nothing leads to the units. -/
theorem not_leads_empty {U : Nat → Prop} (hU : ∀ d, ¬ U d) (d : Nat) : ¬ Leads c U d := by
  intro h
  induction h with
  | here h => exact hU _ h
  | edge _ _ ih => exact ih

end Open

/-- The nonempty site walks that can start at the program root. -/
def WalkSite (c : Ctx) (d l : Nat) : Prop :=
  QueryWorld.NUGate c.prog c.ann d l ∧ Leads c (OpenUnits c d l) c.prog.root

open Classical in
noncomputable def walkCharge (c : Ctx) (d l : Nat) (op : Bool) (fresh : Prop) (steps : Nat) : Nat :=
  if op = true ∧ fresh ∧ WalkSite c d l then 3 * steps else 0

section Walk

variable {nodes : List ir.program.Node} {W : eval.query.world.World} {w : World} {L : Limits}
  {heap : eval.heap.Heap} {ps : List Place}
  {a : AClosed} {gsel : List AGiven} {direct : List BRun} {walks : List WPart}
  {b : eval.query.graph.GraphBuilder} {A : Built} {E : Nat}

/-- The private calls made for a newly walked member. The empty-unit
and unmarked-root branches never allocate traversal tables. -/
def SiteRun (W : eval.query.world.World) (c : Ctx) (L : Limits) (d l : Nat)
    (ends : eval.query.graph.Ends) (out : eval.query.graph.GraphBuilder) : Prop :=
  ∃ (du lu : Usize), ∃ units edges leads start,
    du.val = d ∧ lu.val = l ∧
    eval.query.graph.nameable_units W.ctx du lu = ok units ∧
    eval.query.graph.site_edges W.ctx = ok edges ∧
    eval.query.graph.leads_to_units edges.deref units.deref = ok leads ∧
    EdgesWf edges leads ∧
    eval.query.graph.site_walk W.ctx start 0#usize units.deref W.rows_limit ends = ok out ∧
    ((units.deref.val = [] ∨ leads.val[W.ctx.program.root.val]? = some false) ∨
      WalkSite c d l ∧ ∃ A, WalkOut start A 0 c.prog.root edges leads L.rows
        (min L.rows (Room.rhoU c.prog c.ann L.rows)) (EndsSel c.prog ends) out)

/-- **The site walk of a member in `consults_rows`.** -/
theorem open_walk_spec (hC : CEnv nodes W w L heap ps) {d l : Usize}
    (hdl : ∃ D m, w.ctx.prog.definitions[d.val]? = some D ∧ D.member l.val = some m) (op : Bool)
    (ends : eval.query.graph.Ends) (walked : eval.table.KeyTable) (hwk : WfKeyTable walked)
    (hwkl : walked.entries.val.length + 2 ≤ Usize.max)
    (I : PState a gsel direct walks w.ctx.prog.root L.rows b A E) {N : Nat} (hS : Sz b N)
    (hroom : N + walkCharge w.ctx d.val l.val op (keyGet walked d.val l.val 0 = none) (TW W w.ctx L.rows) + 4 ≤ Usize.max) (heapX : eval.heap.Heap)
    (W0 : eval.query.world.World) :
    (if op then (do
      let (b2, walked1) ← eval.table.KeyTable.insert walked (d, l, 0#usize) 0#usize
      if b2 then (do
        let units ← eval.query.graph.nameable_units W.ctx d l
        let s := alloc.vec.Vec.deref units
        let b3 ← eval.query.graph.site_walk W.ctx b 0#usize s W.rows_limit ends
        ok (W0, heapX, b3, walked1))
      else ok (W0, heapX, b, walked1))
    else ok (W0, heapX, b, walked)) ⦃ r =>
      r.1 = W0 ∧ r.2.1 = heapX ∧
      (op = true → keyGet walked d.val l.val 0 = none → SiteRun W w.ctx L d.val l.val ends r.2.2.1) ∧
      (∃ wnew A' E', PState a gsel direct (walks ++ wnew) w.ctx.prog.root L.rows r.2.2.1 A' E' ∧
        Sz r.2.2.1 (N + walkCharge w.ctx d.val l.val op (keyGet walked d.val l.val 0 = none) (TW W w.ctx L.rows)) ∧
        ∀ k, (∃ w' ∈ wnew, WSem w'.Ed L.rows w'.sel w.ctx.prog.root 0 k) ↔
          op = true ∧ OpenWalk w.ctx L d.val l.val (EndsSel w.ctx.prog ends) k ∧
            keyGet walked d.val l.val 0 = none) ∧
      WfKeyTable r.2.2.2 ∧
      (∀ d' l', keyGet r.2.2.2 d' l' 0 ≠ none ↔
        keyGet walked d' l' 0 ≠ none ∨ (op = true ∧ d' = d.val ∧ l' = l.val)) ∧
      r.2.2.2.entries.val.length ≤ walked.entries.val.length + 1 ⦄ := by
  have hS3 : Sz b (N + walkCharge w.ctx d.val l.val op (keyGet walked d.val l.val 0 = none) (TW W w.ctx L.rows)) := hS.mono (by omega)
  have hkeepI : PState a gsel direct (walks ++ []) w.ctx.prog.root L.rows b A E := by
    simpa using I
  cases op with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [spec_ok]
    exact ⟨rfl, rfl, by simp, ⟨[], A, E, hkeepI, hS3, fun k => by simp⟩, hwk, fun d' l' => by simp,
      Nat.le_succ _⟩
  | true =>
    simp only [↓reduceIte]
    refine spec_bind (insert_spec walked (d, l, 0#usize) 0#usize hwk (fun _ => hwkl)) ?_
    rintro ⟨added, walked1⟩ ⟨hins, hwk1⟩
    have hget := keyGet_inserted hins
    rcases hins with ⟨rfl, hnot, hent⟩ | ⟨rfl, hex, hteq⟩
    · -- a new member: the walk
      have hnone : keyGet walked d.val l.val 0 = none := by
        have := (keyGet_none_iff walked (d, l, 0#usize)).mpr hnot
        simpa using this
      have hwal : ∀ d' l', keyGet walked1 d' l' 0 ≠ none ↔
          keyGet walked d' l' 0 ≠ none ∨ (True ∧ d' = d.val ∧ l' = l.val) := by
        intro d' l'
        rw [hget d' l' 0]
        by_cases h : d.val = d' ∧ l.val = l' ∧ (0#usize : Usize).val = 0
        · obtain ⟨rfl, rfl, -⟩ := h
          simp [hnone]
        · have h' : ¬ (d' = d.val ∧ l' = l.val) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm, rfl⟩
          simp only [ite_eq_right_iff.mpr (fun h0 => absurd h0 h), Option.or_none, true_and]
          exact ⟨Or.inl, fun h1 => h1.elim id (fun h2 => absurd h2 h')⟩
      have hlen1 : walked1.entries.val.length ≤ walked.entries.val.length + 1 := by
        rw [hent]; simp
      change (if (true : Bool) = true then _ else _) ⦃ _ ⦄
      simp only [↓reduceIte]
      have V := QueryWorld.vEnv_of_w hC.wc hC.wh hC.rep.2.1
      have hAc := hC.set.planned.haccepted
      have hrt : W.ctx.program.root.val = w.ctx.prog.root := hC.wc.agree.prog.2.2.1.1
      obtain ⟨units, hU1, hu⟩ := spec_imp_exists
        (QueryWorld.nameable_units_spec V hC.set.planned.hhnf d l hdl)
      rw [hU1, bind_ok]
      obtain ⟨Ew, hE1, hel, hok, hall, -, hcnt, happ, hlab⟩ := spec_imp_exists
        (site_edges_seg_spec W.ctx w.ctx.prog w.ctx.ann V.tables V.prog V.app
          (by have := V.room; omega))
      have hEl : ∀ (d' : Nat) v, (alloc.vec.Vec.deref Ew).val[d']? = some v →
          ∀ x ∈ v.val, x.2.val < (alloc.vec.Vec.deref Ew).val.length := by
        intro d' v hv x hx
        rw [Lemma.Proofs.deref_val] at hv ⊢
        rw [hel]
        exact QueryWorld.siteEdge_lt hAc.hshaped hAc.hscope hAc.htyped (RoomUnit.edgeOk_siteEdge (hok d' v hv x hx))
      have hUl : ∀ x ∈ (alloc.vec.Vec.deref units).val,
          x.1.val < (alloc.vec.Vec.deref Ew).val.length := by
        intro x hx
        rw [Lemma.Proofs.deref_val] at hx ⊢
        rw [hel]
        exact QueryWorld.units_def_lt hu x hx
      obtain ⟨lv, hL1, hll, hleads⟩ := spec_imp_exists (QueryWorld.leads_to_units_spec _ _ hEl hUl)
      have hW : EdgesWf Ew lv := by
        refine ⟨by simpa using hll, fun d' v hv x hx => ⟨?_, fun p hp => ?_⟩⟩
        · have := hEl d' v (by simpa using hv) x hx
          simpa using this
        · rcases hok d' v hv x hx with ⟨nm, h1, -⟩ | ⟨lab, D, m, h1, -⟩ <;> rw [h1] at hp <;>
            cases hp
      let maxRows := min L.rows (Room.rhoU w.ctx.prog w.ctx.ann L.rows)
      have hTW : wsum Ew (box Ew maxRows) ≤ TW W w.ctx L.rows := by
        rw [wsum_box]
        exact Nat.mul_le_mul_left _ hcnt
      -- the semantics of the walk
      have hlv : ∀ d' bb, lv.val[d']? = some bb →
          (bb = true ↔ Leads w.ctx (OpenUnits w.ctx d.val l.val) d') ∨
            ¬ QueryWorld.NUGate w.ctx.prog w.ctx.ann d.val l.val := by
        intro d' bb hb
        by_cases hg : QueryWorld.NUGate w.ctx.prog w.ctx.ann d.val l.val
        · refine Or.inl ?_
          rw [hleads d' bb hb]
          have hu' : units.val.map vals3 = Hnf.nameableUnits w.ctx.prog w.ctx.ann d.val l.val := by
            rw [hu]; simp only [hg, ↓reduceIte]
          have := QueryWorld.leads_open w.ctx hok hall hu' d'
          simpa using this
        · exact Or.inr hg
      have active (hne : (alloc.vec.Vec.deref units).val ≠ [])
          (hroot : lv.val[W.ctx.program.root.val]? = some true) : WalkSite w.ctx d.val l.val := by
        have hg : QueryWorld.NUGate w.ctx.prog w.ctx.ann d.val l.val := by
          by_contra hg
          have empty : units.val.map vals3 = [] := by rw [hu]; simp [hg]
          exact hne (by simpa using empty)
        exact ⟨hg, hrt ▸ ((hlv _ _ hroot).resolve_right (not_not_intro hg)).mp rfl⟩
      have bound (hne : (alloc.vec.Vec.deref units).val ≠ [])
          (hroot : lv.val[W.ctx.program.root.val]? = some true) {dd r q}
          (path : WPath (Ed Ew lv) W.rows_limit.val W.ctx.program.root.val 0 q dd r) :
          r ≤ maxRows := by
        obtain ⟨gate, root⟩ := active hne hroot
        have edges := edOk_of hW hok happ hlab (fun d' bb hb =>
          (hlv d' bb hb).resolve_right (not_not_intro gate))
        rw [hC.rows, hrt] at path
        have atSite : WalkTo w.ctx L (OpenUnits w.ctx d.val l.val) q dd r := by
          simpa using walkTo_wpath edges path (WalkTo.root root)
        obtain ⟨site, leads, rows, limit⟩ := walkTo_site atSite
        obtain ⟨rest, d', unitSite, p, m, u, ⟨d0, e, eq, unit, -⟩, eq'⟩ := leads_site leads site
        rw [eq] at eq'
        cases eq'
        have total := RoomCount.site_rho (N := L.rows) hAc.hshaped hAc.hscope unitSite
        obtain ⟨D, defn, size⟩ := Option.bind_eq_some_iff.mp unit
        have cap := RoomCount.rho_le_rhoU (A := w.ctx.ann) (N := L.rows) defn (RoomCount.size_tables size)
        apply le_min limit
        apply LE.le.trans (b := min L.rows (Key.rows (q ++ rest))) ?_ (total.trans cap)
        exact le_min limit (rows ▸ Demand.rows_le_prefix (List.prefix_append q rest))
      have hroomW : (alloc.vec.Vec.deref units).val ≠ [] →
          lv.val[W.ctx.program.root.val]? = some true → WRoom b A (wsum Ew (box Ew maxRows)) := by
        intro hne hroot
        have charged := active hne hroot
        simp [walkCharge, hnone, charged] at hroom
        have := hS.nodes; have := hS.keys; have := hS.pats; have := hS.edges
        have := I.ends_le
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      have hrl : W.ctx.program.root.val < Ew.val.length := by
        rw [hel, hrt]; exact hAc.htyped.1
      refine spec_bind (graphCall (site_walk_spec W.ctx b A 0#usize (alloc.vec.Vec.deref units)
        W.rows_limit ends (sel := EndsSel w.ctx.prog ends) hE1 hL1 hW hrl I.wstart ?_ ?_ bound hroomW)) ?_
      · intro d' l' h
        cases ends with
        | All => trivial
        | Fallback => cases h
      · intro dU l' _ h
        cases ends with
        | All => cases h
        | Fallback => exact has_fallback_spec V.prog V.tables dU l'
      rintro b3 ⟨site, hb3⟩
      rw [spec_ok]
      rcases hb3 with ⟨rfl, hno⟩ | ⟨hne, hroot, hWO⟩
      · refine ⟨rfl, rfl, fun _ _ => ⟨d,l,units,Ew,lv,b3,rfl,rfl,hU1,hE1,hL1,hW,site,.inl hno⟩,
          ⟨[], A, E, hkeepI, hS3, fun k => ?_⟩, hwk1, fun d' l' => ?_, hlen1⟩
        · simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and, true_and]
          intro hk _
          obtain ⟨hg, hws⟩ := (openWalk_nugate hdl _ k).mp hk
          have hu' : units.val.map vals3 = Hnf.nameableUnits w.ctx.prog w.ctx.ann d.val l.val := by
            rw [hu]; simp only [hg, ↓reduceIte]
          refine walkSpells_of_not_root ?_ k hws
          rcases hno with h | h
          · refine not_leads_empty (fun dd hdd => ?_) _
            obtain ⟨x, hx, -⟩ := (QueryWorld.openUnits_iff w.ctx d.val l.val dd).mp hdd
            have h' : units.val = [] := by simpa using h
            rw [← hu', h'] at hx
            simp at hx
          · rw [← hrt]
            rcases hlv _ _ h with h' | h'
            · intro hl; exact absurd (h'.mpr hl) (by simp)
            · exact absurd hg h'
        · exact hwal d' l'
      · have hg : QueryWorld.NUGate w.ctx.prog w.ctx.ann d.val l.val := by
          by_contra hg
          have h0 : units.val.map vals3 = [] := by rw [hu]; simp only [hg, ↓reduceIte]
          exact hne (by simpa using h0)
        have hlv' : ∀ d' bb, lv.val[d']? = some bb →
            (bb = true ↔ Leads w.ctx (OpenUnits w.ctx d.val l.val) d') :=
          fun d' bb hb => (hlv d' bb hb).resolve_right (not_not_intro hg)
        have hEd : EdOk (Ed Ew lv) w.ctx (OpenUnits w.ctx d.val l.val) :=
          edOk_of hW hok happ hlab hlv'
        have hrootL : Leads w.ctx (OpenUnits w.ctx d.val l.val) w.ctx.prog.root := by
          rw [← hrt]; exact (hlv' _ _ hroot).mp rfl
        rw [hrt, hC.rows] at hWO
        obtain ⟨w', Es, E', hP, hEdw, hsel, -, -, hn, hk, he, hp⟩ :=
          walk_step I (ed_dnum hAc.hshaped hAc.hscope hok) hWO
        have := hS.nodes; have := hS.keys; have := hS.pats; have := hS.edges
        have hS' : Sz b3 (N + 3 * TW W w.ctx L.rows) :=
          ⟨by omega, by omega, by omega, by omega⟩
        refine ⟨rfl, rfl, fun _ _ => ⟨d,l,units,Ew,lv,b,rfl,rfl,hU1,hE1,hL1,hW,site,
          .inr ⟨active hne hroot,A,hWO⟩⟩, ⟨[w'], _, E', hP, by simpa [walkCharge, hnone, active hne hroot] using hS', fun k => ?_⟩,
          hwk1, fun d' l' => hwal d' l', hlen1⟩
        simp only [List.mem_singleton, exists_eq_left, hEdw, hsel, true_and, hnone, and_true]
        rw [wsem_iff hEd hrootL, openWalk_nugate hdl]
        simp only [hg, true_and]
    · -- walked before: nothing new
      have hsome : keyGet walked d.val l.val 0 ≠ none := by
        obtain ⟨e, he, hek⟩ := hex
        exact fun h => (keyGet_none_iff walked (d, l, 0#usize)).mp (by simpa using h) e he hek
      subst hteq
      change (if (false : Bool) = true then _ else ok (W0, heapX, b, walked1)) ⦃ _ ⦄
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [spec_ok]
      refine ⟨rfl, rfl, fun _ h => (hsome h).elim, ⟨[], A, E, hkeepI, hS3, fun k => ?_⟩, hwk1, fun d' l' => ?_, Nat.le_succ _⟩
      · simp only [List.not_mem_nil, false_and, exists_false, true_and, false_iff, not_and]
        intro _ h; exact hsome h
      · constructor
        · exact Or.inl
        · rintro (h | ⟨-, rfl, rfl⟩)
          · exact h
          · exact hsome

end Walk

end Lemma.Link.QueryGraphKnown
