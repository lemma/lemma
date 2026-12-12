module
public import Proofs.Query.RoomLedgerWalkApp
public import Proofs.Query.RustWorldGlobalSizes

/-! The room of the walks, route B, layer 5 (rw-run-2): the size places of the units at a canonical
instance of a global walk (`insert_size`, `site_sizes`, `own_sizes`) in the ledger. The size frame
of the instance is an object of the universe and each size place a place of the universe
(`SizeCover`); nothing else is made. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld


open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomLedger Lemma.Ir.Room Lemma.Link.Lists

/-- **What the ledger needs of the sizes of the units at the site `sd` of an instance `I`** under
the table `T`: its size frame is an object of the universe or charged against the table
(rd-run-22), and the size place of every unit of `units` at `sd` a place of the universe
(`insert_size`: `make_frame(i, None)`, `World::insert_id`). -/
def SizeCover (U : WalkBudget) (T : List Key) (I : Instance) (sd : Usize)
    (units : List (Usize × Usize × Usize)) : Prop :=
  (SObj.frame I.sizeFrame ∈ U.obj ∨ SObj.frame I.sizeFrame ∈ U.robj T) ∧
    ∀ ρ, SiteSize I sd units ρ → WalkSlot U ρ

section Ledger

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : WalkBudget}
  {heapB : eval.heap.Heap} {w : World} {wid : Bool} {T : List Key} {rs : Runs}

/-- **`World::insert_size` in the ledger**: the size place of the unit `(ml, ul)` at `I` added to
`mine`. -/
theorem insert_size_W {Dr : Place → Nat} (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {W : eval.query.world.World} (hc : WCtx nodes W.ctx w) {heap : eval.heap.Heap}
    {ps : List Place} (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WalkState nodes P A N U heapB w wid T rs W heap ps) {i : Usize} {I : Instance}
    (hI : InstanceRep nodes heap i.val I) {m u : Usize} {ml ul : Nat} (hm : NatRep m ml)
    (hu : NatRep u ul) (hex : ∃ j, ExprRep nodes j (.sizeOf ml ul))
    {mine : eval.query.table.IdSet} (hmine : ReadsOk ps mine)
    (hUf : SObj.frame I.sizeFrame ∈ U.obj ∨ SObj.frame I.sizeFrame ∈ U.robj T)
    (hUp : WalkSlot U ⟨I.sizeFrame, .sizeOf ml ul⟩)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.insert_size W heap i m u mine ⦃ r => ∃ ps',
      WS nodes P A N U heapB w wid T rs W heap ps r.1 r.2.1 ps' ∧ ReadsOk ps' r.2.2 ∧
      ∀ ρ, Holds ps' r.2.2 ρ ↔ Holds ps mine ρ ∨ ρ = ⟨I.sizeFrame, .sizeOf ml ul⟩ ⦄ := by
  unfold eval.query.world.World.insert_size
  obtain ⟨frame, heap1, hfr, hfrr, hS1⟩ := ws_make_frameR (o := none) (ol := none) hf hwe hw hcs h
    hroom hI trivial hUf
  rw [hfr, bind_ok]
  have hex' : ∃ j, ExprRep W.ctx.program.exprs.nodes.val j (.sizeOf ml ul) := by
    rw [← hc.nodes]; exact hex
  refine spec_bind (size_of_expr_rep hc.agree.tables hm hu hex') ?_
  intro expr hexpr
  rw [← hc.nodes] at hexpr
  have hp : PlaceRep nodes heap1 { frame := frame, expr := expr } ⟨I.sizeFrame, .sizeOf ml ul⟩ :=
    ⟨hfrr, hexpr⟩
  refine spec_bind (insert_id_W hf hwe hS1.stp.wf hS1.small hS1.wl hp hUp
    (readsOk_mono hS1.stp.pre hmine) hroom) ?_
  rintro ⟨W2, mine2⟩ ⟨ps2, hS2, hro, j, xs, xs', hxs, hxs', hj, hmem⟩
  show (ok (W2, heap1, mine2) : Result _) ⦃ _ ⦄
  rw [spec_ok]
  refine ⟨ps2, hS1.trans hS2, hro, fun ρ => ?_⟩
  dsimp only at hxs' ⊢
  rw [holds_insert (s := mine2) (a := mine)
    (fun x => by rw [idsOf_eq hxs', idsOf_eq hxs]; exact hmem x) hj,
    holds_iff (hS1.stp.pre.trans hS2.stp.pre) hmine]

/-- **`World::site_sizes` in the ledger**: the size places of the units of `units` at the site
`sd`, at the instance `I`, added to `mine`. -/
theorem site_sizes_W {Dr : Place → Nat} (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {W : eval.query.world.World} (hc : WCtx nodes W.ctx w) {heap : eval.heap.Heap}
    {ps : List Place} (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WalkState nodes P A N U heapB w wid T rs W heap ps) {i : Usize} {I : Instance}
    (hI : InstanceRep nodes heap i.val I) (sd : Usize)
    (units : Slice (Usize × Usize × Usize)) (hu : UnitsOk nodes sd units.val)
    {mine : eval.query.table.IdSet} (hmine : ReadsOk ps mine) (hU : SizeCover U T I sd units.val)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.site_sizes W heap i sd units mine ⦃ r => ∃ ps',
      WS nodes P A N U heapB w wid T rs W heap ps r.1 r.2.1 ps' ∧ ReadsOk ps' r.2.2 ∧
      ∀ ρ, Holds ps' r.2.2 ρ ↔ Holds ps mine ρ ∨ SiteSize I sd units.val ρ ⦄ := by
  unfold eval.query.world.World.site_sizes
  refine spec_bind (Pₘ := fun s => ∃ W' heap' mine', s = sdone W' heap' mine' ∧ ∃ ps',
      WS nodes P A N U heapB w wid T rs W heap ps W' heap' ps' ∧ ReadsOk ps' mine' ∧
      ∀ ρ, Holds ps' mine' ρ ↔ Holds ps mine ρ ∨ SiteSize I sd units.val ρ) ?_ ?_
  · unfold eval.query.world.World.site_sizes_loop
    apply loop.spec_decr_nat (measure := fun s => units.val.length - sIdx s)
      (inv := fun s => ∃ W' heap' mine' u, s = stup W' heap' mine' u ∧ u.val ≤ units.val.length ∧
        ∃ ps', WS nodes P A N U heapB w wid T rs W heap ps W' heap' ps' ∧ ReadsOk ps' mine' ∧
          ∀ ρ, Holds ps' mine' ρ ↔ Holds ps mine ρ ∨ SiteSize I sd (units.val.take u.val) ρ)
    · rintro s ⟨W', heap', mine', u, rfl, hu', ps', hS, hro, hH⟩
      have hc' : WCtx nodes W'.ctx w := hS.stp.ctx ▸ hc
      have hI' := gv_instanceRep_ext hS.stp.ext hI
      dsimp only [stup]
      unfold eval.query.world.World.site_sizes_loop.body
      by_cases hlt : u < Slice.len units
      · simp only [hlt, ↓reduceIte]
        have hlt' : u.val < units.val.length := by simpa using hlt
        step with Slice.index_usize_spec units u (by simpa using hlt') as ⟨a, b, c, hx'⟩
        have hx : units.val[u.val]? = some (a, b, c) := by
          rw [List.getElem?_eq_getElem hlt']; simp [hx']
        obtain ⟨u1, hu1e, hu1v⟩ := usize_add_ok (x := u) (y := 1#usize) (by
          have := units.property; simp; omega)
        have hu1' : u1.val = u.val + 1 := by simpa using hu1v
        have hu1s : (u + 1#usize) ⦃ y => y = u1 ⦄ := by rw [hu1e]; exact ok_eq_spec u1
        have htake : units.val.take u1.val = units.val.take u.val ++ [(a, b, c)] := by
          rw [hu1', List.take_add_one, hx]; rfl
        by_cases hsd : a = sd
        · simp only [hsd, ↓reduceIte]
          obtain ⟨hbl, hcl, hex⟩ := hu _ (List.mem_of_getElem? hx) hsd
          have hUp : WalkSlot U ⟨I.sizeFrame, .sizeOf b.val c.val⟩ :=
            hU.2 _ ⟨(a, b, c), List.mem_of_getElem? hx, hsd, rfl⟩
          step with insert_size_W hf hwe hc' hS.stp.wf hS.small hS.wl hI' (m := b) (u := c)
            ⟨rfl, hbl⟩ ⟨rfl, hcl⟩ hex hro hU.1 hUp hroom as ⟨r, ps2, hS2, hro2, hH2⟩
          obtain ⟨W2, heap2, mine2⟩ := r
          dsimp only at hS2 hro2 hH2
          step with hu1s as ⟨u2, hu2⟩
          subst u2
          refine ⟨⟨W2, heap2, mine2, u1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            by omega, ps2, hS.trans hS2, hro2, fun ρ => ?_⟩, ?_⟩
          · rw [hH2, hH, htake]
            unfold SiteSize
            simp only [List.mem_append, List.mem_singleton]
            constructor
            · rintro ((h1 | ⟨y, hy, hy1, rfl⟩) | rfl)
              · exact .inl h1
              · exact .inr ⟨y, .inl hy, hy1, rfl⟩
              · exact .inr ⟨(a, b, c), .inr rfl, hsd, rfl⟩
            · rintro (h1 | ⟨y, hy | rfl, hy1, rfl⟩)
              · exact .inl (.inl h1)
              · exact .inl (.inr ⟨y, hy, hy1, rfl⟩)
              · exact .inr rfl
          · show units.val.length - u1.val < units.val.length - u.val
            omega
        · simp only [hsd, ↓reduceIte]
          step with hu1s as ⟨u2, hu2⟩
          subst u2
          refine ⟨⟨W', heap', mine', u1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            by omega, ps', hS, hro, fun ρ => ?_⟩, ?_⟩
          · rw [hH, htake]
            unfold SiteSize
            simp only [List.mem_append, List.mem_singleton]
            constructor
            · rintro (h1 | ⟨y, hy, hy1, rfl⟩)
              · exact .inl h1
              · exact .inr ⟨y, .inl hy, hy1, rfl⟩
            · rintro (h1 | ⟨y, hy | rfl, hy1, rfl⟩)
              · exact .inl h1
              · exact .inr ⟨y, hy, hy1, rfl⟩
              · exact absurd hy1 hsd
          · show units.val.length - u1.val < units.val.length - u.val
            omega
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hue : u.val = units.val.length := by
          have : ¬ u.val < units.val.length := by simpa using hlt
          omega
        refine ⟨W', heap', mine', rfl, ps', hS, hro, fun ρ => ?_⟩
        rw [hH, hue, List.take_length]
    · refine ⟨W, heap, mine, 0#usize, rfl, by simp, ps, WS.refl hw h hcs, hmine, fun ρ => ?_⟩
      simp [SiteSize]
  · rintro s ⟨W', heap', mine', rfl, hpost⟩
    exact (spec_ok _).mpr hpost

/-- **`World::own_sizes` in the ledger**: at a site `sd`, the size places of its units; at no
site, none. -/
theorem own_sizes_W {Dr : Place → Nat} (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {W : eval.query.world.World} (hc : WCtx nodes W.ctx w) {heap : eval.heap.Heap}
    {ps : List Place} (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WalkState nodes P A N U heapB w wid T rs W heap ps) {i : Usize} {I : Instance}
    (hI : InstanceRep nodes heap i.val I) (site : Option Usize)
    (units : Slice (Usize × Usize × Usize)) (hu : ∀ sd, site = some sd → UnitsOk nodes sd units.val)
    {mine : eval.query.table.IdSet} (hmine : ReadsOk ps mine)
    (hU : ∀ sd, site = some sd → SizeCover U T I sd units.val)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.own_sizes W heap i site units mine ⦃ r => ∃ ps',
      WS nodes P A N U heapB w wid T rs W heap ps r.1 r.2.1 ps' ∧ ReadsOk ps' r.2.2 ∧
      ∀ ρ, Holds ps' r.2.2 ρ ↔ Holds ps mine ρ ∨
        ∃ sd, site = some sd ∧ SiteSize I sd units.val ρ ⦄ := by
  unfold eval.query.world.World.own_sizes
  cases site with
  | none =>
    rw [spec_ok]
    refine ⟨ps, WS.refl hw h hcs, hmine, fun ρ => ?_⟩
    simp
  | some sd =>
    refine spec_mono (site_sizes_W hf hwe hc hw hcs h hI sd units (hu sd rfl) hmine (hU sd rfl)
      hroom) ?_
    rintro r ⟨ps', hS, hro, hH⟩
    refine ⟨ps', hS, hro, fun ρ => ?_⟩
    rw [hH]
    simp

end Ledger

end Lemma.Link.QueryWorld
