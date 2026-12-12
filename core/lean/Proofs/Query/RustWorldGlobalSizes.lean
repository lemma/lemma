module
public import Proofs.Query.RustWorldGlobalUnit

/-! Part C9d of goal 5: the leaves of the global reads of `world.rs`: the size places of units at an
instance (`insert_size`, `site_sizes`, `own_sizes`: `UnitReads.size`) and the canonical ids of a set
of ids (`canonical_ids`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

/-! ## `insert_size` -/

/-- **`World::insert_size`**: the size place of the unit `(ml, ul)` at the instance `I` added to
`mine` (the place `UnitReads.size` reads last). -/
theorem insert_size_walk {nodes : List ir.program.Node} {w : World} {wid : Bool} {T : List Key}
    (hwe : WfExprs nodes) {W : eval.query.world.World} (hc : WCtx nodes W.ctx w)
    {heap : eval.heap.Heap} {ps : List Place} (hw : WfHeap nodes heap)
    (h : WorldRep nodes heap W w wid ps T) {i : Usize} {I : Instance}
    (hI : InstanceRep nodes heap i.val I) {m u : Usize} {ml ul : Nat} (hm : NatRep m ml)
    (hu : NatRep u ul) (hex : ∃ j, ExprRep nodes j (.sizeOf ml ul))
    {mine : eval.query.table.IdSet} (hmine : ReadsOk ps mine)
    (hroom : load W heap ps + 5 ≤ Usize.max) :
    eval.query.world.World.insert_size W heap i m u mine ⦃ r => ∃ ps',
      Stp nodes w wid T W heap ps r.1 r.2.1 ps' ∧ load r.1 r.2.1 ps' ≤ load W heap ps + 3 ∧
      (CellsSmall heap → CellsSmall r.2.1) ∧ ReadsOk ps' r.2.2 ∧
      ∀ ρ, Holds ps' r.2.2 ρ ↔ Holds ps mine ρ ∨ ρ = ⟨I.sizeFrame, .sizeOf ml ul⟩ ⦄ := by
  have hL : heap.cells.val.length + ps.length ≤ load W heap ps := by unfold load; omega
  unfold eval.query.world.World.insert_size
  obtain ⟨frame, heap1, hfr, hst1, hfrr⟩ := make_frame_step (o := none) (ol := none) hwe hw
    (by omega) hI trivial
  have hcs1 : CellsSmall heap → CellsSmall heap1 :=
    make_frame_small (o := none) (ol := none) hwe hw (by omega) hI trivial hfr
  rw [hfr, bind_ok]
  obtain ⟨hS1, hl1⟩ := Stp.heap h hst1
  have hex' : ∃ j, ExprRep W.ctx.program.exprs.nodes.val j (.sizeOf ml ul) := by
    rw [← hc.nodes]; exact hex
  refine spec_bind (size_of_expr_rep hc.agree.tables hm hu hex') ?_
  intro expr hexpr
  rw [← hc.nodes] at hexpr
  have hp : PlaceRep nodes heap1 { frame := frame, expr := expr } ⟨I.sizeFrame, .sizeOf ml ul⟩ :=
    ⟨hfrr, hexpr⟩
  refine spec_bind (insert_id_walk hwe hst1.2.1 hS1.rep hp hmine (by omega)) ?_
  rintro ⟨W2, mine2⟩ ⟨ps2, hS2, hro, hl2, j, xs, xs', hxs, hxs', hj, hmem⟩
  show (ok (W2, heap1, mine2) : Result _) ⦃ _ ⦄
  rw [spec_ok]
  refine ⟨ps2, hS1.trans hS2, by dsimp only at hl2 ⊢; omega, hcs1, hro, fun ρ => ?_⟩
  dsimp only at hxs' ⊢
  rw [holds_insert (s := mine2) (a := mine)
    (fun x => by rw [idsOf_eq hxs', idsOf_eq hxs]; exact hmem x) hj, holds_iff hS2.pre hmine]

/-! ## `site_sizes`, `own_sizes` -/

/-- The state of the loop of `site_sizes`: the parts of a world, the heap, `mine` and the index. -/
def stup (W : eval.query.world.World) (heap : eval.heap.Heap) (mine : eval.query.table.IdSet)
    (u : Usize) :=
  (W.ctx.program, W.ctx.annotations, W.ctx.tables, W.ctx.request, W.kind, W.rows_limit,
    W.depth_limit, W.table, W.canon, W.swaps, W.finished, W.waiting, W.asked, W.wanted, W.runs,
    W.gives, W.classes, W.reached, W.renamer, W.depths, W.globals, W.global_sets, heap, mine, u)

/-- `ok x` gives `x`: to bind its value to a tuple pattern with `step`. -/
theorem ok_eq_spec {α : Type} (x : α) : (ok x : Result α) ⦃ y => y = x ⦄ := (spec_ok x).mpr rfl

/-- The end state of the loop of `site_sizes`. -/
def sdone (W : eval.query.world.World) (heap : eval.heap.Heap) (mine : eval.query.table.IdSet) :=
  (W.ctx.program, W.ctx.annotations, W.ctx.tables, W.ctx.request, W.kind, W.rows_limit,
    W.depth_limit, W.table, W.canon, W.swaps, W.finished, W.waiting, W.asked, W.wanted, W.runs,
    W.gives, W.classes, W.reached, W.renamer, W.depths, W.globals, W.global_sets, heap, mine)

/-- The index of a state of the loop of `site_sizes`. -/
def sIdx (s : ir.program.Program × ir.annotations.Annotations × eval.context.Tables ×
    eval.request.Request × eval.query.world.Kind × Usize × Usize × eval.query.table.PlaceTable ×
    alloc.vec.Vec (Option Usize) × alloc.vec.Vec (alloc.vec.Vec eval.query.canon.Swap) ×
    alloc.vec.Vec Bool × alloc.vec.Vec Bool × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
    alloc.vec.Vec eval.outcome.Place × Usize × Usize × eval.table.KeyTable × eval.table.KeyTable ×
    eval.query.canon.Renamer × eval.query.table.DepthTable × eval.table.KeyTable ×
    alloc.vec.Vec eval.query.world.Globals × eval.heap.Heap × eval.query.table.IdSet × Usize) :
    Nat :=
  s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val

/-- The size places of the units of `units` at the site `sd` of the instance `I`. -/
def SiteSize (I : Instance) (sd : Usize) (units : List (Usize × Usize × Usize)) (ρ : Place) :
    Prop :=
  ∃ x ∈ units, x.1 = sd ∧ ρ = ⟨I.sizeFrame, .sizeOf x.2.1.val x.2.2.val⟩

/-- What `site_sizes` asks of the units at the site `sd`: their measures and units are names, and
the program has their size expressions. -/
def UnitsOk (nodes : List ir.program.Node) (sd : Usize) (units : List (Usize × Usize × Usize)) :
    Prop :=
  ∀ x ∈ units, x.1 = sd → x.2.1.val < nameLimit ∧ x.2.2.val < nameLimit ∧
    ∃ j, ExprRep nodes j (.sizeOf x.2.1.val x.2.2.val)

/-- Run the site loop with an invariant on its processed units and concrete
accumulator. Only a matching unit calls the insertion operation. -/
theorem site_sizes_fold {W : eval.query.world.World} {heap : eval.heap.Heap} {mine : eval.query.table.IdSet}
    (i sd : Usize) (units : Slice (Usize × Usize × Usize))
    (Q : Nat → eval.query.world.World → eval.heap.Heap → eval.query.table.IdSet → Prop)
    (start : Q 0 W heap mine)
    (hit : ∀ k m u W' heap' mine', units.val[k]? = some (sd,m,u) → Q k W' heap' mine' →
      eval.query.world.World.insert_size W' heap' i m u mine' ⦃ r => Q (k+1) r.1 r.2.1 r.2.2 ⦄)
    (skip : ∀ k a m u W' heap' mine', units.val[k]? = some (a,m,u) → a ≠ sd →
      Q k W' heap' mine' → Q (k+1) W' heap' mine') :
    eval.query.world.World.site_sizes W heap i sd units mine ⦃ r => Q units.val.length r.1 r.2.1 r.2.2 ⦄ := by
  unfold eval.query.world.World.site_sizes
  refine spec_bind (Pₘ := fun s => ∃ W' heap' mine', s = sdone W' heap' mine' ∧
    Q units.val.length W' heap' mine') ?_ ?_
  · unfold eval.query.world.World.site_sizes_loop
    apply loop.spec_decr_nat (measure := fun s => units.val.length - sIdx s)
      (inv := fun s => ∃ W' heap' mine' u, s = stup W' heap' mine' u ∧ u.val ≤ units.val.length ∧
        Q u.val W' heap' mine')
    · rintro s ⟨W',heap',mine',u,rfl,hu,inv⟩
      dsimp only [stup]
      unfold eval.query.world.World.site_sizes_loop.body
      by_cases hlt : u < Slice.len units
      · simp only [hlt, ↓reduceIte]
        have hlt' : u.val < units.val.length := by simpa using hlt
        step with Slice.index_usize_spec units u (by simpa using hlt') as ⟨a,b,c,hx'⟩
        have hx : units.val[u.val]? = some (a,b,c) := by
          rw [List.getElem?_eq_getElem hlt']; simp [hx']
        obtain ⟨u1,inc,val⟩ := usize_add_ok (x := u) (y := 1#usize) (by have := units.property; simp; omega)
        have eq : u1.val = u.val + 1 := by simpa using val
        have incSpec : (u + 1#usize) ⦃ y => y = u1 ⦄ := by rw [inc]; exact ok_eq_spec u1
        by_cases same : a = sd
        · subst a
          simp only [↓reduceIte]
          step with hit _ _ _ _ _ _ hx inv as ⟨r,next⟩
          obtain ⟨W2,heap2,mine2⟩ := r
          step with incSpec as ⟨v,hv⟩
          subst v
          exact ⟨⟨W2,heap2,mine2,u1,by simp only [true_and, eq_self] ; exact ⟨by omega,eq ▸ next⟩⟩,by dsimp only [sIdx]; omega⟩
        · simp only [same,↓reduceIte]
          step with incSpec as ⟨v,hv⟩
          subst v
          exact ⟨⟨W',heap',mine',u1,by simp only [true_and, eq_self] ; exact ⟨by omega,eq ▸ skip _ _ _ _ _ _ _ hx same inv⟩⟩,
            by dsimp only [sIdx]; omega⟩
      · have atEnd : u.val = units.val.length := by
          have : ¬ u.val < units.val.length := by simpa using hlt
          omega
        exact (by simp only [hlt,↓reduceIte,spec_ok]; exact ⟨W',heap',mine',rfl,atEnd ▸ inv⟩)
    · exact ⟨W,heap,mine,0#usize,rfl,by simp,start⟩
  · rintro s ⟨W',heap',mine',rfl,inv⟩
    exact (spec_ok _).mpr inv

/-- **`World::site_sizes`**: the size places of the units of `units` at the site `sd`, at the
instance `I`, added to `mine` (`UnitReads.size`). -/
theorem site_sizes_spec {nodes : List ir.program.Node} {w : World} {wid : Bool} {T : List Key}
    (hwe : WfExprs nodes) {W : eval.query.world.World} (hc : WCtx nodes W.ctx w)
    {heap : eval.heap.Heap} {ps : List Place} (hw : WfHeap nodes heap)
    (h : WorldRep nodes heap W w wid ps T) {i : Usize} {I : Instance}
    (hI : InstanceRep nodes heap i.val I) (sd : Usize)
    (units : Slice (Usize × Usize × Usize)) (hu : UnitsOk nodes sd units.val)
    {mine : eval.query.table.IdSet} (hmine : ReadsOk ps mine)
    (hroom : load W heap ps + 3 * units.val.length + 5 ≤ Usize.max) :
    eval.query.world.World.site_sizes W heap i sd units mine ⦃ r => ∃ ps',
      Stp nodes w wid T W heap ps r.1 r.2.1 ps' ∧
      load r.1 r.2.1 ps' ≤ load W heap ps + 3 * units.val.length ∧
      (CellsSmall heap → CellsSmall r.2.1) ∧ ReadsOk ps' r.2.2 ∧
      ∀ ρ, Holds ps' r.2.2 ρ ↔ Holds ps mine ρ ∨ SiteSize I sd units.val ρ ⦄ := by
  let Q := fun k (W' : eval.query.world.World) (heap' : eval.heap.Heap) mine' =>
    ∃ ps', Stp nodes w wid T W heap ps W' heap' ps' ∧
      load W' heap' ps' ≤ load W heap ps + 3*k ∧ (CellsSmall heap → CellsSmall heap') ∧
      ReadsOk ps' mine' ∧ ∀ ρ, Holds ps' mine' ρ ↔ Holds ps mine ρ ∨ SiteSize I sd (units.val.take k) ρ
  suffices run : eval.query.world.World.site_sizes W heap i sd units mine ⦃ r => Q units.val.length r.1 r.2.1 r.2.2 ⦄ by
    simpa [Q] using run
  apply site_sizes_fold i sd units Q
  · exact ⟨ps,Stp.refl hw h,by simp,id,hmine,by simp [SiteSize]⟩
  · rintro k b c W' heap' mine' hx ⟨ps',hS,hl,hcs,hro,hH⟩
    have hc' : WCtx nodes W'.ctx w := hS.ctx ▸ hc
    obtain ⟨hbl,hcl,hex⟩ := hu _ (List.mem_of_getElem? hx) rfl
    have within := (List.getElem?_eq_some_iff.mp hx).1
    refine spec_mono (insert_size_walk hwe hc' hS.wf hS.rep (gv_instanceRep_ext hS.ext hI)
      (m := b) (u := c) ⟨rfl,hbl⟩ ⟨rfl,hcl⟩ hex hro (by omega)) ?_
    rintro r ⟨ps2,hS2,hl2,hcs2,hro2,hH2⟩
    refine ⟨ps2,hS.trans hS2,by omega,fun small => hcs2 (hcs small),hro2,fun ρ => ?_⟩
    rw [hH2,hH,List.take_add_one,hx]
    simp [SiteSize,or_assoc]
  · rintro k a b c W' heap' mine' hx diff ⟨ps',hS,hl,hcs,hro,hH⟩
    refine ⟨ps',hS,by omega,hcs,hro,fun ρ => ?_⟩
    rw [hH,List.take_add_one,hx]
    simp [SiteSize,diff]

/-- **`World::own_sizes`**: at a site `sd`, the size places of its units (`site_sizes`); at no
site, none. -/
theorem own_sizes_spec {nodes : List ir.program.Node} {w : World} {wid : Bool} {T : List Key}
    (hwe : WfExprs nodes) {W : eval.query.world.World} (hc : WCtx nodes W.ctx w)
    {heap : eval.heap.Heap} {ps : List Place} (hw : WfHeap nodes heap)
    (h : WorldRep nodes heap W w wid ps T) {i : Usize} {I : Instance}
    (hI : InstanceRep nodes heap i.val I) (site : Option Usize)
    (units : Slice (Usize × Usize × Usize)) (hu : ∀ sd, site = some sd → UnitsOk nodes sd units.val)
    {mine : eval.query.table.IdSet} (hmine : ReadsOk ps mine)
    (hroom : load W heap ps + 3 * units.val.length + 5 ≤ Usize.max) :
    eval.query.world.World.own_sizes W heap i site units mine ⦃ r => ∃ ps',
      Stp nodes w wid T W heap ps r.1 r.2.1 ps' ∧
      load r.1 r.2.1 ps' ≤ load W heap ps + 3 * units.val.length ∧
      (CellsSmall heap → CellsSmall r.2.1) ∧ ReadsOk ps' r.2.2 ∧
      ∀ ρ, Holds ps' r.2.2 ρ ↔ Holds ps mine ρ ∨ ∃ sd, site = some sd ∧ SiteSize I sd units.val ρ ⦄ := by
  unfold eval.query.world.World.own_sizes
  cases site with
  | none =>
    rw [spec_ok]
    refine ⟨ps, Stp.refl hw h, Nat.le_add_right _ _, id, hmine, fun ρ => ?_⟩
    simp
  | some sd =>
    refine spec_mono (site_sizes_spec hwe hc hw h hI sd units (hu sd rfl) hmine hroom) ?_
    rintro r ⟨ps', hS, hl, hcs, hro, hH⟩
    refine ⟨ps', hS, hl, hcs, hro, fun ρ => ?_⟩
    rw [hH]
    simp

/-! ## `canonical_ids` -/

/-- The ids of the canonical places of the ids `xs`. -/
def CanonIds (W : eval.query.world.World) (xs : List Nat) (y : Nat) : Prop :=
  ∃ x ∈ xs, ∃ j : Usize, W.canon.val[x]? = some (some j) ∧ j.val = y

/-- **The loop of `canonical_ids`.** -/
theorem canonical_ids_loop_spec (W : eval.query.world.World) {ids : eval.query.table.IdSet}
    {xs : List Nat} (hids : IdSetRep ids xs)
    (hdec : ∀ x ∈ xs, ∃ j : Usize, W.canon.val[x]? = some (some j))
    (hroom : xs.length + 2 ≤ Usize.max) {out0 : eval.query.table.IdSet}
    (hout0 : IdSetRep out0 []) :
    eval.query.world.World.canonical_ids_loop W.ctx.program W.ctx.annotations W.ctx.tables
      W.ctx.request W.kind W.rows_limit W.depth_limit W.table W.canon W.swaps W.finished
      W.waiting W.asked W.wanted W.runs W.gives W.classes W.reached W.renamer W.depths
      W.globals W.global_sets ids out0 0#usize
      ⦃ out => ∃ ys, IdSetRep out ys ∧ ∀ y, y ∈ ys ↔ CanonIds W xs y ⦄ := by
  have hlen : ids.items.val.length = xs.length := by rw [← hids.1, List.length_map]
  unfold eval.query.world.World.canonical_ids_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.table.IdSet × Usize => xs.length + 1 - q.2.val)
    (inv := fun q => q.2.val ≤ xs.length ∧ ∃ ys, IdSetRep q.1 ys ∧ ys.length ≤ q.2.val ∧
      ∀ y, y ∈ ys ↔ CanonIds W (xs.take q.2.val) y)
  · rintro ⟨out, r⟩ ⟨hr, ys, hys, hysl, hy⟩
    dsimp only at hr hys hysl hy ⊢
    unfold eval.query.world.World.canonical_ids_loop.body
    by_cases hlt : r < alloc.vec.Vec.len ids.items
    · simp only [hlt, ↓reduceIte]
      have hlt' : r.val < xs.length := by rw [← hlen]; simpa using hlt
      obtain ⟨x, hx⟩ : ∃ x, ids.items.val[r.val]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [vec_index_ok hx, bind_ok]
      have hxs : xs[r.val]? = some x.val := by
        rw [← hids.1, List.getElem?_map, hx]; rfl
      obtain ⟨j, hj⟩ := hdec x.val (List.mem_of_getElem? hxs)
      unfold eval.query.world.World.canonical_id
      dsimp only
      rw [vec_index_ok hj, bind_ok]
      dsimp only
      rw [bind_ok]
      refine spec_bind (idSet_insert_spec hys j (by omega)) ?_
      rintro ⟨b, out1⟩ ⟨-, hout1⟩
      obtain ⟨r1, hr1e, hr1v⟩ := usize_add_ok (x := r) (y := 1#usize) (by simp; omega)
      have hr1' : r1.val = r.val + 1 := by simpa using hr1v
      rw [hr1e]
      show (do let r3 ← (ok r1 : Result Usize); ok (cont (out1, r3))) ⦃ _ ⦄
      rw [bind_ok, spec_ok]
      refine ⟨⟨show r1.val ≤ _ by omega, _, hout1, ?_, fun y => ?_⟩, show _ - r1.val < _ by omega⟩
      · split <;> simp <;> omega
      · have hmem : y ∈ (if j.val ∈ ys then ys else ys ++ [j.val]) ↔ y ∈ ys ∨ y = j.val := by
          split
          · rename_i hm
            constructor
            · exact Or.inl
            · rintro (h | rfl)
              · exact h
              · exact hm
          · simp
        show y ∈ (if j.val ∈ ys then ys else ys ++ [j.val]) ↔ CanonIds W (xs.take r1.val) y
        rw [hmem, hy, hr1', List.take_add_one, hxs]
        unfold CanonIds
        simp only [Option.toList_some, List.mem_append, List.mem_singleton]
        constructor
        · rintro (⟨x', hx', j', hj', rfl⟩ | rfl)
          · exact ⟨x', Or.inl hx', j', hj', rfl⟩
          · exact ⟨x.val, Or.inr rfl, j, hj, rfl⟩
        · rintro ⟨x', hx' | rfl, j', hj', rfl⟩
          · exact Or.inl ⟨x', hx', j', hj', rfl⟩
          · rw [hj] at hj'
            cases hj'
            exact Or.inr rfl
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hre : r.val = xs.length := by
        have : ¬ r.val < ids.items.val.length := by simpa using hlt
        omega
      refine ⟨ys, hys, fun y => ?_⟩
      rw [hy, hre, List.take_length]
  · refine ⟨by simp, [], hout0, by simp, fun y => ?_⟩
    simp [CanonIds]

/-- **`World::canonical_ids`**: the ids of the canonical places of ids whose canonical place is
decided (the table `canon`; `WorldRep.canon` says what they are). -/
theorem canonical_ids_spec (W : eval.query.world.World) {ids : eval.query.table.IdSet}
    {xs : List Nat} (hids : IdSetRep ids xs)
    (hdec : ∀ x ∈ xs, ∃ j : Usize, W.canon.val[x]? = some (some j))
    (hroom : xs.length + 2 ≤ Usize.max) :
    eval.query.world.World.canonical_ids W ids ⦃ r => r.2 = W ∧ ∃ ys, IdSetRep r.1 ys ∧
      ∀ y, y ∈ ys ↔ CanonIds W xs y ⦄ := by
  unfold eval.query.world.World.canonical_ids
  step with idSet_new_spec as ⟨out0, hout0⟩
  refine spec_bind (canonical_ids_loop_spec W hids hdec hroom hout0) ?_
  rintro out ⟨ys, hys, hy⟩
  rw [spec_ok]
  exact ⟨rfl, ys, hys, hy⟩

end Lemma.Link.QueryWorld
