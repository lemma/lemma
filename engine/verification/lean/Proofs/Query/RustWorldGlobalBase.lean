module
public import Proofs.Query.RustWorldSwap
public import Proofs.Query.RustWorldRulesRec
public import Proofs.Query.RustKids
public import Proofs.Encode.IntakeSite
public import Proofs.EvidenceOfPlan

/-! Part C9d of goal 5, the walks of `engine/src/core/eval/query/world.rs` (proof plan 2.6): what the
proofs of the walk share.

- The premise `SiteSpec` of the world holds for a context that agrees with the plan of the world
  (`siteSpec_holds`, from `site_agree`).
- The growth of the load is counted by functions that grow (`Grows`): `recF g` bounds one call of
  `World::recall` (`recall_spec`), and one function that adds a cell or a place; `loopF F` bounds a
  loop of at most as many turns as the load, each of which grows the load by `F`.
- `Stp`: what every function of the walk keeps of a world of the model.
- The functions of `cells.rs` that add one cell (`path_push`, `make_frame`, `make_instance` with no
  arguments) add at most one cell, which holds at most one cell. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

/-! ## `Ctx::site` -/

/-- **The premise `SiteSpec` holds** for a context that agrees with the program and the annotations
of the world, when the definitions of the sites are names. -/
theorem siteSpec_holds {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World}
    (hca : Encode.CtxAgree ctx w.ctx.prog w.ctx.ann)
    (hlim : ∀ k d, w.ctx.evidence.site k = some d → d < nameLimit) : SiteSpec nodes ctx w := by
  intro heap q k hw hp
  refine spec_mono (Encode.site_agree ctx heap hw q k hca hp) ?_
  intro r ⟨hn, hs⟩
  have hsites := Evidence.ofPlan_sitesRight w.ctx.prog w.ctx.ann
  have he : r.map (·.val) = w.ctx.evidence.site k := by
    cases r with
    | none =>
      cases hv : w.ctx.evidence.site k with
      | none => rfl
      | some d => exact (hn rfl d ((hsites k d).mp hv)).elim
    | some d => exact ((hsites k d.val).mpr (hs d rfl)).symm
  refine ⟨he, fun d hd => ?_⟩
  subst hd
  exact hlim k d.val he.symm

/-! ## Binds -/

/-- A bind whose first call gives `x`. -/
theorem spec_bind_ok {α β : Type} {m : Result α} {x : α} (h : m = ok x) {k : α → Result β}
    {P : β → Prop} (hk : k x ⦃ P ⦄) : (Std.bind m k) ⦃ P ⦄ := by
  rw [h, bind_ok]
  exact hk

/-! ## Growth -/

/-- The load after one call of `World::recall` (`recall_spec`), and so after one function that adds
a cell or a place. -/
def recF (g : Nat → Nat) (n : Nat) : Nat := (stepF g)^[n * (4 * (n + 1)) + 6] (n + 1)

theorem grows_recF {g : Nat → Nat} (hg : Grows g) : Grows (recF g) := by
  have hS := grows_stepF hg
  refine ⟨fun a b hab => ?_, fun n => ?_⟩
  · have hk : a * (4 * (a + 1)) + 6 ≤ b * (4 * (b + 1)) + 6 := by
      have := Nat.mul_le_mul hab (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hab 1))
      omega
    exact (iterate_mono hS _ (Nat.succ_le_succ hab)).trans (iterate_le_iterate hS hk _)
  · exact (Nat.le_succ n).trans (le_iterate hS _ _)

/-- One call bounds a square and a few more. -/
theorem recF_ge {g : Nat → Nat} (hg : Grows g) (n : Nat) : n * n + 3 * n + 4 ≤ recF g n := by
  have hS := grows_stepF hg
  have h1 : (stepF g)^[1] (n + 1) ≤ recF g n :=
    iterate_le_iterate hS (show 1 ≤ n * (4 * (n + 1)) + 6 by omega) _
  have h2 : stepF g (n + 1) = 2 * (n + 1) + 1 + 3 * (n + 1) * (n + 1) + g (n + 1) := rfl
  have h3 : (stepF g)^[1] (n + 1) = stepF g (n + 1) := rfl
  have h4 := hg.2 (n + 1)
  nlinarith

/-- A loop of at most as many turns as the load, each of which grows the load by `F`. -/
def loopF (F : Nat → Nat) (n : Nat) : Nat := F^[n] n

theorem grows_iterate {F : Nat → Nat} (hF : Grows F) (k : Nat) : Grows F^[k] :=
  ⟨iterate_mono hF k, fun n => le_iterate hF k n⟩

theorem grows_comp {F G : Nat → Nat} (hF : Grows F) (hG : Grows G) : Grows (fun n => F (G n)) :=
  ⟨fun _ _ h => hF.1 (hG.1 h), fun n => (hG.2 n).trans (hF.2 _)⟩

theorem grows_loopF {F : Nat → Nat} (hF : Grows F) : Grows (loopF F) :=
  ⟨fun a b h => (iterate_mono hF a h).trans (iterate_le_iterate hF h b), fun n => le_iterate hF n n⟩

theorem grows_max {F G : Nat → Nat} (hF : Grows F) (hG : Grows G) :
    Grows (fun n => max (F n) (G n)) :=
  ⟨fun _ _ h => max_le_max (hF.1 h) (hG.1 h), fun n => (hF.2 n).trans (le_max_left _ _)⟩

/-- The load after `k` turns of a loop of at most `n` turns, from a load of at most `n`. -/
theorem loop_le {F : Nat → Nat} (hF : Grows F) {k n : Nat} (hk : k ≤ n) : F^[k] n ≤ loopF F n :=
  iterate_le_iterate hF hk n

theorem iterate_succ_le {F : Nat → Nat} (hF : Grows F) {k m n x : Nat} (hx : x ≤ F^[k] n)
    (hk : k + 1 ≤ m) : F x ≤ F^[m] n := by
  have := hF.1 hx
  rw [← Function.iterate_succ_apply' F k n] at this
  exact this.trans (iterate_le_iterate hF hk n)

/-! ## What a function of the walk keeps -/

/-- What a function of the walk keeps of a world of the model: the heap grows and stays well
formed, the context and the tables `classes` and `reached` are kept, and what `ensure` relies on
(`KeepsA`), and the records of the finished places and the memo of the global reads (`KeepsR`);
the world stays a world of the model, with more places and the same roots met. -/
structure Stp (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (W' : eval.query.world.World) (heap' : eval.heap.Heap) (ps' : List Place) : Prop where
  ext : HeapExtends heap heap'
  wf : WfHeap nodes heap'
  ctx : W'.ctx = W.ctx
  keeps : KeepsR W W'
  classes : W'.classes = W.classes
  reached : W'.reached = W.reached
  pre : ps <+: ps'
  rep : WorldRep nodes heap' W' w wid ps' T

theorem Stp.refl {nodes : List ir.program.Node} {w : World} {wid : Bool} {T : List Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T) :
    Stp nodes w wid T W heap ps W heap ps :=
  ⟨heapExtends_refl _, hw, rfl, keepsR_refl W, rfl, rfl, List.prefix_refl _, h⟩

theorem Stp.trans {nodes : List ir.program.Node} {w : World} {wid : Bool} {T : List Key}
    {W W1 W2 : eval.query.world.World} {heap heap1 heap2 : eval.heap.Heap}
    {ps ps1 ps2 : List Place} (a : Stp nodes w wid T W heap ps W1 heap1 ps1)
    (b : Stp nodes w wid T W1 heap1 ps1 W2 heap2 ps2) :
    Stp nodes w wid T W heap ps W2 heap2 ps2 :=
  ⟨heapExtends_trans a.ext b.ext, b.wf, b.ctx.trans a.ctx, keepsR_trans a.keeps b.keeps,
    b.classes.trans a.classes, b.reached.trans a.reached, a.pre.trans b.pre, b.rep⟩

/-! ## The functions that add one cell -/

/-- A heap that grew by at most `k` cells and cells held. -/
def HeapGrow (nodes : List ir.program.Node) (k : Nat) (heap heap' : eval.heap.Heap) : Prop :=
  HeapExtends heap heap' ∧ WfHeap nodes heap' ∧
    heap'.cells.val.length + kidsSum heap' heap'.cells.val.length ≤
      heap.cells.val.length + kidsSum heap heap.cells.val.length + k

/-- A heap with at most one more cell, which holds at most one cell. -/
abbrev HeapStep (nodes : List ir.program.Node) (heap heap' : eval.heap.Heap) : Prop :=
  HeapGrow nodes 2 heap heap'

theorem HeapGrow.refl {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) (k : Nat) : HeapGrow nodes k heap heap :=
  ⟨heapExtends_refl _, hw, Nat.le_add_right _ _⟩

theorem HeapGrow.trans {nodes : List ir.program.Node} {h h1 h2 : eval.heap.Heap} {a b : Nat}
    (x : HeapGrow nodes a h h1) (y : HeapGrow nodes b h1 h2) : HeapGrow nodes (a + b) h h2 :=
  ⟨heapExtends_trans x.1 y.1, y.2.1, by have := x.2.2; have := y.2.2; omega⟩

theorem HeapGrow.mono {nodes : List ir.program.Node} {h h1 : eval.heap.Heap} {a b : Nat}
    (x : HeapGrow nodes a h h1) (hab : a ≤ b) : HeapGrow nodes b h h1 :=
  ⟨x.1, x.2.1, by have := x.2.2; omega⟩

/-- Interning a draft of at most one part. -/
theorem intern_step {nodes : List ir.program.Node} {heap : eval.heap.Heap} {d : eval.heap.Draft}
    (hw : WfHeap nodes heap) (hwe : ¬ NeedsExprs d) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hd : DraftValid heap d) (hp : ∀ j ∈ draftParts d, j < heap.cells.val.length)
    (hr : DraftInRange nodes.length d) (hk : KeysFit d) (hlen : (draftParts d).length ≤ 1) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.heap.Heap.intern heap d = ok (id, heap') ∧
      HeapStep nodes heap heap' := by
  obtain ⟨id, heap', hint, hext, hw', hl, ⟨c, hc, hv⟩, -, hcase⟩ :=
    heap_intern_spec heap d hw (fun h => (hwe h).elim) hroom hd hp hr hk
  refine ⟨id, heap', hint, hext, hw', ?_⟩
  have hb := kidsSum_bound hw hext (newKidsLe_intern hc hv hcase)
  have hle := hext.1.length_le
  have : (heap'.cells.val.length - heap.cells.val.length) * (draftParts d).length ≤ 1 :=
    Nat.mul_le_mul (show heap'.cells.val.length - heap.cells.val.length ≤ 1 by omega) hlen
  omega

/-- `path_push` adds at most one cell, of a key. -/
theorem path_push_step {nodes : List ir.program.Node} (hwe : WfExprs nodes)
    {heap : eval.heap.Heap} {p : Usize} {s : eval.heap.Seg} {k : Key} {g : Segment}
    (hw : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hp : PathRep heap p.val k) (hs : SegRep s g) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.cells.path_push heap p s = ok (id, heap') ∧
      HeapStep nodes heap heap' ∧ PathRep heap' id.val (k ++ [g]) := by
  obtain ⟨id, heap', e, -, -, -, hpr, -⟩ :=
    gv_path_push (Lemma.Machine.gvInternAt_of hwe) hw hroom hp hs
  obtain ⟨id2, heap2, e2, hst⟩ := intern_step (d := .PathPush p s) hw (by simp [NeedsExprs]) hroom
    (by simp [DraftValid]) (by simp [draftParts]; exact hp.lt) (by simp [DraftInRange])
    (by simp [KeysFit]) (by simp [draftParts])
  have e3 : eval.cells.path_push heap p s = eval.heap.Heap.intern heap (.PathPush p s) := rfl
  rw [e3, e2] at e
  simp only [Result.ok.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨_, _, by rw [e3, e2], hst, hpr⟩

/-- `make_frame` adds at most one cell, which holds its instance. -/
theorem make_frame_step {nodes : List ir.program.Node} (hwe : WfExprs nodes)
    {heap : eval.heap.Heap} {i : Usize} {o : Option Usize} {I : Instance} {ol : Option Nat}
    (hw : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hi : InstanceRep nodes heap i.val I) (ho : OptNatRep o ol) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.cells.make_frame heap i o = ok (id, heap') ∧
      HeapStep nodes heap heap' ∧ FrameRep nodes heap' id.val (.mk I [] ol) := by
  obtain ⟨id, heap', e, -, -, -, hfr, -⟩ :=
    gv_make_frame (Lemma.Machine.gvInternAt_of hwe) hw hroom hi ho
  have hil : i.val < heap.cells.val.length := by
    cases hi with
    | mk h _ _ _ _ => exact (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨id2, heap2, e2, hst⟩ := intern_step (d := .FrameRoot i o) hw (by simp [NeedsExprs])
    hroom (by simp [DraftValid]) (by simp [draftParts]; exact hil) (by simp [DraftInRange])
    (by simp [KeysFit]) (by simp [draftParts])
  have e3 : eval.cells.make_frame heap i o = eval.heap.Heap.intern heap (.FrameRoot i o) := rfl
  rw [e3, e2] at e
  simp only [Result.ok.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨_, _, by rw [e3, e2], hst, hfr⟩

/-- `make_instance` with no arguments adds at most one cell, which holds its key. -/
theorem make_instance_step {nodes : List ir.program.Node} (hwe : WfExprs nodes)
    {heap : eval.heap.Heap} {d p : Usize} {dl : Nat} {k : Key}
    (hw : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hd : NatRep d dl) (hp : PathRep heap p.val k) :
    ∃ (id : Usize) (heap' : eval.heap.Heap),
      eval.cells.make_instance heap d p (alloc.vec.Vec.new eval.heap.Arg) = ok (id, heap') ∧
      HeapStep nodes heap heap' ∧ InstanceRep nodes heap' id.val (.mk dl k []) := by
  obtain ⟨id, heap', e, -, -, -, hir, -⟩ :=
    gv_make_instance (Lemma.Machine.gvInternAt_of hwe) hw hroom hd hp
  obtain ⟨id2, heap2, e2, hst⟩ := intern_step
    (d := .Instance d p (alloc.vec.Vec.new eval.heap.Arg).deref) hw (by simp [NeedsExprs]) hroom
    (by simp [DraftValid]) (by simp [draftParts, alloc.vec.Vec.deref]; exact hp.lt)
    (by simp [DraftInRange]) (by simp [KeysFit])
    (by simp [draftParts, alloc.vec.Vec.deref, alloc.vec.Vec.new])
  have e3 : eval.cells.make_instance heap d p (alloc.vec.Vec.new eval.heap.Arg) =
      eval.heap.Heap.intern heap (.Instance d p (alloc.vec.Vec.new eval.heap.Arg).deref) := rfl
  rw [e3, e2] at e
  simp only [Result.ok.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨_, _, by rw [e3, e2], hst, hir⟩

/-- `Heap::intern` of a small draft keeps the heap small. -/
theorem intern_small {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {d : eval.heap.Draft} {id : Usize} (hw : WfHeap nodes heap) (hwe : ¬ NeedsExprs d)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) (hd : DraftValid heap d)
    (hp : ∀ j ∈ draftParts d, j < heap.cells.val.length) (hr : DraftInRange nodes.length d)
    (hk : KeysFit d) (he : eval.heap.Heap.intern heap d = ok (id, heap'))
    (hs : CellsSmall heap) (hsm : DraftSmall heap.cells.val.length d) : CellsSmall heap' := by
  obtain ⟨id2, heap2, e2, -, -, -, hcell, -, hcase⟩ :=
    heap_intern_spec heap d hw (fun h => (hwe h).elim) hroom hd hp hr hk
  rw [e2] at he
  simp only [Result.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact cellsSmall_intern hs hsm hcell hcase

/-- `path_push` keeps the heap small: it adds a cell of a key at most. -/
theorem path_push_small {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {p id : Usize} {s : eval.heap.Seg} {k : Key} (hw : WfHeap nodes heap)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) (hp : PathRep heap p.val k)
    (he : eval.cells.path_push heap p s = ok (id, heap')) (hs : CellsSmall heap) :
    CellsSmall heap' :=
  intern_small (d := .PathPush p s) hw (by simp [NeedsExprs]) hroom (by simp [DraftValid])
    (by simp [draftParts]; exact hp.lt) (by simp [DraftInRange]) (by simp [KeysFit]) he hs
    (by simp [DraftSmall])

/-- `path_push` adds at most one cell (rd-run-12: the exact count the ledger charges). -/
theorem path_push_len {nodes : List ir.program.Node} (hwe : WfExprs nodes) {heap heap' : eval.heap.Heap}
    {p id : Usize} {s : eval.heap.Seg} {k : Key} {g : Segment} (hw : WfHeap nodes heap)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) (hp : PathRep heap p.val k) (hs : SegRep s g)
    (he : eval.cells.path_push heap p s = ok (id, heap')) :
    heap'.cells.val.length ≤ heap.cells.val.length + 1 := by
  obtain ⟨id2, heap2, e, -, hlen, -⟩ :=
    gv_path_push (Lemma.Machine.gvInternAt_of hwe) hw hroom hp hs
  rw [he] at e
  simp only [Result.ok.injEq, Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  exact hlen

/-- `make_frame` keeps the heap small: it adds a frame. -/
theorem make_frame_small {nodes : List ir.program.Node} (hwe : WfExprs nodes)
    {heap heap' : eval.heap.Heap} {i id : Usize} {o : Option Usize} {I : Instance}
    {ol : Option Nat} (hw : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hi : InstanceRep nodes heap i.val I) (ho : OptNatRep o ol)
    (he : eval.cells.make_frame heap i o = ok (id, heap')) (hs : CellsSmall heap) :
    CellsSmall heap' := by
  obtain ⟨id2, heap2, e2, -, -, -, -, hsm⟩ :=
    gv_make_frame_small (Lemma.Machine.gvInternAt_of hwe) hw hroom hi ho
  rw [e2] at he
  simp only [Result.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  exact hsm hs

/-- `make_instance` with no arguments keeps the heap small: it adds an instance with no
arguments. -/
theorem make_instance_small {nodes : List ir.program.Node} (hwe : WfExprs nodes)
    {heap heap' : eval.heap.Heap} {d p id : Usize} {dl : Nat} {k : Key}
    (hw : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hd : NatRep d dl) (hp : PathRep heap p.val k)
    (he : eval.cells.make_instance heap d p (alloc.vec.Vec.new eval.heap.Arg) = ok (id, heap'))
    (hs : CellsSmall heap) : CellsSmall heap' := by
  obtain ⟨id2, heap2, e2, -, -, -, -, hsm⟩ :=
    gv_make_instance_small (Lemma.Machine.gvInternAt_of hwe) hw hroom hd hp
  rw [e2] at he
  simp only [Result.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  exact hsm hs

/-- A world of the model on a heap that grew. -/
theorem Stp.heap {nodes : List ir.program.Node} {w : World} {wid : Bool} {T : List Key}
    {W : eval.query.world.World} {heap heap' : eval.heap.Heap} {ps : List Place} {k : Nat}
    (h : WorldRep nodes heap W w wid ps T) (hs : HeapGrow nodes k heap heap') :
    Stp nodes w wid T W heap ps W heap' ps ∧ load W heap' ps ≤ load W heap ps + k := by
  obtain ⟨he, hw', hl⟩ := hs
  refine ⟨⟨he, hw', rfl, keepsR_refl W, rfl, rfl, List.prefix_refl _, worldRep_mono he h⟩, ?_⟩
  unfold load
  omega

end Lemma.Link.QueryWorld
