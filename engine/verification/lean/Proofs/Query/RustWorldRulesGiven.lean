module

public import Proofs.Query.RustWorldRulesSupplied
public import Proofs.Query.RustWorldGlobalUnit
public import Proofs.Query.RustWorldGlobalReads
public import Proofs.Query.RustWorldGlobalUnsettled
public import Proofs.Query.RustWorldRulesPrem
public import Proofs.Query.RustWorldElemsBase

/-! Part C9b of goal 5, run 8: **the `given` rules of `compute`** (`world.rs`): `unit_reads_all`
(what reading each named unit reads, `UnitReads`), `request_reads`, `fallback_elements`,
`given_reads` and `given_rules`, against `givenRep`, `suppliedEls`, `givenRowsEls`, `fallbackSrc`
and `SupRead` (QueryRecordJoin.lean, QueryRecord.lean). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Ir Lemma.Ir.Record Lemma.Ir.RecordJoin Lemma.Link.Lists Lemma.Link.TableSpec
open Lemma.Link.QueryTable Lemma.Ir.Demand

variable {nodes : List ir.program.Node} {w : World} {wid : Bool}

/-- **`IdSet::insert_all`** of a set of places of `ps` into a set of places of `ps`. -/
theorem placesOf_insert_all {ps : List Place} {s : eval.query.table.IdSet} {S : Place → Prop}
    (h : PlacesOf ps s S) {o : eval.query.table.IdSet} (ho : ReadsOk ps o)
    (hroom : 2 * ps.length + 2 ≤ Usize.max) :
    eval.query.table.IdSet.insert_all s o ⦃ r =>
      PlacesOf ps r.2 (fun ρ => S ρ ∨ Holds ps o ρ) ⦄ := by
  obtain ⟨xs, hs, hl, hS⟩ := h
  obtain ⟨ys, hys, hyl⟩ := ho
  have h1 := placesOf_length hs hl
  have h2 := placesOf_length hys hyl
  refine spec_mono (idSet_insert_all_spec hs hys (by omega)) fun r hr => ?_
  refine ⟨_, hr.2, fun x hx => ?_, fun ρ => ?_⟩
  · rcases mem_idUnion.mp hx with hx | hx
    · exact hl x hx
    · exact hyl x hx
  · show S ρ ∨ Holds ps o ρ ↔ _
    rw [hS ρ]
    simp only [Holds, idsOf_eq hys, mem_idUnion]
    constructor
    · rintro (⟨x, hx, hρ⟩ | ⟨x, hx, hρ⟩)
      · exact ⟨x, Or.inl hx, hρ⟩
      · exact ⟨x, Or.inr hx, hρ⟩
    · rintro ⟨x, hx | hx, hρ⟩
      · exact Or.inl ⟨x, hx, hρ⟩
      · exact Or.inr ⟨x, hx, hρ⟩

/-- `StpR` from `Stp`: `Stp` keeps the records (`KeepsR`). -/
theorem stpR_of_stp {T : List Key} {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} (h : Stp nodes w wid T W heap ps W' heap' ps') :
    StpR nodes w wid T W heap ps W' heap' ps' :=
  ⟨h, h.keeps.2.1⟩

/-! ## `unit_reads_all` -/

/-- The load bound of one `unit_reads_of`. -/
def ureadF (g : Nat → Nat) (n : Nat) : Nat := 4 * walkG g n

theorem grows_ureadF {g : Nat → Nat} (hg : Grows g) : Grows (ureadF g) := by
  have hW := grows_walkG hg
  exact ⟨fun a b h => by unfold ureadF; have := hW.1 h; omega,
    fun n => by unfold ureadF; have := hW.2 n; omega⟩

/-- A unit that `unit_reads_of` can read: its key has no position `0`, and the program has its
`sizeOf` node. -/
def UnitOk (nodes : List ir.program.Node) (f : Key × Nat × Nat × Int) : Prop :=
  Segment.position 0 ∉ f.1 ∧ ∃ i, ExprRep nodes i (.sizeOf f.2.1 f.2.2.1)

/-- The invariant of the loop of `unit_reads_all`. -/
def UInv (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (g : Nat → Nat) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (Fs : List (Key × Nat × Nat × Int)) (S0 : Place → Prop)
    (x : eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet × Usize) : Prop :=
  ∃ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (reads : eval.query.table.IdSet) (k : Usize),
    x = (W, heap, reads, k) ∧ k.val ≤ Fs.length ∧
    StpR nodes w wid T W0 heap0 ps0 W heap ps ∧
    load W heap ps ≤ (ureadF g)^[k.val] (load W0 heap0 ps0) ∧ CellsSmall heap ∧
    PlacesOf ps reads (fun σ => S0 σ ∨ ∃ f ∈ Fs.take k.val, ∃ rs, UnitReads w f rs ∧ σ ∈ rs)

/-- What `unit_reads_all` gives: on `Ok`, the reads of every unit added; on `Err`, a place on the
walk to a unit, not finished. -/
def UPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (Fs : List (Key × Nat × Nat × Int)) (S0 : Place → Prop) (B : Nat)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.table.IdSet) : Prop :=
  ∃ ps', StpR nodes w wid T W0 heap0 ps0 q.2.1 q.2.2.1 ps' ∧ load q.2.1 q.2.2.1 ps' ≤ B ∧
    CellsSmall q.2.2.1 ∧
    (q.1 = .Ok () →
      PlacesOf ps' q.2.2.2 (fun σ => S0 σ ∨ ∃ f ∈ Fs, ∃ rs, UnitReads w f rs ∧ σ ∈ rs)) ∧
    (∀ e, q.1 = .Err e → ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧
      ∃ f ∈ Fs, WalkDem w (ToUnit f.1) σ)

/-- What a function that adds reads gives: on `Ok`, the reads `Rd` added; on `Err`, a place of
which `Er` holds, not finished. -/
def UPost' (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (S0 : Place → Prop) (B : Nat) (Rd Er : Place → Prop)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.table.IdSet) : Prop :=
  ∃ ps', StpR nodes w wid T W0 heap0 ps0 q.2.1 q.2.2.1 ps' ∧ load q.2.1 q.2.2.1 ps' ≤ B ∧
    CellsSmall q.2.2.1 ∧
    (q.1 = .Ok () → PlacesOf ps' q.2.2.2 (fun σ => S0 σ ∨ Rd σ)) ∧
    (∀ e, q.1 = .Err e → ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧ Er σ)

/-- **The loop of `unit_reads_all`** over the named units `fs` (`NamedRep` of the units `Fs`). -/
theorem unit_reads_all_spec {A : Annotations} {L : Limits} (E : Demand.Env w A L)
    {g : Nat → Nat} (hg : Grows g) (hK : KidsSpec nodes g) (hwe : WfExprs nodes) {T : List Key}
    {W0 : eval.query.world.World} {heap0 : eval.heap.Heap} {ps0 : List Place}
    (hc : WCtx nodes W0.ctx w) (hreq : RequestRep heap0 W0.ctx.request w.ctx.req)
    (hw0 : WfHeap nodes heap0) (h0 : WorldRep nodes heap0 W0 w wid ps0 T)
    (hcs0 : CellsSmall heap0) (fs : Slice (Usize × Usize × Usize))
    {Fs : List (Key × Nat × Nat × Int)} (hfs : List.Forall₂ (NamedRep heap0) fs.val Fs)
    (hok : ∀ f ∈ Fs, UnitOk nodes f)
    {reads0 : eval.query.table.IdSet} {S0 : Place → Prop} (hS0 : PlacesOf ps0 reads0 S0)
    (hroom : 12 * walkG g ((ureadF g)^[Fs.length] (load W0 heap0 ps0)) + 8 ≤ Usize.max) :
    eval.query.world.World.unit_reads_all W0 heap0 fs reads0
      ⦃ UPost nodes w wid T W0 heap0 ps0 Fs S0 ((ureadF g)^[Fs.length] (load W0 heap0 ps0)) ⦄ := by
  have hF := grows_ureadF hg
  have hW := grows_walkG hg
  obtain ⟨B, hB⟩ : ∃ B, B = (ureadF g)^[Fs.length] (load W0 heap0 ps0) := ⟨_, rfl⟩
  rw [← hB]
  rw [← hB] at hroom
  have hlen : fs.val.length = Fs.length := hfs.length_eq
  have hmax := fs.property
  unfold eval.query.world.World.unit_reads_all eval.query.world.World.unit_reads_all_loop
  apply loop.spec_decr_nat
    (measure := fun q => Fs.length + 1 - q.2.2.2.val)
    (inv := UInv nodes w wid T g W0 heap0 ps0 Fs S0)
  · rintro x ⟨W1, heap1, ps1, reads1, k, rfl, hk, hS1, hl1, hcs1, hrd1⟩
    dsimp only
    unfold eval.query.world.World.unit_reads_all_loop.body
    have hlB : load W1 heap1 ps1 ≤ B := hl1.trans (hB ▸ iterate_le_iterate hF hk _)
    by_cases hlt : k < Slice.len fs
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < Fs.length := by
        have : k.val < fs.val.length := by simpa using hlt
        omega
      obtain ⟨e, f, he, hf, hef⟩ := forall₂_getElem?_both hfs (i := k.val) (by omega)
      have hix : Slice.index_usize fs k = ok e := by simp [Slice.index_usize, he]
      rw [hix, bind_ok]
      obtain ⟨i1, i2, i3⟩ := e
      have hmem : f ∈ Fs := List.mem_of_getElem? hf
      obtain ⟨hz, hex⟩ := hok f hmem
      have hp1 : PathRep heap1 i1.val f.1 := pathRep_mono hS1.1.ext hef.1
      have hc1 : WCtx nodes W1.ctx w := hS1.1.ctx ▸ hc
      have hreq1 : RequestRep heap1 W1.ctx.request w.ctx.req := by
        rw [hS1.1.ctx]; exact gv_requestRep_ext hS1.1.ext hreq
      have hrF : ureadF g (load W1 heap1 ps1) ≤ (ureadF g)^[k.val + 1] (load W0 heap0 ps0) := by
        rw [Function.iterate_succ_apply']; exact hF.1 hl1
      have hrB : (ureadF g)^[k.val + 1] (load W0 heap0 ps0) ≤ B :=
        hB ▸ iterate_le_iterate hF (show k.val + 1 ≤ Fs.length by omega) _
      have hwB : walkG g (load W1 heap1 ps1) ≤ walkG g B := hW.1 hlB
      step with unit_reads_of_spec E hg hK hwe hc1 hreq1 hS1.1.wf hS1.1.rep hp1 hz hef.2.1 hef.2.2
        hex (by omega) as ⟨r2, W2, heap2, hpost⟩
      obtain ⟨ps2, hS2, hl2, hcs2, hres⟩ := hpost
      dsimp only at hl2 hcs2
      have hBw := hW.2 B
      have hcs2' := hcs2 hcs1
      have hWl : ureadF g (load W1 heap1 ps1) = 4 * walkG g (load W1 heap1 ps1) := rfl
      cases r2 with
      | Ok out =>
        obtain ⟨hro, hho⟩ := hres
        rw [branch_ok', bind_ok]
        dsimp only
        have hps2 : ps2.length ≤ load W2 heap2 ps2 := by unfold load; omega
        step with placesOf_insert_all (placesOf_mono hS2.pre hrd1) hro (by omega) as
          ⟨b2, reads2, hrd2⟩
        obtain ⟨k2, hk2, hk2v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; omega)
        have hk2' : k2.val = k.val + 1 := by simpa using hk2v
        rw [hk2, bind_ok, spec_ok]
        refine ⟨⟨W2, heap2, ps2, reads2, k2, rfl, by omega, hS1.trans (stpR_of_stp hS2),
          by rw [hk2']; omega, hcs2', ?_⟩, ?_⟩
        · rw [hk2', take_succ_of hf]
          refine placesOf_iff hrd2 (fun σ => ?_)
          rw [hho f.2.2.2 σ]
          simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro ((h | ⟨f', hf', hσ⟩) | ⟨rs, hrs, hσ⟩)
            · exact Or.inl h
            · exact Or.inr ⟨f', Or.inl hf', hσ⟩
            · exact Or.inr ⟨f, Or.inr rfl, rs, hrs, hσ⟩
          · rintro (h | ⟨f', hf' | rfl, hσ⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr ⟨f', hf', hσ⟩)
            · exact Or.inr hσ
        · show Fs.length + 1 - k2.val < Fs.length + 1 - k.val
          omega
      | Err q =>
        obtain ⟨σ, hpq, hwd, hu⟩ := hres
        rw [branch_err', bind_ok]
        simp only [from_residual_err', bind_ok, spec_ok]
        refine ⟨ps2, hS1.trans (stpR_of_stp hS2), by show load W2 heap2 ps2 ≤ B; omega, hcs2',
          fun h => (nomatch h), fun e' he' => ?_⟩
        injection he' with he'
        subst he'
        exact ⟨σ, hpq, hu, f, hmem, hwd⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : k.val = Fs.length := by
        have : ¬ k.val < fs.val.length := by simpa using hlt
        omega
      rw [hie, List.take_length] at hrd1
      exact ⟨ps1, hS1, hlB, hcs1, fun _ => hrd1, fun e he => (nomatch he)⟩
  · refine ⟨W0, heap0, ps0, reads0, 0#usize, rfl, by simp, StpR.refl hw0 h0, by simp, hcs0, ?_⟩
    exact placesOf_iff hS0 (fun σ => by simp)

/-! ## `request_reads` -/

/-- `UnitReads` reads the path, the measure and the unit of a named unit, not its power. -/
theorem unitReads_pow {a : Key} {b c : Nat} {z z' : Int} {rs : List Place}
    (h : UnitReads w (a, b, c, z) rs) : UnitReads w (a, b, c, z') rs := by
  cases h with
  | size hκ hi => exact .size hκ hi
  | list hq hκ hi hD hm hr => exact .list hq hκ hi hD hm hr

/-- **`shape_of_member`** (`given.rs`): whether the request value has the shape of the member
(`Shape`). The same proof as the `shape_of_member` step of `unsettled_spec` (C9d), as a lemma. -/
theorem shape_of_member_spec {L : Limits} (hrep : w.ctx.Representable) (hδ : w.ctx.δ = δRust)
    (hset : Setup w.ctx w.ctx.ann L) {W : eval.query.world.World} {heap : eval.heap.Heap}
    {frame l : Usize} {Φ : Frame} {D : Definition} {m : MemberDecl} {ty : ir.syntax.Ty}
    (hca : Encode.CtxAgree W.ctx w.ctx.prog w.ctx.ann) (hH : WHeap nodes W.ctx heap w)
    (hw : WfHeap nodes heap) (hreq : RequestRep heap W.ctx.request w.ctx.req)
    (hf : FrameRep nodes heap frame.val Φ)
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l.val = some m)
    (hT : TyRep ty m.ty) {v : Usize} {RV : ReqVal}
    (hRV : ReqValRep W.ctx.request.values.val heap v.val RV) (hcost : RV.cost + 64 ≤ 2 ^ 32) :
    eval.given.shape_of_member W.ctx heap frame l ty v ⦃ b =>
      (b = true ↔ Shape w.ctx Φ.instance.definition l.val m.ty RV) ⦄ := by
  obtain ⟨memo, hE⟩ := stepEnvCore_of (L := L) hca hH hw hreq hrep hδ hset
  obtain ⟨rvR, hid⟩ := reqValRep_get hRV
  unfold eval.given.shape_of_member
  step with gv_frame_instance hf as ⟨i2, hi2⟩
  step with gv_instance_definition hi2 as ⟨d2, hd2⟩
  rw [gvCopyTy_proof ty, bind_ok, Lists.vec_index_usize_ok _ _ _ hid, bind_ok]
  obtain ⟨b, hbe, hiff⟩ := gs_shape_top gvSite_proof gvSizeRow_proof gvUnitRank_proof
    gvMemberRank_proof gvFactorsDim_proof hE
    { frame := frame, «instance» := i2, definition := d2, label := l, ty := ty }
    Φ.instance l.val m.ty hd2.1 rfl ⟨D, m, hD, hm⟩ hT v.val rvR RV hRV hid hcost
  rw [hbe, spec_ok]
  exact hiff

theorem forall₂_mem_right {α β : Type} {P : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ P xs ys → ∀ {y}, y ∈ ys → ∃ x ∈ xs, P x y
  | _, _, .nil, _, hy => by cases hy
  | _, _, .cons hxy h, _, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · obtain ⟨x, hx, hp⟩ := forall₂_mem_right h hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hp⟩

theorem forall₂_mem_left {α β : Type} {P : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ P xs ys → ∀ {x}, x ∈ xs → ∃ y ∈ ys, P x y
  | _, _, .nil, _, hx => by cases hx
  | _, _, .cons hxy h, _, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · obtain ⟨y, hy, hp⟩ := forall₂_mem_left h hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hp⟩

theorem exists_forall₂_of {α β : Type} {P : α → β → Prop} :
    ∀ {xs : List α}, (∀ x ∈ xs, ∃ y, P x y) → ∃ ys, List.Forall₂ P xs ys
  | [], _ => ⟨[], .nil⟩
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := h x List.mem_cons_self
    obtain ⟨ys, hys⟩ := exists_forall₂_of (fun z hz => h z (List.mem_cons_of_mem _ hz))
    exact ⟨y :: ys, .cons hy hys⟩

/-- What a `given` reads of the request value `RV` supplied for it (`MayRead'.supplied` at the
place, `SupRead`): when `RV` has the shape of the member, what reading each unit it names reads. -/
def ReqRead (w : World) (d l : Nat) (T : Ty) (RV : ReqVal) (σ : Place) : Prop :=
  Shape w.ctx d l T RV ∧ ∃ f rs, RV.Names f ∧ UnitReads w f rs ∧ σ ∈ rs

/-- A place on the walk to a unit that the value `RV` of the shape of the member names. -/
def ReqErr (w : World) (d l : Nat) (T : Ty) (RV : ReqVal) (σ : Place) : Prop :=
  Shape w.ctx d l T RV ∧ ∃ f, RV.Names f ∧ WalkDem w (ToUnit f.1) σ

/-- **`World::request_reads`** at the `given` `l` of the frame `frame` (`Φ`) whose member is `m`,
of the request value `RV` (the id `rv`, its cost within the limit of `Representable`). `named` gives
at most `RV.cost` units (`named_spec`), so the loop over them runs at most `RV.cost` times. -/
theorem request_reads_spec {A : Annotations} {L : Limits} (E : Demand.Env w A L)
    (hrep : w.ctx.Representable) (hδ : w.ctx.δ = δRust) (hset : Setup w.ctx w.ctx.ann L)
    {g : Nat → Nat} (hg : Grows g) (hK : KidsSpec nodes g) {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hc : WCtx nodes W.ctx w) (hH : WHeap nodes W.ctx heap w)
    (hreq : RequestRep heap W.ctx.request w.ctx.req) (hw : WfHeap nodes heap)
    (h : WorldRep nodes heap W w wid ps T) (hcs : CellsSmall heap)
    {frame l : Usize} {fb : Option Usize} {Φ : Frame} {D : Definition} {m : MemberDecl}
    {ty : ir.syntax.Ty} (hf : FrameRep nodes heap frame.val Φ)
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l.val = some m)
    (hT : TyRep ty m.ty) {rv : Usize} {RV : ReqVal}
    (hRV : ReqValRep W.ctx.request.values.val heap rv.val RV) (hcost : RV.cost + 64 ≤ 2 ^ 32)
    {reads : eval.query.table.IdSet} {S0 : Place → Prop} (hS0 : PlacesOf ps reads S0)
    (hroom : 12 * walkG g ((ureadF g)^[RV.cost] (load W heap ps)) + 8 ≤ Usize.max) :
    eval.query.world.World.request_reads W heap { frame := frame, l := l, fb := fb } ty rv reads
      ⦃ UPost' nodes w wid T W heap ps S0 ((ureadF g)^[RV.cost] (load W heap ps))
          (ReqRead w Φ.instance.definition l.val m.ty RV)
          (ReqErr w Φ.instance.definition l.val m.ty RV) ⦄ := by
  have hF := grows_ureadF hg
  have hca := hc.agree
  unfold eval.query.world.World.request_reads
  step with shape_of_member_spec hrep hδ hset hca hH hw hreq hf hD hm hT hRV hcost as ⟨b, hb⟩
  cases b with
  | false =>
    have hns : ¬ Shape w.ctx Φ.instance.definition l.val m.ty RV := fun h => by
      simpa using hb.mpr h
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    refine spec_mono (unit_reads_all_spec E hg hK hH.wfExprs hc hreq hw h hcs
      (alloc.vec.Vec.deref (alloc.vec.Vec.new (Usize × Usize × Usize))) (Fs := [])
      (by simp [alloc.vec.Vec.deref, alloc.vec.Vec.new]) (by simp) hS0
      (by
        have h1 := (grows_walkG hg).1 (iterate_le_iterate hF (Nat.zero_le RV.cost) (load W heap ps))
        simp only [List.length_nil, Function.iterate_zero, id] at h1 ⊢
        omega)) ?_
    rintro q ⟨ps', hS, hl, hcs', hok, herr⟩
    refine ⟨ps', hS, hl.trans (by simpa using iterate_le_iterate hF (Nat.zero_le RV.cost) _), hcs',
      fun h => placesOf_iff (hok h) (fun σ => ?_), fun e he => ?_⟩
    · simp only [List.not_mem_nil, false_and, exists_false, or_false, ReqRead]
      exact ⟨Or.inl, fun h => h.elim id (fun h' => absurd h'.1 hns)⟩
    · obtain ⟨σ, hp, hu, f, hf, -⟩ := herr e he
      cases hf
  | true =>
    have hS := hb.mp rfl
    simp only [↓reduceIte]
    step with named_spec W.ctx hH.wfReq hRV hcost as ⟨fs, _, hsound, hcomp, hlen⟩
    obtain ⟨Fs, hFs⟩ := exists_forall₂_of (P := fun e f => RV.Names f ∧ NamedRep heap e f) hsound
    have hFl : Fs.length ≤ RV.cost := hFs.length_eq ▸ hlen
    have hnm : ∀ f ∈ Fs, RV.Names f := fun f hf => by
      obtain ⟨e, -, he⟩ := forall₂_mem_right hFs hf
      exact he.1
    refine spec_mono (unit_reads_all_spec E hg hK hH.wfExprs hc hreq hw h hcs
      (alloc.vec.Vec.deref fs) (by simpa [alloc.vec.Vec.deref] using hFs.imp fun _ _ h => h.2)
      (fun f hf => ⟨shape_names_no_zero hS (hnm f hf), shape_names_sizeNode hc hS (hnm f hf)⟩) hS0
      (le_trans (by have := (grows_walkG hg).1 (iterate_le_iterate hF hFl (load W heap ps)); omega)
        hroom)) ?_
    rintro q ⟨ps', hSt, hl, hcs', hok, herr⟩
    refine ⟨ps', hSt, hl.trans (iterate_le_iterate hF hFl _), hcs',
      fun h => placesOf_iff (hok h) (fun σ => ?_), fun e he => ?_⟩
    · simp only [ReqRead]
      constructor
      · rintro (h | ⟨f, hf, rs, hrs, hσ⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hS, f, rs, hnm f hf, hrs, hσ⟩
      · rintro (h | ⟨-, f, rs, hn, hrs, hσ⟩)
        · exact Or.inl h
        · obtain ⟨e, he, hef⟩ := hcomp f hn
          obtain ⟨f', hf', -, hef'⟩ := forall₂_mem_left hFs he
          have h1 : f.1 = f'.1 := given_pathRep_functional hef.1 hef'.1
          have h2 : f.2.1 = f'.2.1 := natRep_fun hef.2.1 hef'.2.1
          have h3 : f.2.2.1 = f'.2.2.1 := natRep_fun hef.2.2 hef'.2.2
          obtain ⟨a, b, c, z⟩ := f
          obtain ⟨a', b', c', z'⟩ := f'
          simp only at h1 h2 h3
          subst h1 h2 h3
          exact Or.inr ⟨_, hf', rs, unitReads_pow hrs, hσ⟩
    · obtain ⟨σ, hp, hu, f, hf, hwd⟩ := herr e he
      exact ⟨σ, hp, hu, hS, f, hnm f hf, hwd⟩

/-! ## `fallback_elements` -/

/-- The fallback place, when it has an outcome (`Rep::is_empty` false): the place whose record's
elements and families `fallback_elements` adds. -/
def fbSrc (fbl : Option Place) (R : Place → ARec) : List Place :=
  (fbl.filter fun ρ => (R ρ).rep.isEmptyB = false).toList

/-- **`World::fallback_elements`** at the frame `frame` with the fallback `fb`, standing for the
fallback place `fbl` (none when there is no fallback): its record recalled, and its elements and
families added when it has an outcome. -/
theorem fallback_elements_R {g : Nat → Nat} (hR : RecallFSpec nodes w wid g) (hg : Grows g)
    {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T) {frame : Usize}
    {fb : Option Usize} {fbl : Option Place}
    (hfb : match fb with
      | none => fbl = none
      | some e => ∃ ρ, fbl = some ρ ∧ PlaceRep nodes heap { frame := frame, expr := e } ρ)
    {el : eval.query.world.Elems} {E0 : Thunk → Prop} {F0 : Place → Prop}
    (hE : ThunksOf nodes heap el.elems E0) (hF : PlacesOf ps el.families F0)
    (hroom : 2 * recF g (load W heap ps) + 3 ≤ Usize.max) :
    eval.query.world.World.fallback_elements W heap frame fb el ⦃ ElemsPost nodes w wid T W heap ps
      (recF g (load W heap ps)) (fun _ => fbl.toList) (fbSrc fbl) E0 F0 (fun _ σ => fbl = some σ) ⦄ := by
  have hRf := grows_recF hg
  have hL := hRf.2 (load W heap ps)
  unfold eval.query.world.World.fallback_elements
  cases fb with
  | none =>
    subst hfb
    simp only [spec_ok]
    refine ⟨ps, StpR.refl hw h, hL, id, fun _ => ⟨fun σ hσ => (by cases hσ), ?_, ?_⟩,
      fun e he => (nomatch he)⟩
    · exact thunksOf_iff hE (fun t => by simp [fbSrc])
    · exact placesOf_iff hF (fun σ => by simp [fbSrc])
  | some e =>
    obtain ⟨ρ, rfl, hp⟩ := hfb
    step with hR W heap ps T _ ρ hw h hp (by omega)
      as ⟨r, W2, h2, ps2, hS2, hm2, hl2, hok2, herr2, hfo2, hcs2⟩
    have hc2 : h2.cells.val.length + ps2.length ≤ load W2 h2 ps2 := by unfold load; omega
    cases r with
    | Err e' =>
      obtain ⟨rfl, hu⟩ := herr2 _ rfl
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      refine ⟨ps2, hS2, hl2, hcs2, fun h => (nomatch h), fun e2 he2 => ?_⟩
      injection he2 with he2
      subst he2
      exact ⟨ρ, heapExtends_place hS2.1.ext hp, hu, rfl⟩
    | Ok val =>
      obtain ⟨a2, hra, hF2⟩ := hok2 val rfl
      have hR2 : recOf nodes W2 h2 ps2 ρ = a2 := recOf_eq hS2.1.rep.table.2.1 hF2
      rw [branch_ok', bind_ok]
      have hE2 := thunksOf_mono hS2.1.ext hE
      have hF2' := placesOf_mono hS2.1.pre hF
      step with QuerySearch.rep_isEmptyB_spec hra.1 as ⟨b, hb⟩
      cases b with
      | true =>
        simp only [↓reduceIte, spec_ok]
        have he : (recOf nodes W2 h2 ps2 ρ).rep.isEmptyB = true := by rw [hR2, ← hb]
        refine ⟨ps2, hS2, hl2, hcs2, fun _ => ⟨fun σ hσ => ?_, ?_, ?_⟩, fun e2 he2 => (nomatch he2)⟩
        · simp only [Option.toList_some, List.mem_singleton] at hσ
          subst hσ; exact ⟨a2, hF2⟩
        · exact thunksOf_iff hE2 (fun t => by simp [fbSrc, Option.filter, he])
        · exact placesOf_iff hF2' (fun σ => by simp [fbSrc, Option.filter, he])
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have he : (recOf nodes W2 h2 ps2 ρ).rep.isEmptyB = false := by rw [hR2, ← hb]
        have he' : a2.rep.isEmptyB = false := hR2 ▸ he
        step with elems_add_spec hE2 hF2' hra (by omega) (by omega) as ⟨el2, hE3, hF3⟩
        refine ⟨ps2, hS2, hl2, hcs2, fun _ => ⟨fun σ hσ => ?_, ?_, ?_⟩, fun e2 he2 => (nomatch he2)⟩
        · simp only [Option.toList_some, List.mem_singleton] at hσ
          subst hσ; exact ⟨a2, hF2⟩
        · exact thunksOf_iff hE3 (fun t => by simp [fbSrc, Option.filter, he', hR2])
        · exact placesOf_iff hF3 (fun σ => by simp [fbSrc, Option.filter, he', hR2])

/-! ## `given_reads` -/

/-- What `given_reads` gives at the `given` `l` of a frame of the definition `d`, of the type `Tm`,
with the request value `y` (none when the request supplies none) and the fallback place `fbl`
(none when there is no fallback): on `Ok`, the reads of `y` added (`ReqRead`); when `y` is none,
the fallback place finished and the elements and families of its record added when it has an
outcome (`fbSrc`); on `Err`, a place not finished: the fallback place, or a place on the walk to a
unit that `y` names (`ReqErr`). `R` is the map of the records of the world after it. -/
def GReadsPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (B : Nat)
    (d l : Nat) (Tm : Ty) (y : Option ReqVal) (fbl : Option Place) (S0 : Place → Prop)
    (E0 : Thunk → Prop) (F0 : Place → Prop)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.table.IdSet × eval.query.world.Elems) : Prop :=
  ∃ ps', StpR nodes w wid T W0 heap0 ps0 q.2.1 q.2.2.1 ps' ∧ load q.2.1 q.2.2.1 ps' ≤ B ∧
    CellsSmall q.2.2.1 ∧
    (q.1 = .Ok () →
      PlacesOf ps' q.2.2.2.1 (fun σ => S0 σ ∨ ∃ RV, y = some RV ∧ ReqRead w d l Tm RV σ) ∧
      (y = none → ∀ σ, fbl = some σ → ∃ a, FinRec nodes q.2.1 q.2.2.1 ps' σ a) ∧
      ThunksOf nodes q.2.2.1 q.2.2.2.2.elems (fun t => E0 t ∨
        (y = none ∧ ∃ ρ ∈ fbSrc fbl (recOf nodes q.2.1 q.2.2.1 ps'),
          t ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).elems)) ∧
      PlacesOf ps' q.2.2.2.2.families (fun σ => F0 σ ∨
        (y = none ∧ ∃ ρ ∈ fbSrc fbl (recOf nodes q.2.1 q.2.2.1 ps'),
          σ ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).families))) ∧
    (∀ e, q.1 = .Err e → ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧
      ((y = none ∧ fbl = some σ) ∨ ∃ RV, y = some RV ∧ ReqErr w d l Tm RV σ))

/-- **`World::given_reads`** at the `given` `l` of the frame `frame` (`Φ`) whose member is `m`, with
the id `supplied` of the request value `y` (as `Request::lookup` gives it) and the fallback `fb`
standing for `fbl`. The bound `B` is at least that of the branch taken, and the room is that of
the branch taken. -/
theorem given_reads_spec {A : Annotations} {L : Limits} (E : Demand.Env w A L)
    (hrep : w.ctx.Representable) (hδ : w.ctx.δ = δRust) (hset : Setup w.ctx w.ctx.ann L)
    {g : Nat → Nat} (hg : Grows g) (hK : KidsSpec nodes g) (hR : RecallFSpec nodes w wid g)
    {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hc : WCtx nodes W.ctx w) (hH : WHeap nodes W.ctx heap w)
    (hreq : RequestRep heap W.ctx.request w.ctx.req) (hw : WfHeap nodes heap)
    (h : WorldRep nodes heap W w wid ps T) (hcs : CellsSmall heap)
    {frame l : Usize} {fb : Option Usize} {fbl : Option Place} {Φ : Frame} {D : Definition}
    {m : MemberDecl} {ty : ir.syntax.Ty} (hf : FrameRep nodes heap frame.val Φ)
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l.val = some m)
    (hT : TyRep ty m.ty)
    (hfb : match fb with
      | none => fbl = none
      | some e => ∃ ρ, fbl = some ρ ∧ PlaceRep nodes heap { frame := frame, expr := e } ρ)
    {supplied : Option Usize} {y : Option ReqVal}
    (hsup : (supplied = none ∧ y = none) ∨ ∃ (v : Usize) (x : ReqVal), supplied = some v ∧
      ReqValRep W.ctx.request.values.val heap v.val x ∧ y = some x)
    (hcost : ∀ RV, y = some RV → RV.cost + 64 ≤ 2 ^ 32)
    {reads : eval.query.table.IdSet} {S0 : Place → Prop} (hS0 : PlacesOf ps reads S0)
    {el : eval.query.world.Elems} {E0 : Thunk → Prop} {F0 : Place → Prop}
    (hE : ThunksOf nodes heap el.elems E0) (hF : PlacesOf ps el.families F0) {B : Nat}
    (hBF : y = none → recF g (load W heap ps) ≤ B)
    (hBR : ∀ RV, y = some RV → (ureadF g)^[RV.cost] (load W heap ps) ≤ B)
    (hroomF : y = none → 2 * recF g (load W heap ps) + 3 ≤ Usize.max)
    (hroomR : ∀ RV, y = some RV →
      12 * walkG g ((ureadF g)^[RV.cost] (load W heap ps)) + 8 ≤ Usize.max) :
    eval.query.world.World.given_reads W heap { frame := frame, l := l, fb := fb } ty supplied
      reads el ⦃ GReadsPost nodes w wid T W heap ps B Φ.instance.definition l.val m.ty y fbl S0 E0
        F0 ⦄ := by
  unfold eval.query.world.World.given_reads
  rcases hsup with ⟨rfl, rfl⟩ | ⟨v, RV, rfl, hRV, rfl⟩
  · dsimp only
    refine spec_bind (fallback_elements_R hR hg hw h hfb hE hF (hroomF rfl)) ?_
    rintro ⟨r, W1, heap1, el1⟩ ⟨ps1, hS1, hl1, hsm1, hok1, herr1⟩
    dsimp only at hS1 hl1 hsm1 hok1 herr1 ⊢
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨ps1, hS1, hl1.trans (hBF rfl), hsm1 hcs, fun hO => ?_, fun e he => ?_⟩
    · obtain ⟨hfin, hE1, hF1⟩ := hok1 hO
      refine ⟨placesOf_iff (placesOf_mono hS1.1.pre hS0) (fun σ => by simp), fun _ σ hσ => ?_,
        thunksOf_iff hE1 (fun t => by simp), placesOf_iff hF1 (fun σ => by simp)⟩
      exact hfin σ (by simp [hσ])
    · obtain ⟨σ, hp, hu, hσ⟩ := herr1 e he
      exact ⟨σ, hp, hu, Or.inl ⟨rfl, hσ⟩⟩
  · dsimp only
    refine spec_bind (request_reads_spec E hrep hδ hset hg hK hc hH hreq hw h hcs (fb := fb) hf hD hm
      hT hRV (hcost RV rfl) hS0 (hroomR RV rfl)) ?_
    rintro ⟨r, W1, heap1, reads1⟩ ⟨ps1, hS1, hl1, hcs1, hok1, herr1⟩
    dsimp only at hS1 hl1 hcs1 hok1 herr1 ⊢
    show (ok _ : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨ps1, hS1, hl1.trans (hBR RV rfl), hcs1, fun hO => ?_, fun e he => ?_⟩
    · refine ⟨placesOf_iff (hok1 hO) (fun σ => by simp), fun h => (nomatch h),
        thunksOf_iff (thunksOf_mono hS1.1.ext hE) (fun t => by simp),
        placesOf_iff (placesOf_mono hS1.1.pre hF) (fun σ => by simp)⟩
    · obtain ⟨σ, hp, hu, hσ⟩ := herr1 e he
      exact ⟨σ, hp, hu, Or.inr ⟨RV, rfl, hσ⟩⟩

end Lemma.Link.QueryWorld
