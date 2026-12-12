module
public import Proofs.Query.RustWorldRulesComputeUses
public import Proofs.Query.RustWorldRulesComputeRun
public import Proofs.Query.RustWorldRulesHyp
public import Proofs.Query.RustWorldEnsure8

/-! Part C9b of goal 5, run 16: **`World::compute` has its `ComputeSpec`** (`computeSpec_R`). The
record that `compute_R` returns is exact (`aRecord_rep` with `Record.Hyp`, its `Uses` from
`uses_of`); the world parts of the post come from `AStp`; the bound is `compRoom` of the places of a
finite set `D` that holds every place that a place of `P` demands (`F := D`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family

/-! ## Lists of a set of ids -/

/-- A list of ids, each of which stands for exactly one thing, stands for a list of those things. -/
theorem rel_list {α β : Type} {Rl : α → β → Prop} (hfun : ∀ i a b, Rl i a → Rl i b → a = b) :
    ∀ (ts : List α), (∀ i ∈ ts, ∃ t, Rl i t) →
      ∃ xs, List.Forall₂ Rl ts xs ∧ ∀ t, t ∈ xs ↔ ∃ i ∈ ts, Rl i t
  | [], _ => ⟨[], .nil, by simp⟩
  | i :: ts, hex => by
    obtain ⟨t0, h0⟩ := hex i List.mem_cons_self
    obtain ⟨xs, hxs, hm⟩ := rel_list hfun ts (fun j hj => hex j (List.mem_cons_of_mem _ hj))
    refine ⟨t0 :: xs, .cons h0 hxs, fun t => ?_⟩
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (rfl | h)
      · exact Or.inl h0
      · exact Or.inr ((hm t).mp h)
    · rintro (h | h)
      · exact Or.inl (hfun _ _ _ h h0)
      · exact Or.inr ((hm t).mpr h)

theorem thunksOf_list {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {s : eval.query.table.IdSet} {E : Thunk → Prop} (h : ThunksOf nodes heap s E) :
    ∃ xs, (∃ ts, IdSetRep s ts ∧ List.Forall₂ (fun i t => ThunkRep nodes heap i t) ts xs) ∧
      ∀ t, t ∈ xs ↔ E t := by
  obtain ⟨ts, hs, hex, hE⟩ := h
  obtain ⟨xs, hxs, hm⟩ := rel_list (fun i a b ha hb => thunkRep_fun' i a b ha hb) ts hex
  exact ⟨xs, ⟨ts, hs, hxs⟩, fun t => (hm t).trans (hE t).symm⟩

theorem placesOf_list {ps : List Place} {s : eval.query.table.IdSet} {S : Place → Prop}
    (h : PlacesOf ps s S) :
    ∃ xs, (∃ ys, IdSetRep s ys ∧ List.Forall₂ (fun i π => ps[i]? = some π) ys xs) ∧
      ∀ σ, σ ∈ xs ↔ S σ := by
  obtain ⟨ys, hs, hl, hS⟩ := h
  obtain ⟨xs, hxs, hm⟩ := rel_list (Rl := fun i π => ps[i]? = some π)
    (fun i a b ha hb => placeAt_fun i a b ha hb) ys
    (fun i hi => ⟨ps[i]'(hl i hi), List.getElem?_eq_getElem (hl i hi)⟩)
  exact ⟨xs, ⟨ys, hs, hxs⟩, fun σ => (hm σ).trans (hS σ).symm⟩

/-! ## The record -/

variable {nodes : List ir.program.Node} {w : World} {wid : Bool}

/-- **The families of the record that `compute` builds at the size of a unit are the place
alone** (the Rust: `flows` is false at a `sizeOf`, no rule of the elements adds a source there, and
`families.insert(id(pi))` when the rep is `Top`). -/
theorem aCompute_families_sizeOf (w : World) (st : ARep) (sr ur : List Place) (R : Place → ARec)
    (Φ : Frame) (m u : Nat) :
    ∀ σ ∈ (aCompute w st sr ur R ⟨Φ, .sizeOf m u⟩).families, σ = ⟨Φ, .sizeOf m u⟩ := by
  intro σ hσ
  simp [aCompute, srcs, fallbackSrc, passSrc, memberSrc, pickedSrc, pickReads,
    Expr.picksFrom?, endSrc, foundSrc] at hσ
  rcases hσ with ⟨_, _, h, _⟩ | ⟨_, _, h⟩
  · simp [Place.Flows] at h
  · exact h

/-- **The record of `CompOk` stands for an exact record of `π`**, in a world of the model whose
families are unobserved (`FamilyUnobserved`, `FamWorld`), at a good place, with the rows pinned. -/
theorem compOk_record {A : Annotations} {L : Limits} (hFU : FamilyUnobserved w A)
    (FW : FamWorld w A L) (hrows : RowsPinned w) {T : List Key} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (h : WorldRep nodes heap W w wid ps T) {π : Place}
    (hgood : GoodP w A π) {C : ARep} {rds : List Place} (hsets : QueryAStep.AStepSets w π C rds)
    {rc : eval.query.table.Record} (hok : CompOk nodes w π W heap ps C rds rc) :
    ∃ a, RecordRep nodes heap ps rc a ∧ ARec.Rep w π a ∧
      ∀ σ ∈ a.families, σ ∈ (aCompute w C rds (urOf w π ps) (recOf nodes W heap ps) π).families := by
  obtain ⟨⟨C', hRR, hSame⟩, hTh, hFam, hRd, hgl, hfin, hKx, hsup⟩ := hok
  set R := recOf nodes W heap ps with hR
  obtain ⟨S, hst, hS1, hS2, hall, hsr⟩ := stepHyp_of_sets hFU hsets
  have hur : ∀ ρ, ρ ∈ urOf w π ps ↔ SupRead w π ρ := fun ρ => by
    simp only [urOf, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsup ρ h, h⟩⟩
  have H : Hyp w A L S C rds (urOf w π ps) R π :=
    ⟨FW, hgood, hrows, hst, hS1, hS2, hall, hsr, hur, uses_of FW h hall hur hfin hKx⟩
  have hA := aRecord_rep H
  obtain ⟨xe, ⟨te, hte, hxe⟩, he⟩ := thunksOf_list hTh
  obtain ⟨xf, ⟨tf, htf, hxf⟩, hf⟩ := placesOf_list hFam
  obtain ⟨xr, ⟨tr, htr, hxr⟩, hr⟩ := placesOf_list hRd
  refine ⟨⟨C', xe, xf, xr, rc.global⟩, ⟨hRR, ⟨te, hte, hxe⟩, ⟨tf, htf, hxf⟩, ⟨tr, htr, hxr⟩, rfl⟩,
    ARec.Rep.of_same ⟨hSame, he, hf, hr, ?_⟩ hA, fun σ hσ => (hf σ).mp hσ⟩
  simp only [aCompute]
  exact hgl

/-- **The record of `CompOk` at the size of a unit has the place alone as family** (`SizeFams` of
LC's RoomCountSupRecs, for a record that `compute` builds). -/
theorem compOk_sizeFams {A : Annotations} {L : Limits} (hFU : FamilyUnobserved w A)
    (FW : FamWorld w A L) (hrows : RowsPinned w) {T : List Key} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (h : WorldRep nodes heap W w wid ps T) {π : Place}
    (hgood : GoodP w A π) {C : ARep} {rds : List Place} (hsets : QueryAStep.AStepSets w π C rds)
    {rc : eval.query.table.Record} (hok : CompOk nodes w π W heap ps C rds rc) :
    ∃ a, RecordRep nodes heap ps rc a ∧ ARec.Rep w π a ∧
      ∀ (Φ : Frame) (m u : Nat), π = ⟨Φ, .sizeOf m u⟩ → ∀ σ ∈ a.families, σ = π := by
  obtain ⟨a, hra, har, hfa⟩ := compOk_record hFU FW hrows h hgood hsets hok
  refine ⟨a, hra, har, fun Φ m u hπ σ hσ => ?_⟩
  subst hπ
  exact aCompute_families_sizeOf w C rds _ _ Φ m u σ (hfa σ hσ)

/-- **The families of a record come from its element sources** (rd-run-12, for lcn-run-1's `mat`):
each is the place itself or a family of the record, in `R`, of one of the element sources of the
place (`srcs`: the fallback, the places read it flows from, the members, the picked elements, the
head and tail, the found elements), the reads being those of the record. `SizeFams` is the case of a
`sizeOf` place, which has no element source. -/
def FamSrc (w : World) (R : Place → ARec) (π : Place) (a : ARec) : Prop :=
  ∀ σ ∈ a.families, σ = π ∨ ∃ ρ ∈ srcs w R π a.reads, σ ∈ (R ρ).families

/-- The element sources read the reads by membership only. -/
theorem mem_srcs_congr (w : World) (R : Place → ARec) (π : Place) {rd rd' : List Place}
    (h : ∀ ρ, ρ ∈ rd ↔ ρ ∈ rd') (ρ : Place) : ρ ∈ srcs w R π rd ↔ ρ ∈ srcs w R π rd' := by
  simp only [srcs, passSrc, memberSrc, List.mem_append, List.mem_filter, decide_eq_true_eq, h]

/-- **The record of `CompOk` has its families from its element sources** (`FamSrc`), in the
records of the world it was computed in. -/
theorem compOk_famSrc {A : Annotations} {L : Limits} (hFU : FamilyUnobserved w A)
    (FW : FamWorld w A L) (hrows : RowsPinned w) {T : List Key} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (h : WorldRep nodes heap W w wid ps T) {π : Place}
    (hgood : GoodP w A π) {C : ARep} {rds : List Place} (hsets : QueryAStep.AStepSets w π C rds)
    {rc : eval.query.table.Record} (hok : CompOk nodes w π W heap ps C rds rc) :
    ∃ a, RecordRep nodes heap ps rc a ∧ ARec.Rep w π a ∧ FamSrc w (recOf nodes W heap ps) π a := by
  obtain ⟨⟨C', hRR, hSame⟩, hTh, hFam, hRd, hgl, hfin, hKx, hsup⟩ := hok
  set R := recOf nodes W heap ps with hR
  obtain ⟨S, hst, hS1, hS2, hall, hsr⟩ := stepHyp_of_sets hFU hsets
  have hur : ∀ ρ, ρ ∈ urOf w π ps ↔ SupRead w π ρ := fun ρ => by
    simp only [urOf, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsup ρ h, h⟩⟩
  have H : Hyp w A L S C rds (urOf w π ps) R π :=
    ⟨FW, hgood, hrows, hst, hS1, hS2, hall, hsr, hur, uses_of FW h hall hur hfin hKx⟩
  have hA := aRecord_rep H
  obtain ⟨xe, ⟨te, hte, hxe⟩, he⟩ := thunksOf_list hTh
  obtain ⟨xf, ⟨tf, htf, hxf⟩, hf⟩ := placesOf_list hFam
  obtain ⟨xr, ⟨tr, htr, hxr⟩, hr⟩ := placesOf_list hRd
  refine ⟨⟨C', xe, xf, xr, rc.global⟩, ⟨hRR, ⟨te, hte, hxe⟩, ⟨tf, htf, hxf⟩, ⟨tr, htr, hxr⟩, rfl⟩,
    ARec.Rep.of_same ⟨hSame, he, hf, hr, ?_⟩ hA, fun σ hσ => ?_⟩
  · simp only [aCompute]
    exact hgl
  · have h1 := (hf σ).mp hσ
    simp only [aCompute, List.mem_append, List.mem_flatMap] at h1
    rcases h1 with ⟨ρ, hρ, hσρ⟩ | h1
    · exact Or.inr ⟨ρ, (mem_srcs_congr w R π (fun x => (hr x).symm) ρ).mp hρ, hσρ⟩
    · split at h1
      · exact Or.inl (List.mem_singleton.mp h1)
      · cases h1

/-! ## `ComputeSpec` -/

/-- **Premise (the context): the values of the request come after their parts**, the part of
`WfRequest` that does not depend on the heap. -/
def ReqOrdered (ctx : eval.context.Ctx) : Prop :=
  ∀ i v, ctx.request.values.val[i]? = some v → ∀ j ∈ reqValParts v, j < i

theorem reqValRep_lt {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {i : Nat}
    {x : Ir.ReqVal} (h : ReqValRep vals heap i x) : i < vals.length := by
  cases h <;> exact (List.getElem?_eq_some_iff.mp ‹_›).1

theorem wfRequest_of {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {f : Key → Option Ir.ReqVal}
    (ho : ReqOrdered ctx) (hr : RequestRep heap ctx.request f) : WfRequest heap ctx.request :=
  ⟨ho, fun e he => by
    obtain ⟨k, x, hp, hv⟩ := hr.1 e he
    exact ⟨Lemma.Link.Lists.path_lt hp, reqValRep_lt hv⟩⟩

/-- The index of a place of a table with no two equal places. -/
theorem idx_of_prefix {ps ps' : List Place} (hp : ps <+: ps') (hnd : ps'.Nodup) {π : Place}
    (hπ : π ∈ ps) {id : Nat} (hid : ps'[id]? = some π) : ps[id]? = some π := by
  obtain ⟨i0, hi0, he⟩ := List.mem_iff_getElem.mp hπ
  have h0 : ps[i0]? = some π := by rw [List.getElem?_eq_getElem hi0, he]
  have h0' : ps'[i0]? = some π := by
    rw [List.prefix_iff_getElem?.mp hp i0 hi0, ← List.getElem?_eq_getElem hi0, h0]
  rw [idx_eq hnd h0' hid] at h0
  exact h0

open Lemma.Ir.OutcomeReach in
/-- **`World::compute` meets `ComputeSpec`** with the bound `compRoom` of the places of `D`, for the
places of `P` that are their own canonical places: reached, good, and every place they demand in
`D`. The premises are world facts
(`Demand.Env`, `QWorld`, the families unobserved (`FamilyUnobserved`, `FamWorld`), the rows pinned,
`Setup`, the context representable with `δRust`), facts of the context (`WCtx`, the annotations,
the program and the request well formed, the nodes), and the specs of the parts that `compute` runs
(`KidsSpec`, `RecallFSpec`, `AbstractStepSpec`, the cost of the request values
`Kq`, the keys `KeyFit Kk`). -/
theorem computeSpec_R {A : Annotations} {L : Limits} (E : Demand.Env w A L)
    (hQW : QueryAStep.QWorld w A) (hFU : FamilyUnobserved w A) (FW : FamWorld w A L)
    (hrows : RowsPinned w) (hrep : w.ctx.Representable) (hδ : w.ctx.δ = δRust)
    (hset : Setup w.ctx w.ctx.ann L) {g ga : Nat → Nat} (hg : Grows g) (hga : Grows ga)
    (hK : KidsSpec nodes g) (hR : RecallFSpec nodes w wid g) {Kq Kk : Nat}
    (hKc : ∀ k rv, w.ctx.req k = some rv → rv.cost ≤ Kq) (hKF : KeyFit w A Kk)
    {ctx : eval.context.Ctx} (hAS : AbstractStepSpec nodes ctx w A ga)
    (hc : WCtx nodes ctx w) (hann : AnnRep ctx.annotations w.ctx.prog w.ctx.ann)
    (hwp : WfProgram ctx.program) (hwa : WfAnnotations ctx.annotations)
    (hN : nodes = ctx.program.exprs.nodes.val) (hord : ReqOrdered ctx) (ho : OpenOf w wid)
    {G : List Key → Prop} {P : List Key → Place → Prop} {D : Finset Place}
    (hP : ∀ T π, G T → P T π → Done w T π π →
      Reached w A π ∧ GoodP w A π ∧ ∀ σ, Demands w π σ → σ ∈ D) :
    ComputeSpec nodes ctx w A wid (compRoom g ga Kq Kk D.card) G P := by
  intro W heap ps T p π hctx hreq hw hcs h hG hp hπ hd hPπ hwait hwant hwt hask hroom
  obtain ⟨hreach, hgood, hF⟩ := hP T π hG hPπ hd
  subst hctx
  have hH : WHeap nodes W.ctx heap w := ⟨hann, hwp, hwa, wfRequest_of hord hreq, hN⟩
  have hroom' : compRoom g ga Kq Kk D.card (load W heap ps) ≤ Usize.max := by omega
  refine spec_mono (compute_R E hQW hFU hrep hδ hset hg hga hK hR hKc hKF hAS hc hH hreq ho hw
    h hcs hp hπ hwt hask hreach hwant hF hroom') ?_
  rintro ⟨r, W', heap'⟩ ⟨id, ps', hid, hA, hcs', hl, hm⟩
  dsimp only at hA hcs' hl hm ⊢
  have hnd : ps'.Nodup := hA.rep.table.2.1
  have hrep' : WorldRep nodes heap' W' w wid ps' T := worldRep_wanted hA.rep W'.wanted
  have hBle : compB g ga Kq Kk D.card (load W heap ps) ≤
      compRoom g ga Kq Kk D.card (load W heap ps) := by
    have := (grows_walkG hg).2 (compB g ga Kq Kk D.card (load W heap ps))
    unfold compRoom; omega
  have hidx : ∀ i : Nat, ps'[i]? = some π → i = id := fun i hi => idx_eq hnd hi hid
  have hre : W'.reached = W.reached := hA.reached
  refine ⟨hA.ext, hA.wf, hcs', hA.ctx, hA.keeps, hA.recs, fun i v hi hv => hA.asked i v
    (fun he => hi (by subst he; exact idx_of_prefix hA.pre hnd hπ hid)) hv, ps', T, hA.pre,
    List.prefix_refl T, hG, hrep', le_trans hl hBle, by rw [hre]; omega, ?_⟩
  cases r with
  | Ok rc =>
    obtain ⟨hwq, -, C, rds, hsets, hok⟩ := hm
    obtain ⟨a, hra, har, -⟩ := compOk_record hFU FW hrows hrep' hgood hsets hok
    exact ⟨hwq, a, hra, har⟩
  | Err x =>
    obtain ⟨hσ, hy, hlen, hfo⟩ := hm
    refine ⟨hσ.choose, hσ.choose_spec.1, hσ.choose_spec.2.1, hσ.choose_spec.2.2,
      le_trans hlen hBle, fun y hy' => Or.inr (hy y hy'), fun i v hi hv => ?_⟩
    rw [hidx i hi] at hv
    exact hfo v hv

/-- `compRoom` grows with the load. -/
theorem compRoom_mono {g ga : Nat → Nat} (hg : Grows g) (hga : Grows ga) (Kq Kk Fc : Nat) :
    Monotone (compRoom g ga Kq Kk Fc) := fun a b hab => by
  have h1 := (grows_compB hg hga Kq Kk Fc).1 hab
  have h2 := (grows_walkG hg).1 h1
  unfold compRoom; omega

open Lemma.Ir.OutcomeReach in
/-- **`ComputeStep`** with the bound `compRoom` of the places of `D` at every rank: `compute` of a
canonical place of a place asked for (`ComputeAt`), whose demands are in `D` (`demands_mem_D`), and
which is reached and good (`hRG`). The premises are those of `computeSpec_R`; the `ensure` of the
lower ranks is not used (`compute` reaches it through `RecallFSpec`). -/
theorem computeStep_R {A : Annotations} {L : Limits} (E : Demand.Env w A L)
    (hQW : QueryAStep.QWorld w A) (hFU : FamilyUnobserved w A) (FW : FamWorld w A L)
    (hrows : RowsPinned w) (hrep : w.ctx.Representable) (hδ : w.ctx.δ = δRust)
    (hset : Setup w.ctx w.ctx.ann L) {g ga : Nat → Nat} (hg : Grows g) (hga : Grows ga)
    (hK : KidsSpec nodes g) (hR : RecallFSpec nodes w wid g) {Kq Kk : Nat}
    (hKc : ∀ k rv, w.ctx.req k = some rv → rv.cost ≤ Kq) (hKF : KeyFit w A Kk)
    {ctx : eval.context.Ctx} (hAS : AbstractStepSpec nodes ctx w A ga)
    (hc : WCtx nodes ctx w) (hann : AnnRep ctx.annotations w.ctx.prog w.ctx.ann)
    (hwp : WfProgram ctx.program) (hwa : WfAnnotations ctx.annotations)
    (hN : nodes = ctx.program.exprs.nodes.val) (hord : ReqOrdered ctx) (ho : OpenOf w wid)
    {G : List Key → Prop} {Ask : List Key → Place → Prop} {D : Finset Place}
    (hA : AskOk w A wid G Ask D)
    (hRc : ∀ T a c, G T → Ask T a → Done w T a c → Reached w A c ∧ GoodP w A c) :
    ComputeStep nodes ctx w A wid G Ask D (fun _ => compRoom g ga Kq Kk D.card) :=
  fun _ _ _ _ _ => computeSpec_R E hQW hFU FW hrows hrep hδ hset hg hga hK hR hKc hKF hAS hc
    hann hwp hwa hN hord ho fun T σ hG ⟨_, ρ, hρ, hd⟩ hdd =>
      ⟨(hRc T ρ σ hG hρ hd).1, (hRc T ρ σ hG hρ hd).2, fun _ hτ => demands_mem_D hA hG hρ hd hdd hτ⟩

end Lemma.Link.QueryWorld
