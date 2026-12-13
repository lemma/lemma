module
public import Proofs.Query.SupplySpace
public import Proofs.Query.RoomLedgerWalkGlobMembers
public import Proofs.Query.RoomLedgerWalkGlobCover

/-! The room of the walks, route B, layer 5 (rw-run-4, job 2): **`World::global_children` in the
ledger** (`global_children_L`, the port of `global_children_spec`).

`zero_to_one` interns the prefixes of the key of the instance with its positions `0` made `1`
(`zero_to_one_W`), `own_sizes` its size places, `global_apps` the instances at its applications,
`global_member_rows` the rows of its lists. The world keeps its ledger (`WS`) in place of the bound
of the load, and the children are at most `appsOf + rowLists * (N + 1)` of its definition. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld


open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomLedger Lemma.Ir.Room Lemma.Link.RoomCount

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : WalkBudget}
  {heapB : eval.heap.Heap} {w : World} {wid : Bool} {T : List Key} {rs : Runs}

/-- **What the ledger needs of the key `k` with its positions `0` made `1`** (`zero_to_one`): its
prefixes are objects of the universe or charged against the table. -/
def ZCover (U : Univ) (T : List Key) (k : Key) : Prop :=
  ∀ k', k' <+: Demand.zeroToOne k → k' ≠ [] → SObj.key k' ∈ U.obj ∨ SObj.key k' ∈ U.robj T

/-- **`zero_to_one` in the walk**: the prefixes of the key, objects of the universe or charged
against the table. -/
theorem zero_to_one_W {Dr : Place → Nat} (hf : UnivFits P A N U Dr heapB)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap) (h : WalkState nodes P A N U heapB w wid T rs W heap ps)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) (path : Usize) {k : Key} (hp : PathRep heap path.val k)
    (hU : ZCover U T k) :
    eval.query.canon.zero_to_one heap path ⦃ r => PathRep r.2 r.1.val (Demand.zeroToOne k) ∧
      WS nodes P A N U heapB w wid T rs W heap ps W r.2 ps ⦄ := by
  have hL := wl_cells_places hf h hw
  have hkl : k.length < heap.cells.val.length :=
    lt_of_le_of_lt (pathRep_length_le hw hp) hp.lt
  have hroom' : heap.cells.val.length + k.length < Usize.max := by omega
  refine spec_mono (spec_and (zero_to_one_new_spec heap hw path k hp hroom')
    (zero_to_one_small_spec heap hw path k hp hroom')) ?_
  rintro ⟨p, heap'⟩ ⟨⟨he, hw', hp', -, -, hn⟩, -, -, -, -, hsm⟩
  rw [map_zeroToOne] at hp' hn
  obtain ⟨⟨ob, h⟩,fund⟩ := h
  obtain ⟨ks, -, hl'⟩ := ledger_newPrefixesR h.ledger hw' he hn (fun k' hk' hno => by
    by_cases h0 : k' = []
    · subst h0
      exact absurd (PathRep.nil hw.1) (hno 0)
    · exact hU k' hk' h0)
  exact ⟨hp', ⟨⟨he, hw', rfl, keepsR_refl W, rfl, rfl, List.prefix_refl _,
    worldRep_mono he h.rep⟩, fun _ h => Or.inl h, fun _ _ h => h,
    ⟨⟨_, worldLedger_heap h he hl'⟩,fund⟩, hsm hcs, .refl, .refl ..⟩⟩

def ChildStart (W : eval.query.world.World) (h : eval.heap.Heap) (i d : Usize)
    (h1 : eval.heap.Heap) (site : Option Usize) : Prop :=
  ∃ path one, eval.cells.instance_definition h i = ok d ∧ eval.cells.instance_path h i = ok path ∧
    Normalized h path one h1 ∧ W.ctx.site h1 one = ok site

/-- The application vector is still live during the row pass. Preserve both
allocations even when a child demand aborts the caller before push_reached. -/
def ChildParts (ps : List Place) (budget : Nat) (W : eval.query.world.World) (h : eval.heap.Heap)
    (i : Usize) (units : Slice (Usize × Usize × Usize)) (leads : Slice Bool)
    (initial : eval.query.table.IdSet)
    (q : core.result.Result (alloc.vec.Vec eval.query.world.Reached) eval.outcome.Place ×
      eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet) : Prop :=
  ∃ h1 site V h2 sizes d empty status X h3 apps,
    ChildStart W h i d h1 site ∧ W.own_sizes h1 i site units initial = ok (V,h2,sizes) ∧
    h2.cells.val.length ≤ 2^55 ∧
    eval.query.table.IdSet.new = ok empty ∧
    V.global_apps h2 d ⟨i,empty⟩ leads (alloc.vec.Vec.new _) = ok (status,X,h3,apps) ∧
    (∃ n, n ≤ budget ∧ AppHistory V h2 d ⟨i,empty⟩ leads n (status,X,h3,apps)) ∧
    ReadsOk ps sizes ∧ ReadsAll ps apps.val ∧ ReadsOk ps q.2.2.2 ∧
    match status with
    | .Err e => apps.val.length ≤ budget ∧ q = (.Err e,X,h3,sizes)
    | .Ok _ => ∃ atSite res, ∃ rows : alloc.vec.Vec eval.query.world.Reached,
        atSite = site.isSome ∧ X.global_member_rows h3 i d atSite leads sizes = ok (res,q.2.1,q.2.2.1,q.2.2.2) ∧
        (∃ n, n ≤ budget ∧ ∃ count, eval.query.world.member_count X.ctx d = ok count ∧
          MemberHistory X h3 i atSite leads sizes count n (res,q.2.1,q.2.2.1,q.2.2.2)) ∧
        apps.val.length + rows.val.length ≤ budget ∧ ReadsAll ps rows.val ∧
        match res with
        | .Err e => q.1 = .Err e ∧ RowStop X h3 i d atSite leads sizes ps q rows
        | .Ok v => rows = v ∧ ∃ all, eval.query.world.push_reached apps v.deref = ok all ∧ q.1 = .Ok all

/-- **What `global_children` gives in the ledger** at a canonical instance `I` of the definition
`D` (the post of `global_children_spec` with `WS` for the load, and the children at most
`appsOf + rowLists * (Nr + 1)` of its definition). -/
def GChildrenPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat)
    (U : WalkBudget) (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (A' : Annotations) (Nr : Nat) (leads : List Bool) (units : List (Usize × Usize × Usize))
    (D : Definition) (I : Instance) (NE : Nat) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (mine : eval.query.table.IdSet)
    (q : core.result.Result (alloc.vec.Vec eval.query.world.Reached) eval.outcome.Place ×
      eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet) : Prop :=
  ∃ ps', WS nodes P A N U heapB w wid T rs W heap ps q.2.1 q.2.2.1 ps' ∧
    (∀ out, q.1 = .Ok out →
      out.val.length ≤ appsOf w.ctx.prog A' I.definition +
        rowLists w.ctx.prog I.definition * (Nr + 1) ∧
      ReadsAll ps' out.val ∧ (∀ y ∈ out.val, ReadsFin q.2.1 y.reads) ∧
      (∀ y ∈ out.val, GChild nodes w leads
        (w.ctx.evidence.site (Demand.zeroToOne I.path)).isSome D I q.2.2.1 ps' y) ∧
      (∀ k e, k < NE →
        W.ctx.tables.application_of.entries.val[k]? = some e → e.key.1.val = I.definition →
        AppliesLead w leads I.definition e.key.2.1.val → ∀ J, AppOf w I e.key.2.1.val J →
          ∃ y ∈ out.val, InstanceRep nodes q.2.2.1 y.«instance».val J) ∧
      (∀ mm J ρ, GMemAt leads (w.ctx.evidence.site (Demand.zeroToOne I.path)).isSome D
        D.members.length mm → RowRd w I mm.label none (fun _ => False) J ρ →
        ∃ y ∈ out.val, InstanceRep nodes q.2.2.1 y.«instance».val J ∧ Holds ps' y.reads ρ) ∧
      (∀ mm J, GMemAt leads (w.ctx.evidence.site (Demand.zeroToOne I.path)).isSome D
        D.members.length mm → RowOf w I mm.label none J →
        ∃ y ∈ out.val, InstanceRep nodes q.2.2.1 y.«instance».val J) ∧
      ReadsOk ps' q.2.2.2 ∧ ∀ ρ, Holds ps' q.2.2.2 ρ ↔ Holds ps mine ρ ∨
        (∃ sd : Usize, w.ctx.evidence.site (Demand.zeroToOne I.path) = some sd.val ∧
          SiteSize I sd units ρ) ∨
        ∃ mm, GMemAt leads (w.ctx.evidence.site (Demand.zeroToOne I.path)).isSome D
          D.members.length mm ∧ ∃ m, D.member mm.label = some m ∧ w.RowsRead I mm.label m ∧
          ρ = ⟨I.frame mm.label, m.expr⟩) ∧
    (∀ e, q.1 = .Err e →
      (∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ (∃ n, AppliesLead w leads I.definition n ∧
        AppPlace w I n σ) ∧ Unfin q.2.1 ps' σ) ∨
      MRErr nodes w leads (w.ctx.evidence.site (Demand.zeroToOne I.path)).isSome D I q.2.1
        q.2.2.1 ps' e)

/-- **`World::global_children` in the ledger** of a canonical instance `i` (`I`, a walked instance
of the definition `D`): its children at its applications that lead to a unit and at the rows of its
members walked, each reading finished places, and all of them, at most
`appsOf + rowLists * (N + 1)`; in `mine` its size places and the lists of its members walked; or a
place needed. -/
theorem global_children_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L)
    (plan : P.queryRoom A N ≤ roomCap)
    {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB)
    (hwe : WfExprs nodes) {W : eval.query.world.World} (hc : WCtx nodes W.ctx w)
    (hsite : SiteSpec nodes W.ctx w) {heap : eval.heap.Heap}
    (hreq : RequestRep heap W.ctx.request w.ctx.req) {ps : List Place}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap) (h : WalkState nodes P A N U heapB w wid T rs W heap ps)
    {i : Usize} {I : Instance} (hI : InstanceRep nodes heap i.val I) (hWI : WalkInst w I)
    {D : Definition} (hD : w.ctx.prog.definitions[I.definition]? = some D)
    (hnl : ∀ mm ∈ D.members, mm.label < nameLimit)
    (units : Slice (Usize × Usize × Usize)) (hu : ∀ sd, UnitsOk nodes sd units.val)
    (leads : Slice Bool)
    (hll : ∀ n l f args, w.ctx.evidence.application I.definition n = some (l, .apply f n args) →
      f < leads.val.length)
    (hal : ∀ n, AppliesLead w leads.val I.definition n → n < nameLimit)
    {mine : eval.query.table.IdSet} (hmine : ReadsOk ps mine)
    (hroom : 18 * S P A N + 2 ^ 34 ≤ Usize.max)
    (hents : W.ctx.tables.application_of.entries.val.length < 2 ^ 60)
    (hcap : appsOf w.ctx.prog A' I.definition + rowLists w.ctx.prog I.definition * (L.rows + 1) +
      2 * S P A N + 2 ≤ Usize.max)
    (hSizes : ∀ sd : Usize, w.ctx.evidence.site (Demand.zeroToOne I.path) = some sd.val →
      SizeCover U T I sd units.val)
    (hApps : ∀ n, AppliesLead w leads.val I.definition n → AppCover U w T I n)
    (hRows : ∀ mm, GMemAt leads.val (w.ctx.evidence.site (Demand.zeroToOne I.path)).isSome D
      D.members.length mm → RowsCover U w T I mm.label)
    (hZ : ZCover U T I.path) :
    eval.query.world.World.global_children W heap i units leads mine ⦃
      fun q => ∃ ps', ChildParts ps' (appsOf w.ctx.prog A' I.definition +
        rowLists w.ctx.prog I.definition * (L.rows + 1)) W heap i units leads mine q ∧
      ps'.length ≤ Pid P A N ∧ GChildrenPostL nodes P A N U heapB w wid T rs A' L.rows leads.val units.val D I
        W.ctx.tables.application_of.entries.val.length W heap ps mine q ⦄ := by
  have slots {V h' xs} (state : WalkState nodes P A N U heapB w wid T rs V h' xs) :
      xs.length ≤ Pid P A N :=
    (length_le_card state.1.choose_spec.ledger.psNodup state.1.choose_spec.ledger.places).trans hf.places
  have hroom4 : 4 * S P A N + 2 ≤ Usize.max := by omega
  unfold eval.query.world.World.global_children
  step with (with_call (gv_instance_definition hI)) as ⟨d, defCall, hd⟩
  step with (with_call (gv_instance_path hI)) as ⟨path, pathCall, hpath⟩
  refine spec_bind (with_call (zero_to_one_W hf hw hcs h hroom4 path hpath hZ)) ?_
  rintro ⟨one, heap1⟩ ⟨zeroCall, hone, hS1⟩
  have hw1 := hS1.stp.wf
  refine spec_bind (with_call (hsite heap1 one (Demand.zeroToOne I.path) hw1 hone)) ?_
  rintro site ⟨siteCall,hsv, -⟩
  have beginBatch : ChildStart W heap i d heap1 site :=
    ⟨path,one,defCall,pathCall,
      normalized hw hpath (walkCounts plan hf h hw).1 (walkCounts plan hf hS1.wl hw1).1 zeroCall,siteCall⟩
  have hI1 := gv_instanceRep_ext hS1.stp.ext hI
  have hm1 := readsOk_mono hS1.stp.pre hmine
  have hsU : ∀ sd, site = some sd → SizeCover U T I sd units.val := by
    rintro sd rfl
    exact hSizes sd (by rw [← hsv]; rfl)
  refine spec_bind (with_call (own_sizes_W hf hwe (hS1.stp.ctx ▸ hc) hw1 hS1.small hS1.wl hI1 site units
    (fun sd _ => hu sd) hm1 hsU hroom4)) ?_
  rintro ⟨W2, heap2, mine1⟩ ⟨sizeCall,ps2, hS2, hm2, hH2⟩
  dsimp only at hS2 hm2 hH2
  have hS12 := hS1.trans hS2
  step with (with_call idSet_new_spec) as ⟨is, emptyCall, his⟩
  have hsr : ReadsOk ps2 is := ⟨[], his, by simp⟩
  have hI2 := gv_instanceRep_ext hS2.stp.ext hI1
  have hc2 : WCtx nodes W2.ctx w := hS12.stp.ctx ▸ hc
  have hE2 : W2.ctx.tables.application_of.entries = W.ctx.tables.application_of.entries := by
    rw [hS12.stp.ctx]
  have appBound := appLeads_le E hc2 leads.val (d := d) hd.1
  rw [hE2] at appBound
  refine spec_bind (with_call (global_apps_W E plan h64 hf hwe hc2 hS2.stp.wf hS2.small hS2.wl
    (s := { «instance» := i, reads := is }) hI2 hsr hd.1 leads hll hal hroom
    (by rw [hE2]; exact hents) hApps)) ?_
  rintro ⟨r, W3, heap3, children⟩ ⟨appCall,appPath,ps3, hS3, hok3, herr3⟩
  dsimp only at hS3 hok3 herr3
  rw [hE2] at hok3 herr3
  have hS13 := hS12.trans hS3
  cases r with
  | Err e =>
    simp only [uncurry_apply_pair]
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok, spec_ok]
    obtain ⟨appReads,appLen,stop⟩ := herr3 e rfl
    have sizes := readsOk_mono hS3.stp.pre hm2
    refine ⟨ps3,⟨heap1,site,W2,heap2,mine1,d,is,.Err e,W3,heap3,children,
      beginBatch,sizeCall,(walkCounts plan hf hS2.wl hS2.stp.wf).1,emptyCall,appCall,⟨_,Nat.le_add_right ..,appPath⟩,sizes,appReads,sizes,by omega,rfl⟩,slots hS3.wl,ps3, hS13, fun o ho => (by cases ho), fun e' he' => ?_⟩
    injection he' with he'
    subst he'
    exact .inl stop
  | Ok u =>
    simp only [uncurry_apply_pair]
    rw [branch_ok', bind_ok]
    have hb : site.isSome = (w.ctx.evidence.site (Demand.zeroToOne I.path)).isSome := by
      rw [← hsv]; cases site <;> rfl
    dsimp only
    rw [hb]
    have hc3 : WCtx nodes W3.ctx w := hS13.stp.ctx ▸ hc
    have hreq3 : RequestRep heap3 W3.ctx.request w.ctx.req := by
      rw [hS13.stp.ctx]; exact gv_requestRep_ext hS13.stp.ext hreq
    have hI3 := gv_instanceRep_ext hS3.stp.ext hI2
    have hm3 := readsOk_mono hS3.stp.pre hm2
    have hcapM : rowLists w.ctx.prog I.definition * (L.rows + 1) + 2 * S P A N + 2 ≤
        Usize.max := by omega
    refine spec_bind (with_call (global_member_rows_L E plan h64 hf hwe hc3 hreq3 hS3.stp.wf hS3.small hS3.wl hI3
      hWI hd.1 hD hnl _ leads hm3 hroom4 hcapM (fun mi mm hmm hgo =>
        hRows mm ⟨mi, (List.getElem?_eq_some_iff.mp hmm).1, hmm, hgo⟩))) ?_
    rintro ⟨r1, W4, heap4, mine2⟩ ⟨rowsCall,rowPath,ps4, hS4, hok4, herr4⟩
    dsimp only at hS4 hok4 herr4
    have hS14 := hS13.trans hS4
    cases r1 with
    | Err e =>
      simp only [uncurry_apply_pair]
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      obtain ⟨⟨prefixRows,part,limit⟩,stop⟩ := herr4 e rfl
      obtain ⟨reads,-,-,-,appLen⟩ := hok3 rfl
      rw [← rowLists_eq hD] at limit
      refine ⟨ps4,⟨heap1,site,W2,heap2,mine1,d,is,.Ok u,W3,heap3,children,
        beginBatch,sizeCall,(walkCounts plan hf hS2.wl hS2.stp.wf).1,emptyCall,appCall,⟨_,Nat.le_add_right ..,appPath⟩,readsOk_mono hS4.stp.pre hm3,readsAll_mono hS4.stp.pre reads,
        part.1,_,.Err e,prefixRows,hb.symm,rowsCall,⟨_,Nat.le_add_left ..,rowPath⟩,by omega,part.2.1,rfl,part⟩,slots hS4.wl,ps4, hS14, fun o ho => (by cases ho), fun e' he' => ?_⟩
      injection he' with he'
      subst he'
      exact .inr stop
    | Ok val =>
      simp only [uncurry_apply_pair]
      rw [branch_ok', bind_ok]
      obtain ⟨hra3, hch3, hcov3, hrf3, hlen3⟩ := hok3 rfl
      obtain ⟨hlen4, hra4, hrow4, hrrd4, hrin4, hfin4, hmo4, hmH4⟩ := hok4 val rfl
      have hdr : (alloc.vec.Vec.deref val).val = val.val := by simp [alloc.vec.Vec.deref]
      have hp4 := wl_cells_places hf hS4.wl hS4.stp.wf
      have hvM : val.val.length ≤ rowLists w.ctx.prog I.definition * (L.rows + 1) := by
        rw [rowLists_eq hD]; exact hlen4
      refine spec_bind (with_call (push_reached_spec (ps := ps4) children (alloc.vec.Vec.deref val)
        (by rw [hdr]; exact hra4) (by rw [hdr]; omega))) ?_
      rintro ch1 ⟨pushCall,ys, hch1, hys⟩
      rw [hdr] at hys
      rw [spec_ok]
      have hnone : ∀ ρ, ¬ Holds ps2 is ρ := by
        rintro ρ ⟨x, hx, -⟩
        rw [idsOf_eq his] at hx
        cases hx
      have hsiteI : ∀ ρ, (∃ sd, site = some sd ∧ SiteSize I sd units.val ρ) ↔
          ∃ sd : Usize, w.ctx.evidence.site (Demand.zeroToOne I.path) = some sd.val ∧
            SiteSize I sd units.val ρ := by
        intro ρ
        constructor
        · rintro ⟨sd, rfl, hx⟩
          exact ⟨sd, by rw [← hsv]; rfl, hx⟩
        · rintro ⟨sd, hsd, hx⟩
          rw [← hsv] at hsd
          cases site with
          | none => cases hsd
          | some sd' =>
            simp only [Option.map_some, Option.some.injEq] at hsd
            exact ⟨sd', rfl, (UScalar.eq_of_val_eq hsd) ▸ hx⟩
      refine ⟨ps4,⟨heap1,site,W2,heap2,mine1,d,is,.Ok u,W3,heap3,children,
        beginBatch,sizeCall,(walkCounts plan hf hS2.wl hS2.stp.wf).1,emptyCall,appCall,⟨_,Nat.le_add_right ..,appPath⟩,readsOk_mono hS4.stp.pre hm3,readsAll_mono hS4.stp.pre hra3,
        hmo4,_,.Ok val,val,hb.symm,rowsCall,⟨_,Nat.le_add_left ..,rowPath⟩,by omega,hra4,rfl,ch1,pushCall,rfl⟩,slots hS4.wl,ps4, hS14, fun out hout => ?_, fun e he => (by cases he)⟩
      injection hout with hout
      subst hout
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hmo4, fun ρ => ?_⟩
      · rw [hch1, List.length_append, hys.length_eq]
        omega
      · intro x hx
        rw [hch1] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact readsOk_mono hS4.stp.pre (hra3 x hx)
        · obtain ⟨a, ha, hxa⟩ := forall₂_mem_left hys hx
          exact sameState_readsOk hxa (hra4 a ha)
      · intro x hx
        rw [hch1] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact readsFin_mono hS4.stp.keeps.1.1.1 (readsFin_of his (hrf3 x hx))
        · obtain ⟨a, ha, hxa⟩ := forall₂_mem_left hys hx
          exact sameState_readsFin hxa (hfin4 a ha)
      · intro x hx
        rw [hch1] at hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨J, n, hJ, hl, ha, hr⟩ :=
            appChild_mono hS4.stp.ext hS4.stp.pre (hra3 x hx) (hch3 x hx)
          refine .inl ⟨J, n, hJ, hl, ha, fun ρ => ?_⟩
          rw [hr ρ]
          exact ⟨fun h => h.resolve_left (hnone ρ), .inr⟩
        · obtain ⟨a, ha, hxa⟩ := forall₂_mem_left hys hx
          obtain ⟨mm, hmm, J, hJ, hro, hrd⟩ := hrow4 a ha
          exact .inr ⟨mm, hmm, J, hxa.1 ▸ hJ, hro, fun ρ h => hrd ρ (by
            rwa [← sameState_holds hxa])⟩
      · intro k e hk he hk1 hale J hJ
        have hk1' : e.key.1 = d := UScalar.eq_of_val_eq (by rw [hd.1]; exact hk1)
        obtain ⟨x, hx, hxr⟩ := hcov3 k e hk he hk1' hale J hJ
        exact ⟨x, by rw [hch1]; exact List.mem_append_left _ hx,
          gv_instanceRep_ext hS4.stp.ext hxr⟩
      · intro mm J ρ hm hr
        obtain ⟨a, ha, hJ, hh⟩ := hrrd4 mm J ρ hm hr
        obtain ⟨y, hy, hya⟩ := forall₂_mem_right hys ha
        exact ⟨y, by rw [hch1]; exact List.mem_append_right _ hy, hya.1 ▸ hJ,
          (sameState_holds hya ρ).mpr hh⟩
      · intro mm J hm hr
        obtain ⟨a, ha, hJ⟩ := hrin4 mm J hm hr
        obtain ⟨y, hy, hya⟩ := forall₂_mem_right hys ha
        exact ⟨y, by rw [hch1]; exact List.mem_append_right _ hy, hya.1 ▸ hJ⟩
      · rw [hmH4 ρ, holds_iff hS3.stp.pre hm2, hH2 ρ, hsiteI ρ, holds_iff hS1.stp.pre hmine,
          or_assoc]

end Lemma.Link.QueryWorld
