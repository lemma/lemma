module
public import Proofs.Query.RustWorldRulesPick
public import Proofs.Query.RustWorldRulesBodyRule
public import Proofs.Query.RustWorldGlobalRows
public import Proofs.Steps.KeyedPlaces
public import Proofs.Steps.GrowWalk
public import Proofs.Query.RustWorldGlobalSizes

/-! Part C9b of goal 5: `key_rules` of `world.rs` (`key_reads` at each element of a `Top` list of
`unique`/`index`) against `keyReads` (QueryRecord.lean). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record

variable {nodes : List ir.program.Node} {w : World} {wid : Bool}

/-! ## `key_place` -/

/-- **`key_place`** adds at most one cell, a frame holding its instance (`HeapStep`): the place of
the member `m` of the key of the instance. -/
theorem key_place_step {ctx : eval.context.Ctx} {P : Program} (hP : ProgramRep ctx.program P)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (hwe : WfExprs ctx.program.exprs.nodes.val)
    {heap : eval.heap.Heap} (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) {i m : Usize} {I : Instance}
    (hI : InstanceRep ctx.program.exprs.nodes.val heap i.val I) {ps : List Place}
    (hps : keyPlaces P I = some ps) (hm : m.val < ps.length) :
    ∃ p heap', eval.keyed.key_place ctx heap i m = ok (p, heap') ∧
      HeapStep ctx.program.exprs.nodes.val heap heap' ∧ (CellsSmall heap → CellsSmall heap') ∧
      PlaceRep ctx.program.exprs.nodes.val heap' p ps[m.val] ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      ∀ S : List RoomLedger.SObj, .frame ps[m.val].frame ∈ S →
        Grow ctx.program.exprs.nodes.val S 0 heap heap' := by
  unfold eval.keyed.key_place
  cases hI with
  | @mk _ dd pp args dl kk al hcell hd hpath hs ha =>
    have hI' : InstanceRep ctx.program.exprs.nodes.val heap i.val (.mk dl kk al) :=
      InstanceRep.mk hcell hd hpath hs ha
    rw [given_instance_definition heap i dd pp args hcell, Std.bind_ok]
    obtain ⟨o1, ho1r, ho1⟩ := spec_imp_exists (kd_definition_spec ctx P dd hP)
    rw [ho1r, Std.bind_ok]
    have hdl : dd.val = dl := hd.1
    rw [hdl] at ho1
    cases hPD : P.definitions[dl]? with
    | none => simp [keyPlaces, Instance.definition, hPD] at hps
    | some D =>
      rw [hPD] at ho1
      obtain ⟨rd, hrd, hkl, hdlt, hrdeq⟩ := ho1
      subst hrd
      simp only
      have hkey : List.Forall₂ NatRep rd.key.val D.key := by
        have h1 := given_forall₂_getElem? hP.1 dl
        rw [hPD] at h1
        rw [List.getElem?_eq_getElem hdlt] at h1
        rw [hrdeq] at h1
        exact h1.2.1
      rw [kd_keyPlaces_eq P dl kk al D hPD] at hps
      obtain ⟨hlt, hkp⟩ := kd_mapM_getElem _ _ _ hps m.val hm
      have hlen : m.val < rd.key.val.length := by rw [hkey.length_eq]; exact hlt
      rw [Lemma.Link.Lists.vec_index_ok _ _ _ (List.getElem?_eq_getElem hlen), Std.bind_ok]
      obtain ⟨hh, hlabr⟩ := kd_forall₂_getElem hkey (j := m.val) hlen
      obtain ⟨o, hor, ho⟩ := spec_imp_exists (kd_member_expr_spec ctx P hP hT dd rd.key.val[m.val])
      rw [hor, Std.bind_ok]
      rw [hdl, hPD] at ho
      dsimp only at ho
      have hlabv : rd.key.val[m.val].val = D.key[m.val] := hlabr.1
      rw [hlabv] at ho
      cases hmem : D.member D.key[m.val] with
      | none => simp [KdKeyPlace, hmem] at hkp
      | some md =>
        rw [hmem] at ho
        obtain ⟨e, rfl, he⟩ := ho
        simp only
        obtain ⟨fid, h2, hmf, hst, -⟩ := make_frame_step (o := some rd.key.val[m.val])
          (ol := some D.key[m.val]) hwe hwf hroom hI' hlabr
        have hsm := make_frame_small (o := some rd.key.val[m.val]) (ol := some D.key[m.val]) hwe hwf
          hroom hI' hlabr hmf
        have hone : h2.cells.val.length ≤ heap.cells.val.length + 1 := by
          obtain ⟨id3, heap3, e3, -, hlen3, -⟩ := gv_make_frame_small (o := some rd.key.val[m.val])
            (ol := some D.key[m.val]) (Lemma.Machine.gvInternAt_of hwe) hwf hroom hI' hlabr
          rw [hmf] at e3
          simp only [Result.ok.injEq, Prod.mk.injEq] at e3
          obtain ⟨-, rfl⟩ := e3
          exact hlen3
        have emp : eval.cells.member_place heap i rd.key.val[m.val] e =
            ok ({ frame := fid, expr := e }, h2) := by
          simp [eval.cells.member_place, hmf]
        have hpl := kd_member_place_spec heap i rd.key.val[m.val] e (.mk dl kk al) D.key[m.val]
          md.expr hwf hroom hI' hlabr he
        rw [emp, spec_ok] at hpl
        have : ps[m.val] = ⟨(Instance.mk dl kk al).frame D.key[m.val], md.expr⟩ := by
          have := hkp
          simp only [KdKeyPlace, hmem, Option.map_some, Option.some.injEq] at this
          exact this.symm
        refine ⟨_, _, emp, hst, hsm, ?_, hone, ?_⟩
        · rw [this]; exact hpl.2
        intro S mem
        rw [this] at mem
        exact grow_at (make_frame_grow (o := some rd.key.val[m.val]) (ol := some D.key[m.val])
          hwf hroom hI' hlabr mem) hmf

/-! ## The places of the key of one instance -/

/-- **The inner loop of `key_reads`**: the places of the key of the instance of the entry `j` of
`fs`, each with an id, added to the reads; at most one cell and one place a place of the key. -/
theorem key_inner_spec {ctx : eval.context.Ctx} (hc : WCtx nodes ctx w)
    (hwe : WfExprs nodes) {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} (hctx : W.ctx = ctx) (hw : WfHeap nodes heap)
    (h : WorldRep nodes heap W w wid ps T) (hcs : CellsSmall heap)
    (fs : alloc.vec.Vec (Usize × Option eval.outcome.Place)) (j : Usize)
    {x : Usize × Option eval.outcome.Place} (hj : fs.val[j.val]? = some x) {J : Instance}
    (hJ : InstanceRep nodes heap x.1.val J) {kps : List Place}
    (hk : keyPlaces w.ctx.prog J = some kps) (n : Usize) (hn : n.val = kps.length)
    {reads : eval.query.table.IdSet} {S : Place → Prop} (hS : PlacesOf ps reads S)
    (hroom : load W heap ps + 3 * kps.length + 5 ≤ Usize.max) :
    eval.query.world.World.key_reads_loop0_loop0 W heap reads ctx.program ctx.annotations
      ctx.tables ctx.request fs j n 0#usize ⦃ s => ∃ W' heap' reads', s = sdone W' heap' reads' ∧
        ∃ ps', StpR nodes w wid T W heap ps W' heap' ps' ∧
          load W' heap' ps' ≤ load W heap ps + 3 * kps.length ∧ CellsSmall heap' ∧
          PlacesOf ps' reads' (fun σ => S σ ∨ σ ∈ kps) ⦄ := by
  have hn' := hc.nodes
  obtain ⟨xi, xo⟩ := x
  unfold eval.query.world.World.key_reads_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet × Usize) =>
      n.val - q.2.2.2.val)
    (inv := fun q => q.2.2.2.val ≤ n.val ∧ ∃ ps', StpR nodes w wid T W heap ps q.1 q.2.1 ps' ∧
      load q.1 q.2.1 ps' ≤ load W heap ps + 3 * q.2.2.2.val ∧ CellsSmall q.2.1 ∧
      PlacesOf ps' q.2.2.1 (fun σ => S σ ∨ σ ∈ kps.take q.2.2.2.val))
  · rintro ⟨W1, heap1, reads1, q⟩ ⟨hq, ps1, hS1, hl1, hcs1, hrd1⟩
    dsimp only at hq hS1 hl1 hcs1 hrd1 ⊢
    unfold eval.query.world.World.key_reads_loop0_loop0.body
    by_cases hlt : q < n
    · simp only [hlt, ↓reduceIte]
      have hqk : q.val < kps.length := by have : q.val < n.val := hlt; omega
      have hix : alloc.vec.Vec.index_usize fs j ⦃ y => y = (xi, xo) ⦄ := by
        rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hj]; exact ok_eq_spec _
      step with hix as ⟨xa, xb, hxa, hxb⟩
      subst hxa hxb
      have hJ1 : InstanceRep nodes heap1 xa.val J := gv_instanceRep_ext hS1.1.ext hJ
      have hc0 : heap1.cells.val.length + ps1.length ≤ load W1 heap1 ps1 := by unfold load; omega
      subst hn'
      obtain ⟨kp, heap2, ekp, hst, hsm, hkp, -⟩ := key_place_step (ctx := ctx) (heap := heap1)
        hc.agree.prog hc.agree.tables hwe hS1.1.wf (by omega) hJ1 hk hqk
      have ekp' : eval.keyed.key_place ⟨ctx.program, ctx.annotations, ctx.tables, ctx.request⟩
          heap1 xa q = ok (kp, heap2) := ekp
      rw [ekp', bind_ok]
      obtain ⟨hS2, hl2⟩ := stpR_heap hS1.1.rep hst
      have hcs2 := hsm hcs1
      have hc2 : ps1.length ≤ load W1 heap2 ps1 := by unfold load; omega
      step with id_R hwe hS2.1.wf hS2.1.rep hkp (by omega) as ⟨i3, W3, ps3, hS3, hid3, hl3⟩
      have hrd2 := placesOf_mono (hS2.1.pre.trans hS3.1.pre) hrd1
      have hc3 : ps3.length ≤ load W3 heap2 ps3 := by unfold load; omega
      step with placesOf_insert hrd2 hid3 (by omega) as ⟨u, reads3, hrd3⟩
      obtain ⟨q1, hq1e, hq1v⟩ := usize_add_ok (x := q) (y := 1#usize) (by simp; omega)
      have hq1' : q1.val = q.val + 1 := by simpa using hq1v
      rw [hq1e, bind_ok, spec_ok]
      dsimp only
      refine ⟨by omega, ⟨ps3, (hS1.trans hS2).trans hS3, by omega, hcs2, ?_⟩, by omega⟩
      rw [hq1', List.take_add_one, List.getElem?_eq_getElem hqk]
      refine placesOf_iff hrd3 (fun σ => ?_)
      simp only [Option.toList_some, List.mem_append, List.mem_singleton]
      tauto
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hqe : q.val = kps.length := by
        have : ¬ q.val < n.val := hlt
        omega
      rw [hqe, List.take_length] at hrd1
      rw [hqe] at hl1
      subst hctx
      exact ⟨W1, heap1, reads1, rfl, ps1, hS1, hl1, hcs1, hrd1⟩
  · refine ⟨by simp, ps, StpR.refl hw h, by simp, hcs, placesOf_iff hS (fun σ => by simp)⟩

/-- The places of the keys of the instances of the entries `xs`. -/
def KeysOf (nodes : List ir.program.Node) (w : World) (heap : eval.heap.Heap)
    (xs : List (Usize × Option eval.outcome.Place)) (σ : Place) : Prop :=
  ∃ x ∈ xs, ∃ J kps, InstanceRep nodes heap x.1.val J ∧ keyPlaces w.ctx.prog J = some kps ∧
    σ ∈ kps

/-- **The loop of `key_reads` over the instances `fs`**: the places of the key of each, with an id,
added to the reads; at most `3 K` of load an instance when each key has at most `K` places. -/
theorem key_fs_spec {ctx : eval.context.Ctx} (hc : WCtx nodes ctx w)
    (hwe : WfExprs nodes) {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} (hctx : W.ctx = ctx) (hw : WfHeap nodes heap)
    (h : WorldRep nodes heap W w wid ps T) (hcs : CellsSmall heap)
    (fs : alloc.vec.Vec (Usize × Option eval.outcome.Place)) {K : Nat}
    (hfs : ∀ x ∈ fs.val, ∃ J kps, InstanceRep nodes heap x.1.val J ∧
      keyPlaces w.ctx.prog J = some kps ∧ kps.length ≤ K)
    {reads : eval.query.table.IdSet} {S : Place → Prop} (hS : PlacesOf ps reads S)
    (hroom : load W heap ps + 3 * K * fs.val.length + 5 ≤ Usize.max) :
    eval.query.world.World.key_reads_loop0 W.ctx.program W.ctx.annotations W.ctx.tables
      W.ctx.request W.kind W.rows_limit W.depth_limit W.table W.canon W.swaps W.finished W.waiting
      W.asked W.wanted W.runs W.gives W.classes W.reached W.renamer W.depths W.globals
      W.global_sets heap reads ctx.program ctx.annotations ctx.tables ctx.request fs 0#usize
      ⦃ s => ∃ W' heap' reads', s = sdone W' heap' reads' ∧
        ∃ ps', StpR nodes w wid T W heap ps W' heap' ps' ∧
          load W' heap' ps' ≤ load W heap ps + 3 * K * fs.val.length ∧ CellsSmall heap' ∧
          PlacesOf ps' reads' (fun σ => S σ ∨ KeysOf nodes w heap fs.val σ) ⦄ := by
  have hfl : fs.val.length ≤ Usize.max := by scalar_tac
  unfold eval.query.world.World.key_reads_loop0
  apply loop.spec_decr_nat (measure := fun s => fs.val.length - sIdx s)
    (inv := fun s => ∃ W' heap' reads' j, s = stup W' heap' reads' j ∧ j.val ≤ fs.val.length ∧
      W'.ctx = ctx ∧ ∃ ps', StpR nodes w wid T W heap ps W' heap' ps' ∧
        load W' heap' ps' ≤ load W heap ps + 3 * K * j.val ∧ CellsSmall heap' ∧
        PlacesOf ps' reads' (fun σ => S σ ∨ KeysOf nodes w heap (fs.val.take j.val) σ))
  · rintro s ⟨W1, heap1, reads1, j, rfl, hj, hctx1, ps1, hS1, hl1, hcs1, hrd1⟩
    dsimp only [stup]
    unfold eval.query.world.World.key_reads_loop0.body
    by_cases hlt : j < alloc.vec.Vec.len fs
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < fs.val.length := by simpa using hlt
      obtain ⟨⟨xi, xo⟩, hx⟩ : ∃ x, fs.val[j.val]? = some x :=
        ⟨_, List.getElem?_eq_getElem hlt'⟩
      have hix : alloc.vec.Vec.index_usize fs j ⦃ y => y = (xi, xo) ⦄ := by
        rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hx]; exact ok_eq_spec _
      step with hix as ⟨xa, xb, hxa, hxb⟩
      subst hxa hxb
      obtain ⟨J, kps, hJ, hk, hK⟩ := hfs _ (List.mem_of_getElem? hx)
      have hJ1 : InstanceRep nodes heap1 xa.val J := gv_instanceRep_ext hS1.1.ext hJ
      have hn' := hc.nodes
      subst hn'
      have hkl := Lemma.Ir.QueryDepthW.TS.keyPlaces_len hk
      have hkl' : (eval.keyed.key_len ⟨ctx.program, ctx.annotations, ctx.tables, ctx.request⟩
          heap1 xa) ⦃ r => r.val = kps.length ⦄ :=
        spec_mono (kd_key_len_spec ctx heap1 w.ctx.prog hc.agree.prog xa J hJ1 (by rw [hkl]; rfl))
          fun r hr => by rw [hkl] at hr; exact (Option.some.inj hr).symm
      step with hkl' as ⟨n, hn⟩
      have hjK : 3 * K * j.val + 3 * kps.length ≤ 3 * K * (j.val + 1) := by
        have := Nat.mul_le_mul_left 3 hK
        rw [Nat.mul_add, Nat.mul_one]; omega
      have hjK2 : 3 * K * (j.val + 1) ≤ 3 * K * fs.val.length :=
        Nat.mul_le_mul_left _ (by omega)
      step with key_inner_spec (W := W1) hc hwe hctx1 hS1.1.wf hS1.1.rep hcs1 fs j hx hJ1 hk
        n hn hrd1 (by omega) as ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, W2, heap2, reads2, hz, ps2, hS2, hl2, hcs2, hrd2⟩
      simp only [sdone, Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hz
      obtain ⟨j1, hj1e, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; omega)
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      have hj1s : (j + 1#usize) ⦃ y => y = j1 ⦄ := by rw [hj1e]; exact ok_eq_spec j1
      step with hj1s as ⟨j2, hj2⟩
      subst j2
      refine ⟨⟨W2, y23, y24, j1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, hS2.1.ctx.trans hctx1, ps2,
        hS1.trans hS2, by rw [hj1']; omega, hcs2, ?_⟩, by
          show fs.val.length - j1.val < fs.val.length - j.val; omega⟩
      rw [hj1', List.take_add_one, List.getElem?_eq_getElem hlt']
      refine placesOf_iff hrd2 (fun σ => ?_)
      have hxe : fs.val[j.val] = (xa, xb) := by
        rw [List.getElem?_eq_getElem hlt'] at hx; exact Option.some.inj hx
      constructor
      · rintro ((h1 | h1) | h1)
        · exact Or.inl h1
        · obtain ⟨y, hy, hyr⟩ := h1
          exact Or.inr ⟨y, List.mem_append_left _ hy, hyr⟩
        · exact Or.inr ⟨(xa, xb), List.mem_append_right _ (by simp [hxe]), J, kps, hJ, hk, h1⟩
      · rintro (h1 | ⟨y, hy, J', kps', hJ', hk', hσ⟩)
        · exact Or.inl (Or.inl h1)
        · rcases List.mem_append.mp hy with hy | hy
          · exact Or.inl (Or.inr ⟨y, hy, J', kps', hJ', hk', hσ⟩)
          · simp only [Option.toList_some, List.mem_singleton, hxe] at hy
            subst hy
            have := Lists.instanceFun hJ J' hJ'
            subst this
            rw [hk] at hk'
            cases hk'
            exact Or.inr hσ
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hje : j.val = fs.val.length := by
        have : ¬ j.val < fs.val.length := by simpa using hlt
        omega
      rw [hje, List.take_length] at hrd1
      rw [hje] at hl1
      exact ⟨W1, heap1, reads1, rfl, ps1, hS1, hl1, hcs1, hrd1⟩
  · exact ⟨W, heap, reads, 0#usize, rfl, by simp, hctx, ps, StpR.refl hw h, by simp, hcs,
      placesOf_iff hS (fun σ => by simp [KeysOf])⟩

/-! ## `key_reads` -/

/-- A finished place keeps its record across a step of the world that keeps the records. -/
theorem finRec_stpR {T : List Key} {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} (hS : StpR nodes w wid T W heap ps W' heap' ps') {ρ : Place} {a : ARec}
    (ha : FinRec nodes W heap ps ρ a) : FinRec nodes W' heap' ps' ρ a := by
  obtain ⟨i, r, hi, hf, hr, hra⟩ := ha
  exact ⟨i, r, getElem?_of_prefix hS.1.pre hi, hS.keepsR.1.1.1 i hf, hS.keepsR.2.1 i r hf hr,
    recordRep_prefix hS.1.pre (recordRep_mono hS.1.ext hra)⟩

/-- What `key_reads` reads at the element `τ`: its place, and the places of the keys of the
instances it may force to. -/
def KeyReadsF (w : World) (τ : Thunk) (σ : Place) : Prop :=
  σ ∈ (pendingPlace τ).toList ∨
    ∃ J kps, ForceOut w τ (.val (.inst J)) ∧ keyPlaces w.ctx.prog J = some kps ∧ σ ∈ kps

/-- The load bound of `key_reads` with keys of at most `K` places: `forced_insts`, the id of the
place of the element, and `3 K` an instance, at most as many instances as cells. -/
def keyF (g : Nat → Nat) (K n : Nat) : Nat := recF g n + 1 + 3 * K * (recF g n + 1)

theorem grows_keyF {g : Nat → Nat} (hg : Grows g) (K : Nat) : Grows (keyF g K) := by
  have hR := grows_recF hg
  refine ⟨fun a b hab => ?_, fun n => ?_⟩
  · unfold keyF
    have h1 := hR.1 hab
    have h2 := Nat.mul_le_mul_left (3 * K) (Nat.add_le_add_right h1 1)
    omega
  · unfold keyF
    have := hR.2 n
    omega

/-- The keys of the instances of `fs` are those of the instances that `τ` may force to. -/
theorem keysOf_forced {heap : eval.heap.Heap} {τ : Thunk}
    {fs : List (Usize × Option eval.outcome.Place)} (hF : ForcedOk nodes w heap τ fs) (σ : Place) :
    KeysOf nodes w heap fs σ ↔
      ∃ J kps, ForceOut w τ (.val (.inst J)) ∧ keyPlaces w.ctx.prog J = some kps ∧ σ ∈ kps := by
  constructor
  · rintro ⟨x, hx, J, kps, hJ, hk, hσ⟩
    obtain ⟨J0, hJ0, hf⟩ := hF.1 x hx
    have := Lists.instanceFun hJ0 J hJ
    subst this
    exact ⟨J0, kps, hf, hk, hσ⟩
  · rintro ⟨J, kps, hf, hk, hσ⟩
    obtain ⟨x, hx, hJ⟩ := hF.2.1 J hf
    exact ⟨x, hx, J, kps, hJ, hk, hσ⟩

/-- **`World::key_reads`** at the element `τ`: on `Ok`, its place and the places of the keys of the
instances it may force to added to the reads, and the place of `τ`, when pending, finished; on
`Err`, the place of `τ`, pending and not finished, the reads as they were. -/
theorem key_reads_spec {A : Annotations} {L : Limits} (E : Demand.Env w A L) {g : Nat → Nat}
    (hg : Grows g) (hK : KidsSpec nodes g) (hwe : WfExprs nodes) {T : List Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hc : WCtx nodes W.ctx w) (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T)
    (hcs : CellsSmall heap) {t : Usize} {τ : Thunk} (ht : ThunkRep nodes heap t.val τ) {K : Nat}
    (hKey : ∀ J, ForceOut w τ (.val (.inst J)) →
      ∃ kps, keyPlaces w.ctx.prog J = some kps ∧ kps.length ≤ K)
    {reads : eval.query.table.IdSet} {S : Place → Prop} (hS : PlacesOf ps reads S)
    (hroom : keyF g K (load W heap ps) + 5 ≤ Usize.max) :
    eval.query.world.World.key_reads W heap t reads ⦃ q => ∃ ps',
      StpR nodes w wid T W heap ps q.2.1 q.2.2.1 ps' ∧ load q.2.1 q.2.2.1 ps' ≤ keyF g K (load W heap ps) ∧
      CellsSmall q.2.2.1 ∧
      (q.1 = .Ok () → PlacesOf ps' q.2.2.2 (fun σ => S σ ∨ KeyReadsF w τ σ)) ∧
      (∀ e, q.1 = .Err e → ∃ x Ψ, τ = .pending x Ψ ∧ PlaceRep nodes q.2.2.1 e ⟨Ψ, x⟩ ∧
        Unfin q.2.1 ps' ⟨Ψ, x⟩) ∧
      (q.1 = .Ok () → ∀ x Ψ, τ = .pending x Ψ → ∃ a, FinRec nodes q.2.1 q.2.2.1 ps' ⟨Ψ, x⟩ a) ⦄ := by
  have hR := grows_recF hg
  have hL0 := hR.2 (load W heap ps)
  have hKF : recF g (load W heap ps) + 1 ≤ keyF g K (load W heap ps) := by unfold keyF; omega
  have hKFe : keyF g K (load W heap ps) =
      recF g (load W heap ps) + 1 + 3 * K * (recF g (load W heap ps) + 1) := rfl
  unfold eval.query.world.World.key_reads
  step with forced_insts_walk E hg hK hwe hw h ht (by omega) as
    ⟨r, W1, heap1, ps1, hS1, hl1, hok, herr, hsm, hfin⟩
  have hS1R : StpR nodes w wid T W heap ps W1 heap1 ps1 := ⟨hS1, hS1.keeps.2.1⟩
  have hcs1 := hsm hcs
  cases r with
  | Err e =>
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok, spec_ok]
    refine ⟨ps1, hS1R, by omega, hcs1, fun h => (nomatch h), fun e' he' => ?_, fun h => (nomatch h)⟩
    injection he' with he'
    subst he'
    exact herr e rfl
  | Ok fs =>
    rw [branch_ok', bind_ok]
    have hF := hok fs rfl
    have ht1 : ThunkRep nodes heap1 t.val τ := heapExtends_thunk hS1.ext ht
    have hc1 : heap1.cells.val.length + ps1.length ≤ load W1 heap1 ps1 := by unfold load; omega
    have hfsl : fs.val.length ≤ recF g (load W heap ps) := by have := hF.2.2.2.1; omega
    have hctx1 : W1.ctx = W.ctx := hS1.ctx
    have hfs : ∀ x ∈ fs.val, ∃ J kps, InstanceRep nodes heap1 x.1.val J ∧
        keyPlaces w.ctx.prog J = some kps ∧ kps.length ≤ K := by
      intro x hx
      obtain ⟨J, hJ, hf⟩ := hF.1 x hx
      obtain ⟨kps, hk, hkl⟩ := hKey J hf
      exact ⟨J, kps, hJ, hk, hkl⟩
    have hKl : 3 * K * fs.val.length ≤ 3 * K * (recF g (load W heap ps) + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    step with pending_place_spec ht1 as ⟨o, ho1, ho2⟩
    cases o with
    | none =>
      have hτ : pendingPlace τ = none := by
        cases τ with
        | ready v => rfl
        | pending x Ψ => obtain ⟨p, hp, -⟩ := ho2 x Ψ rfl; cases hp
      step with key_fs_spec hc hwe hctx1 hS1.wf hS1.rep hcs1 fs hfs (placesOf_mono hS1.pre hS)
        (by omega) as ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17,
          y18, y19, y20, y21, y22, y23, y24, W3, heap3, reads3, hz, ps3, hS3, hl3, hcs3, hrd3⟩
      simp only [sdone, Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hz
      refine ⟨ps3, hS1R.trans hS3, by show load W3 y23 ps3 ≤ _; omega, hcs3, fun _ => ?_,
        fun e he => (nomatch he), fun _ x Ψ hxΨ => ?_⟩
      · refine placesOf_iff hrd3 (fun σ => ?_)
        rw [keysOf_forced hF σ]
        simp [KeyReadsF, hτ]
      · subst hxΨ
        simp [pendingPlace] at hτ
    | some p =>
      obtain ⟨x, Ψ, rfl, hpr⟩ : ∃ x Ψ, τ = .pending x Ψ ∧ PlaceRep nodes heap1 p ⟨Ψ, x⟩ := by
        cases τ with
        | ready v => cases ho1 v rfl
        | pending x Ψ =>
          obtain ⟨p', hp', hpr⟩ := ho2 x Ψ rfl
          cases hp'
          exact ⟨x, Ψ, rfl, hpr⟩
      step with id_R hwe hS1.wf hS1.rep hpr (by omega) as ⟨r2, ps2, hS2, hid2, hl2⟩
      obtain ⟨i2, W2⟩ := r2
      dsimp only at hS2 hid2 hl2
      step with placesOf_insert (placesOf_mono (hS1.pre.trans hS2.1.pre) hS) hid2 (by
        have : ps2.length ≤ load W2 heap1 ps2 := by unfold load; omega
        omega) as ⟨ur, hrd2⟩
      obtain ⟨u, reads2⟩ := ur
      have hctx2 : W2.ctx = W.ctx := hS2.1.ctx.trans hctx1
      step with key_fs_spec hc hwe hctx2 hS2.1.wf hS2.1.rep hcs1 fs hfs hrd2 (by omega) as
        ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17,
          y18, y19, y20, y21, y22, y23, y24, W3, heap3, reads3, hz, ps3, hS3, hl3, hcs3, hrd3⟩
      simp only [sdone, Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hz
      refine ⟨ps3, (hS1R.trans hS2).trans hS3, by show load W3 y23 ps3 ≤ _; omega, hcs3, fun _ => ?_,
        fun e he => (nomatch he), fun _ x' Ψ' hxΨ => ?_⟩
      · refine placesOf_iff hrd3 (fun σ => ?_)
        rw [keysOf_forced hF σ]
        simp only [KeyReadsF, pendingPlace, Option.toList_some, List.mem_singleton]
        tauto
      · cases hxΨ
        obtain ⟨a, ha⟩ := hfin fs rfl x Ψ rfl
        exact ⟨a, finRec_stpR (hS2.trans hS3) ha⟩

/-! ## The loops of `key_rules` -/

/-- The invariant of the loop of `key_rules` over the ids of the elements `ts`: the step of the
world, the load bound, small cells, and the reads of the elements before the index added. -/
def KLoopInv (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (g : Nat → Nat) (K : Nat) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap)
    (ps0 : List Place) (ts : List Thunk) (S0 : Place → Prop)
    (x : eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet × Usize) : Prop :=
  ∃ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (reads : eval.query.table.IdSet) (k : Usize),
    x = (W, heap, reads, k) ∧ k.val ≤ ts.length ∧
    StpR nodes w wid T W0 heap0 ps0 W heap ps ∧
    load W heap ps ≤ (keyF g K)^[k.val] (load W0 heap0 ps0) ∧ CellsSmall heap ∧
    PlacesOf ps reads (fun σ => S0 σ ∨ ∃ t ∈ ts.take k.val, KeyReadsF w t σ) ∧
    ∀ t ∈ ts.take k.val, ∀ x Ψ, t = .pending x Ψ → ∃ a, FinRec nodes W heap ps ⟨Ψ, x⟩ a

/-- What the loop of `key_rules` gives: on `Ok`, the reads of every element added and the place of
every pending element finished; on `Err`, the place of a pending element, not finished. -/
def KLoopPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (ts : List Thunk)
    (S0 : Place → Prop) (B : Nat)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.table.IdSet) : Prop :=
  ∃ ps', StpR nodes w wid T W0 heap0 ps0 q.2.1 q.2.2.1 ps' ∧ load q.2.1 q.2.2.1 ps' ≤ B ∧
    CellsSmall q.2.2.1 ∧
    (q.1 = .Ok () → PlacesOf ps' q.2.2.2 (fun σ => S0 σ ∨ ∃ t ∈ ts, KeyReadsF w t σ)) ∧
    (∀ e, q.1 = .Err e → ∃ σ ∈ pendingPlaces ts, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ) ∧
    (q.1 = .Ok () → ∀ t ∈ ts, ∀ x Ψ, t = .pending x Ψ → ∃ a, FinRec nodes q.2.1 q.2.2.1 ps' ⟨Ψ, x⟩ a)

theorem key_rules_loop1_eq : eval.query.world.World.key_rules_loop1 =
    eval.query.world.World.key_rules_loop0 := by
  funext W heap reads is k
  unfold eval.query.world.World.key_rules_loop1 eval.query.world.World.key_rules_loop0
    eval.query.world.World.key_rules_loop1.body eval.query.world.World.key_rules_loop0.body
  rfl

/-- **The loop of `key_rules`** over the ids of the elements `ts` of a list. -/
theorem key_rules_loop_spec {A : Annotations} {L : Limits} (E : Demand.Env w A L)
    {g : Nat → Nat} (hg : Grows g) (hK : KidsSpec nodes g) (hwe : WfExprs nodes) {T : List Key}
    {W0 : eval.query.world.World} {heap0 : eval.heap.Heap} {ps0 : List Place}
    (hc : WCtx nodes W0.ctx w) (hw0 : WfHeap nodes heap0)
    (h0 : WorldRep nodes heap0 W0 w wid ps0 T) (hcs0 : CellsSmall heap0)
    (is : eval.query.table.IdSet) {ts : List Thunk}
    (hts : List.Forall₂ (fun i t => ThunkRep nodes heap0 i t) (is.items.val.map (·.val)) ts)
    {K : Nat} (hKey : ∀ τ ∈ ts, ∀ J, ForceOut w τ (.val (.inst J)) →
      ∃ kps, keyPlaces w.ctx.prog J = some kps ∧ kps.length ≤ K)
    {reads0 : eval.query.table.IdSet} {S0 : Place → Prop} (hS0 : PlacesOf ps0 reads0 S0)
    (hroom : (keyF g K)^[ts.length] (load W0 heap0 ps0) + 5 ≤ Usize.max) :
    eval.query.world.World.key_rules_loop0 W0 heap0 reads0 is 0#usize
      ⦃ KLoopPost nodes w wid T W0 heap0 ps0 ts S0 ((keyF g K)^[ts.length] (load W0 heap0 ps0)) ⦄ := by
  have hF := grows_keyF hg K
  obtain ⟨B, hB⟩ : ∃ B, B = (keyF g K)^[ts.length] (load W0 heap0 ps0) := ⟨_, rfl⟩
  rw [← hB]
  rw [← hB] at hroom
  have hlen : is.items.val.length = ts.length := by
    have := hts.length_eq; simpa using this
  have hmax := alloc.vec.Vec.len_ineq is.items
  unfold eval.query.world.World.key_rules_loop0
  apply loop.spec_decr_nat
    (measure := fun q => ts.length + 1 - q.2.2.2.val)
    (inv := KLoopInv nodes w wid T g K W0 heap0 ps0 ts S0)
  · rintro x ⟨W1, heap1, ps1, reads1, k, rfl, hk, hS1, hl1, hcs1, hrd1, hfn1⟩
    dsimp only
    unfold eval.query.world.World.key_rules_loop0.body
    have hlB : load W1 heap1 ps1 ≤ B := hl1.trans (hB ▸ iterate_le_iterate hF hk _)
    by_cases hlt : k < alloc.vec.Vec.len is.items
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < ts.length := by
        have : k.val < is.items.val.length := by simpa using hlt
        omega
      obtain ⟨t, τ, ht, hτ, htτ⟩ :=
        forall₂_getElem?_both hts (i := k.val) (by rw [List.length_map]; omega)
      simp only [List.getElem?_map] at ht
      obtain ⟨u, hu, rfl⟩ : ∃ u, is.items.val[k.val]? = some u ∧ u.val = t := by
        cases e : is.items.val[k.val]? with
        | none => rw [e] at ht; cases ht
        | some u => rw [e] at ht; cases ht; exact ⟨u, rfl, rfl⟩
      rw [alloc.vec.Vec.index_slice_index, (vec_index_usize_eq_ok_iff _ _ _).mpr hu, bind_ok]
      have hτ1 : ThunkRep nodes heap1 u.val τ := heapExtends_thunk hS1.1.ext htτ
      have hmem : τ ∈ ts := List.mem_of_getElem? hτ
      have hrF : keyF g K (load W1 heap1 ps1) ≤ (keyF g K)^[k.val + 1] (load W0 heap0 ps0) := by
        rw [Function.iterate_succ_apply']; exact hF.1 hl1
      have hrB : (keyF g K)^[k.val + 1] (load W0 heap0 ps0) ≤ B :=
        hB ▸ iterate_le_iterate hF (show k.val + 1 ≤ ts.length by omega) _
      have hc1 : WCtx nodes W1.ctx w := hS1.1.ctx ▸ hc
      step with key_reads_spec E hg hK hwe hc1 hS1.1.wf hS1.1.rep hcs1 hτ1 (hKey τ hmem) hrd1
        (by omega) as ⟨r2, W2, heap2, reads2, ps2, hS2, hl2, hcs2, hok, herr, hfin⟩
      cases r2 with
      | Ok v =>
        cases v
        rw [branch_ok', bind_ok]
        dsimp only
        obtain ⟨k2, hk2, hk2v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; omega)
        have hk2' : k2.val = k.val + 1 := by simpa using hk2v
        rw [hk2, bind_ok, spec_ok]
        refine ⟨⟨W2, heap2, ps2, reads2, k2, rfl, by omega, hS1.trans hS2, by rw [hk2']; omega,
          hcs2, ?_, ?_⟩, ?_⟩
        · rw [hk2', take_succ_of hτ]
          refine placesOf_iff (hok rfl) (fun σ => ?_)
          simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro ((h | ⟨t, ht, hσ⟩) | h)
            · exact Or.inl h
            · exact Or.inr ⟨t, Or.inl ht, hσ⟩
            · exact Or.inr ⟨τ, Or.inr rfl, h⟩
          · rintro (h | ⟨t, ht | rfl, hσ⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr ⟨t, ht, hσ⟩)
            · exact Or.inr hσ
        · rw [hk2', take_succ_of hτ]
          intro t ht x Ψ hxΨ
          rcases List.mem_append.mp ht with ht | ht
          · obtain ⟨a, ha⟩ := hfn1 t ht x Ψ hxΨ
            exact ⟨a, finRec_stpR hS2 ha⟩
          · rw [List.mem_singleton] at ht
            subst ht
            exact hfin rfl x Ψ hxΨ
        · show ts.length + 1 - k2.val < ts.length + 1 - k.val
          omega
      | Err e =>
        obtain ⟨x, Ψ, rfl, hpe, hu⟩ := herr e rfl
        rw [branch_err', bind_ok]
        simp only [from_residual_err', bind_ok, spec_ok]
        refine ⟨ps2, hS1.trans hS2, by show load W2 heap2 ps2 ≤ B; omega, hcs2, fun h => (nomatch h),
          fun e' he' => ?_, fun h => (nomatch h)⟩
        injection he' with he'
        subst he'
        refine ⟨⟨Ψ, x⟩, ?_, hpe, hu⟩
        simp only [pendingPlaces, List.mem_filterMap]
        exact ⟨_, hmem, rfl⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : k.val = ts.length := by
        have : ¬ k.val < is.items.val.length := by simpa using hlt
        omega
      rw [hie, List.take_length] at hrd1 hfn1
      exact ⟨ps1, hS1, hlB, hcs1, fun _ => hrd1, fun e he => (nomatch he), fun _ => hfn1⟩
  · refine ⟨W0, heap0, ps0, reads0, 0#usize, rfl, by simp, StpR.refl hw0 h0, by simp, hcs0, ?_,
      by simp⟩
    exact placesOf_iff hS0 (fun σ => by simp)

/-! ## `key_rules` -/

open Lemma.Ir.Record in
/-- What `key_rules` reads at `π`, with the instances of a pending element those that forcing it
may give in the world (`ForceOut`): every element of a `Top` list of `unique` or `index`, and the
key places of the instances it may force to. -/
def KeyRd (w : World) (R : Place → ARec) (π : Place) (σ : Place) : Prop :=
  ∃ l, keyList? π.expr = some l ∧ (R ⟨π.frame, l⟩).rep.isTop = true ∧
    ∃ t ∈ (R ⟨π.frame, l⟩).elems, KeyReadsF w t σ

open Lemma.Ir.Record in
/-- The pending elements of a `Top` list of `unique` or `index` have exact records in `R`. -/
def KeyExact (w : World) (R : Place → ARec) (π : Place) : Prop :=
  ∀ l, keyList? π.expr = some l → (R ⟨π.frame, l⟩).rep.isTop = true →
    ∀ t ∈ (R ⟨π.frame, l⟩).elems, ∀ e Ψ, t = .pending e Ψ → ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩)

open Lemma.Ir.Record in
/-- What `key_rules` gives: on `Ok`, the list place finished, the reads `KeyRd` added and the
pending elements of a `Top` list with exact records; on `Err`, the list place or the place of a
pending element of it, not finished. -/
def KeyPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (B : Nat)
    (π : Place) (S0 : Place → Prop)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.table.IdSet) : Prop :=
  ∃ ps', StpR nodes w wid T W0 heap0 ps0 q.2.1 q.2.2.1 ps' ∧ load q.2.1 q.2.2.1 ps' ≤ B ∧
    CellsSmall q.2.2.1 ∧
    (q.1 = .Ok () →
      (∀ l, keyList? π.expr = some l → ∃ a, FinRec nodes q.2.1 q.2.2.1 ps' ⟨π.frame, l⟩ a) ∧
      PlacesOf ps' q.2.2.2 (fun σ => S0 σ ∨ KeyRd w (recOf nodes q.2.1 q.2.2.1 ps') π σ) ∧
      KeyExact w (recOf nodes q.2.1 q.2.2.1 ps') π) ∧
    (∀ e, q.1 = .Err e → ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧
      ∃ l, keyList? π.expr = some l ∧
        (σ = ⟨π.frame, l⟩ ∨ ((recOf nodes q.2.1 q.2.2.1 ps' ⟨π.frame, l⟩).rep.isTop = true ∧
          σ ∈ pendingPlaces (recOf nodes q.2.1 q.2.2.1 ps' ⟨π.frame, l⟩).elems)))

open Lemma.Ir.Record in
/-- **Premise (planner, C10a): the keys of the instances of the elements of the list of a good
`unique` or `index` fit in `K` places.** Every instance that an element of such a list may force to
has the places of its key (its definition exists and its key labels are members, `Program.KeyOk`), at
most `K` of them (`K` the longest key of the program). The place is good (`GoodP`): `compute` runs
`key_rules` at a reached place (`reached_good`); at a frame that is not good, a binder may be bound
to a list of an instance of no definition (`keyFit_ungood_false`, QueryKeyFit.lean). -/
def KeyFit (w : World) (A : Annotations) (K : Nat) : Prop :=
  ∀ (Φ : Frame) (x l : Expr) (t : Thunk) (J : Instance), keyList? x = some l →
    GoodP w A ⟨Φ, x⟩ → ElemFrom w ⟨Φ, l⟩ t → ForceOut w t (.val (.inst J)) →
    ∃ kps, keyPlaces w.ctx.prog J = some kps ∧ kps.length ≤ K

/-- The load bound of `key_rules`: `recall`, then `key_reads` at most as many times as cells. -/
def keyRulesF (g : Nat → Nat) (K n : Nat) : Nat := (keyF g K)^[recF g n] (recF g n)

/-- A finished place of a world of the model has an exact record. -/
theorem finRec_exact {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} (h : WorldRep nodes heap W w wid ps T) {ρ : Place} {a : ARec}
    (ha : FinRec nodes W heap ps ρ a) : ARec.Rep w ρ a := by
  obtain ⟨i, r, hi, hf, hr, hra⟩ := ha
  obtain ⟨a', hra', har⟩ := h.finished i ρ r hi hf hr
  rw [recordRep_fun hra hra']
  exact har

open Lemma.Ir.Record in
theorem key_node {i : Nat} {x : Expr} (hx : ExprRep nodes i x) :
    ∃ n, nodes[i]? = some n ∧
      ((∃ u l, n = .Unique u ∧ x = .unique l ∧ ExprRep nodes u.val l) ∨
       (∃ u l, n = .Index u ∧ x = .index l ∧ ExprRep nodes u.val l) ∨
       (keyList? x = none ∧ (∀ a, n ≠ .Unique a) ∧ ∀ a, n ≠ .Index a)) := by
  cases hx with
  | unique h hx => exact ⟨_, h, Or.inl ⟨_, _, rfl, rfl, hx⟩⟩
  | index h hx => exact ⟨_, h, Or.inr (Or.inl ⟨_, _, rfl, rfl, hx⟩)⟩
  | _ =>
    refine ⟨_, by assumption, Or.inr (Or.inr ⟨rfl, ?_, ?_⟩)⟩ <;> intro _ h <;> cases h

theorem key_rules_other {W : eval.query.world.World} {heap : eval.heap.Heap}
    {p : eval.outcome.Place} {reads : eval.query.table.IdSet} {n : ir.program.Node}
    (hn : W.ctx.program.exprs.nodes.val[p.expr.val]? = some n) (hU : ∀ a, n ≠ .Unique a)
    (hI : ∀ a, n ≠ .Index a) :
    eval.query.world.World.key_rules W heap p reads = ok (.Ok (), W, heap, reads) := by
  unfold eval.query.world.World.key_rules
  rw [s1_node_index W.ctx p n hn, bind_ok]
  cases n <;> first | rfl | exact absurd rfl (hU _) | exact absurd rfl (hI _)

open Lemma.Ir.Record in
/-- **`key_rules` at a `unique` or `index`** whose list is at the expression `u`. -/
theorem key_list_R {A : Annotations} {L : Limits} (E : Demand.Env w A L) {g : Nat → Nat}
    (hg : Grows g) (hK : KidsSpec nodes g) (hwe : WfExprs nodes)
    (hR : RecallFSpec nodes w wid g) {K : Nat} (hKF : KeyFit w A K) {T : List Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hc : WCtx nodes W.ctx w) (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T)
    (hcs : CellsSmall heap) {p : eval.outcome.Place} {Φ : Frame} {x l : Expr} {u : Usize}
    (hkl : keyList? x = some l) (hgπ : GoodP w A ⟨Φ, x⟩)
    (hnu : W.ctx.program.exprs.nodes.val[p.expr.val]? = some (.Unique u) ∨
      W.ctx.program.exprs.nodes.val[p.expr.val]? = some (.Index u))
    (hlp : PlaceRep nodes heap { p with expr := u } ⟨Φ, l⟩)
    {reads : eval.query.table.IdSet} {S : Place → Prop} (hS : PlacesOf ps reads S)
    (hroom : keyRulesF g K (load W heap ps) + 5 ≤ Usize.max) :
    eval.query.world.World.key_rules W heap p reads
      ⦃ KeyPost nodes w wid T W heap ps (keyRulesF g K (load W heap ps)) ⟨Φ, x⟩ S ⦄ := by
  have hF := grows_keyF hg K
  have hRg := grows_recF hg
  have hL0 : load W heap ps ≤ recF g (load W heap ps) := hRg.2 _
  have hl1E : recF g (load W heap ps) ≤ keyRulesF g K (load W heap ps) := le_iterate hF _ _
  unfold eval.query.world.World.key_rules
  rcases hnu with hn | hn <;> rw [s1_node_index W.ctx p _ hn, bind_ok] <;> dsimp only <;>
    try rw [key_rules_loop1_eq]
  all_goals
    step with hR W heap ps T { p with expr := u } ⟨Φ, l⟩ hw h hlp (by omega) as
      ⟨r, W1, heap1, ps1, hS1, hmem1, hl1, hok1, herr1, hfin1, hsm1⟩
    clear hfin1
    have hcs1 := hsm1 hcs
    cases r with
    | Err e =>
      obtain ⟨rfl, hu1⟩ := herr1 e rfl
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      refine ⟨ps1, hS1, hl1.trans hl1E, hcs1, fun h => (nomatch h), fun e' he' => ?_⟩
      injection he' with he'
      subst he'
      exact ⟨⟨Φ, l⟩, heapExtends_place hS1.1.ext hlp, hu1, l, hkl, Or.inl rfl⟩
    | Ok val =>
      obtain ⟨a, hra, hFa⟩ := hok1 val rfl
      rw [branch_ok', bind_ok]
      dsimp only
      have hnd1 := hS1.1.rep.table.2.1
      have hRa1 : recOf nodes W1 heap1 ps1 ⟨Φ, l⟩ = a := recOf_eq hnd1 hFa
      have hex : ARec.Rep w ⟨Φ, l⟩ a := finRec_exact hS1.1.rep hFa
      step with rep_is_top_spec hra.1 as ⟨b, hb⟩
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte]
        have htop : a.rep.isTop = true := (isTop_iff _).mpr (hb.mp hbt)
        have hcl1 : heap1.cells.val.length ≤ load W1 heap1 ps1 := by unfold load; omega
        have hts := recordRep_elems hra
        have hlen := recordRep_elems_le hra
        have hbd : (keyF g K)^[a.elems.length] (load W1 heap1 ps1) ≤
            keyRulesF g K (load W heap ps) :=
          (iterate_mono hF _ hl1).trans
            (iterate_le_iterate hF (show a.elems.length ≤ recF g (load W heap ps) by omega) _)
        have hKey : ∀ τ ∈ a.elems, ∀ J, ForceOut w τ (.val (.inst J)) →
            ∃ kps, keyPlaces w.ctx.prog J = some kps ∧ kps.length ≤ K :=
          fun τ hτ J hf => hKF Φ x l τ J hkl hgπ ((hex.elems τ).mpr (Or.inl hτ)) hf
        have hc1 : WCtx nodes W1.ctx w := hS1.1.ctx ▸ hc
        refine spec_mono (key_rules_loop_spec E hg hK hwe hc1 hS1.1.wf hS1.1.rep hcs1 val.elems
          hts hKey (placesOf_mono hS1.1.pre hS) (by omega)) ?_
        rintro ⟨r2, W2, heap2, reads2⟩ ⟨ps2, hS2, hl2, hcs2, hok2, herr2, hfn2⟩
        dsimp only at hS2 hl2 hcs2 hok2 herr2 hfn2 ⊢
        have hnd2 := hS2.1.rep.table.2.1
        obtain ⟨hF2, -⟩ := recOf_stable hS2.keepsR hS2.1.ext hS2.1.pre hnd1 hnd2 hFa
        have hRa : recOf nodes W2 heap2 ps2 ⟨Φ, l⟩ = a := recOf_eq hnd2 hF2
        refine ⟨ps2, hS1.trans hS2, hl2.trans hbd, hcs2, fun hO => ⟨fun l' hl' => ?_, ?_, ?_⟩,
          fun e he => ?_⟩
        · rw [hkl] at hl'
          cases hl'
          exact ⟨a, hF2⟩
        · refine placesOf_iff (hok2 hO) (fun σ => ?_)
          constructor
          · rintro (h | ⟨t, ht, hσ⟩)
            · exact Or.inl h
            · exact Or.inr ⟨l, hkl, by rw [hRa]; exact htop, by rw [hRa]; exact ⟨t, ht, hσ⟩⟩
          · rintro (h | ⟨l', hl', -, t, ht, hσ⟩)
            · exact Or.inl h
            · simp only [hkl, Option.some.injEq] at hl'
              subst hl'
              rw [hRa] at ht
              exact Or.inr ⟨t, ht, hσ⟩
        · intro l' hl' _ t ht e Ψ hte
          simp only [hkl, Option.some.injEq] at hl'
          subst hl'
          rw [hRa] at ht
          obtain ⟨a', ha'⟩ := hfn2 hO t ht e Ψ hte
          rw [recOf_eq hnd2 ha']
          exact finRec_exact hS2.1.rep ha'
        · obtain ⟨σ, hσ, hpe, hu⟩ := herr2 e he
          exact ⟨σ, hpe, hu, l, hkl, Or.inr ⟨by rw [hRa]; exact htop, by rw [hRa]; exact hσ⟩⟩
      · have hbf : b = false := by simpa using hbt
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, spec_ok]
        have hntop : a.rep.isTop = false := by
          cases e : a.rep.isTop
          · rfl
          · exact absurd (hb.mpr ((isTop_iff _).mp e)) hbt
        refine ⟨ps1, hS1, hl1.trans hl1E, hcs1, fun _ => ⟨fun l' hl' => ?_, ?_, ?_⟩,
          fun e he => (nomatch he)⟩
        · rw [hkl] at hl'
          cases hl'
          exact ⟨a, hFa⟩
        · refine placesOf_iff (placesOf_mono hS1.1.pre hS) (fun σ => ?_)
          constructor
          · exact Or.inl
          · rintro (h | ⟨l', hl', htop', -⟩)
            · exact h
            · simp only [hkl, Option.some.injEq] at hl'
              subst hl'
              rw [hRa1, hntop] at htop'
              cases htop'
        · intro l' hl' htop'
          simp only [hkl, Option.some.injEq] at hl'
          subst hl'
          rw [hRa1, hntop] at htop'
          cases htop'

open Lemma.Ir.Record in
/-- **`World::key_rules`**: on `Ok`, the list place of a `unique` or `index` finished, and the
reads `KeyRd` added; on `Err`, the list place or a pending element of it, not finished. -/
theorem key_rules_R {A : Annotations} {L : Limits} (E : Demand.Env w A L) {g : Nat → Nat}
    (hg : Grows g) (hK : KidsSpec nodes g) (hwe : WfExprs nodes)
    (hR : RecallFSpec nodes w wid g) {K : Nat} (hKF : KeyFit w A K) {T : List Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hc : WCtx nodes W.ctx w) (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T)
    (hcs : CellsSmall heap) {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π)
    (hgπ : GoodP w A π)
    {reads : eval.query.table.IdSet} {S : Place → Prop} (hS : PlacesOf ps reads S)
    (hroom : keyRulesF g K (load W heap ps) + 5 ≤ Usize.max) :
    eval.query.world.World.key_rules W heap p reads
      ⦃ KeyPost nodes w wid T W heap ps (keyRulesF g K (load W heap ps)) π S ⦄ := by
  obtain ⟨Φ, x⟩ := π
  obtain ⟨n, hn, hk⟩ := key_node hp.2
  have hN : W.ctx.program.exprs.nodes.val[p.expr.val]? = some n := hc.nodes ▸ hn
  rcases hk with ⟨u, l, rfl, rfl, hl⟩ | ⟨u, l, rfl, rfl, hl⟩ | ⟨hnone, hU, hI⟩
  · exact key_list_R E hg hK hwe hR hKF hc hw h hcs (l := l) rfl hgπ (Or.inl hN) ⟨hp.1, hl⟩ hS hroom
  · exact key_list_R E hg hK hwe hR hKF hc hw h hcs (l := l) rfl hgπ (Or.inr hN) ⟨hp.1, hl⟩ hS hroom
  · rw [key_rules_other hN hU hI, spec_ok]
    have hl0 : load W heap ps ≤ keyRulesF g K (load W heap ps) :=
      ((grows_recF hg).2 _).trans (le_iterate (grows_keyF hg K) _ _)
    refine ⟨ps, StpR.refl hw h, hl0, hcs, fun _ => ⟨fun l hl => ?_, ?_, fun l hl => ?_⟩,
      fun e he => (nomatch he)⟩
    · simp [hnone] at hl
    · refine placesOf_iff hS (fun σ => ?_)
      simp [KeyRd, hnone]
    · simp [hnone] at hl

open Lemma.Ir.Record in
/-- **The reads of `key_rules` are those of `keyReads`** at the map of the world, when the pending
elements of a `Top` list have exact records there (`forcedInsts_force`, from `ARec.Rep.insts`). -/
theorem keyRd_iff {R : Place → ARec} {π σ : Place} (hA : KeyExact w R π) :
    KeyRd w R π σ ↔ σ ∈ keyReads w R π := by
  unfold KeyRd keyReads
  cases hk : keyList? π.expr with
  | none => simp
  | some l =>
    by_cases ht : (R ⟨π.frame, l⟩).rep.isTop = true
    · simp only [ht, ↓reduceIte, List.mem_flatMap, Option.some.injEq, true_and, exists_eq_left']
      refine exists_congr fun t => and_congr_right fun hmem => ?_
      simp only [KeyReadsF, keyReadsOf, List.mem_append, List.mem_flatMap]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨J, kps, hf, hk', hσ⟩
        exact ⟨J, (forcedInsts_force (hA l hk ht t hmem)).mpr hf, by simp [hk', hσ]⟩
      · rintro ⟨J, hJ, hσ⟩
        cases hk' : keyPlaces w.ctx.prog J with
        | none => simp [hk'] at hσ
        | some kps =>
          exact ⟨J, kps, (forcedInsts_force (hA l hk ht t hmem)).mp hJ, hk', by simpa [hk'] using hσ⟩
    · simp [ht]

open Lemma.Ir.Record in
/-- **On `Ok`, the reads `key_rules` adds are `keyReads`** at the map of the world after it. -/
theorem keyPost_reads {T : List Key} {W0 : eval.query.world.World} {heap0 : eval.heap.Heap}
    {ps0 : List Place} {B : Nat} {π : Place} {S0 : Place → Prop}
    {q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.table.IdSet} (hq : KeyPost nodes w wid T W0 heap0 ps0 B π S0 q)
    (hO : q.1 = .Ok ()) : ∃ ps', StpR nodes w wid T W0 heap0 ps0 q.2.1 q.2.2.1 ps' ∧
      load q.2.1 q.2.2.1 ps' ≤ B ∧ CellsSmall q.2.2.1 ∧
      (∀ l, keyList? π.expr = some l → ∃ a, FinRec nodes q.2.1 q.2.2.1 ps' ⟨π.frame, l⟩ a) ∧
      PlacesOf ps' q.2.2.2 (fun σ => S0 σ ∨ σ ∈ keyReads w (recOf nodes q.2.1 q.2.2.1 ps') π) := by
  obtain ⟨ps', hS, hl, hcs, hok, -⟩ := hq
  obtain ⟨hfin, hrd, hex⟩ := hok hO
  exact ⟨ps', hS, hl, hcs, hfin, placesOf_iff hrd (fun σ => or_congr Iff.rfl (keyRd_iff hex))⟩

end Lemma.Link.QueryWorld
