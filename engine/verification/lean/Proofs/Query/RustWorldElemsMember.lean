module
public import Proofs.Query.RustWorldElemsPass
public import Proofs.Query.RustWorldGlobalRows
public import Proofs.Query.RustWorldGlobalApp
public import Proofs.Steps.GivenContext

/-! Part C9c of goal 5, run 2: **`member_elements`** (`world.rs`, `ElemFromE.member`) against
`memberSrc` (QueryRecord.lean): at `project e l ..`, for every instance that the set of outcomes of
the operand place `⟨π.frame, e⟩` holds, in order, the place of its member `l` (`memberPlace?`), when
its definition has the member; when that place is read (`rd`), it is recalled and the elements and
families of its record added. The operand place and the places recalled are finished
(`memberFin`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record

variable {nodes : List ir.program.Node} {w : World} {wid : Bool} {g : Nat → Nat}

/-! ## The places of the members -/

/-- The member places of the first `k` instances `Js` that are read (`rd`). -/
def MemAt (w : World) (Js : List Instance) (l : Nat) (rd : List Place) (k : Nat) (σ : Place) :
    Prop :=
  ∃ J ∈ Js.take k, memberPlace? w l J = some σ ∧ σ ∈ rd

theorem memAt_succ {Js : List Instance} {l : Nat} {rd : List Place} {k : Nat}
    (hk : k < Js.length) (σ : Place) :
    MemAt w Js l rd (k + 1) σ ↔
      MemAt w Js l rd k σ ∨ (memberPlace? w l Js[k] = some σ ∧ σ ∈ rd) := by
  unfold MemAt
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨J, hJ | rfl, h⟩
    · exact Or.inl ⟨J, hJ, h⟩
    · exact Or.inr h
  · rintro (⟨J, hJ, h⟩ | h)
    · exact ⟨J, Or.inl hJ, h⟩
    · exact ⟨_, Or.inr rfl, h⟩

/-- A turn that adds no place: the member place is none, or not read. -/
theorem memAt_succ_same {Js : List Instance} {l : Nat} {rd : List Place} {k : Nat}
    (hk : k < Js.length) (hn : ∀ σ, memberPlace? w l Js[k] = some σ → σ ∉ rd) (σ : Place) :
    MemAt w Js l rd (k + 1) σ ↔ MemAt w Js l rd k σ := by
  rw [memAt_succ hk σ]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact h
    · exact absurd h2 (hn σ h1)
  · exact Or.inl

/-- The places that `member_elements` at `π` finishes: the operand place and the member places
recalled. On `Err`, the place it gives is one of them. -/
noncomputable def memberFin (w : World) (R : Place → ARec) (π : Place) (rd : List Place) :
    List Place :=
  match π.expr with
  | .project e _ _ _ => ⟨π.frame, e⟩ :: memberSrc w R π rd
  | _ => []

/-- The id of a place of `ps` is in the set of the reads exactly when the place is read. -/
theorem read_id_iff {ps : List Place} {reads : eval.query.table.IdSet} {rd : List Place}
    (hP : PlacesOf ps reads (· ∈ rd)) (hnd : ps.Nodup) {xs : List Nat} (hxs : IdSetRep reads xs)
    {i : Nat} {σ : Place} (hi : ps[i]? = some σ) : i ∈ xs ↔ σ ∈ rd := by
  obtain ⟨ys, hys, hyl, hS⟩ := hP
  have e : ys = xs := hys.1.symm.trans hxs.1
  subst e
  rw [show σ ∈ rd ↔ _ from hS σ]
  constructor
  · exact fun h => ⟨i, h, hi⟩
  · rintro ⟨x, hx, hxσ⟩
    have hxl : x < ps.length := hyl x hx
    have hil : i < ps.length := (List.getElem?_eq_some_iff.mp hi).1
    have : x = i := (List.Nodup.getElem?_inj hxl hnd).mp (hxσ.trans hi.symm)
    rw [← this]
    exact hx

/-! ## The loop -/

/-- The fixed data of the loop of `member_elements`: from the world `W1` (the heap `heap1`, the
places `ps1`) after the operand place `lp` was recalled with the record `a`, whose instances are
`Js`; the load bound `B1` at the start; the label `lab` of the member; the reads `rd`; the elements
and families standing for `E0` and `F0` before it. -/
structure MemCtx where
  T : List Key
  W1 : eval.query.world.World
  heap1 : eval.heap.Heap
  ps1 : List Place
  B1 : Nat
  lp : Place
  a : ARec
  Js : List Instance
  lab : Nat
  rd : List Place
  E0 : Thunk → Prop
  F0 : Place → Prop

/-- The invariant of the loop of `member_elements` after `k` instances. -/
def MemInv (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat) (c : MemCtx)
    (ps : List Place) (Wk : eval.query.world.World) (hk : eval.heap.Heap)
    (ek : eval.query.world.Elems) (k : Nat) : Prop :=
  StpR nodes w wid c.T c.W1 c.heap1 c.ps1 Wk hk ps ∧ k ≤ c.Js.length ∧
    load Wk hk ps ≤ (elsStep g)^[k] c.B1 ∧ (CellsSmall c.heap1 → CellsSmall hk) ∧
    FinRec nodes Wk hk ps c.lp c.a ∧
    (∀ ρ, MemAt w c.Js c.lab c.rd k ρ → ∃ b, FinRec nodes Wk hk ps ρ b) ∧
    ThunksOf nodes hk ek.elems (fun t => c.E0 t ∨ ∃ ρ,
      MemAt w c.Js c.lab c.rd k ρ ∧ t ∈ (recOf nodes Wk hk ps ρ).elems) ∧
    PlacesOf ps ek.families (fun σ => c.F0 σ ∨ ∃ ρ,
      MemAt w c.Js c.lab c.rd k ρ ∧ σ ∈ (recOf nodes Wk hk ps ρ).families)

/-- The post of the loop of `member_elements`. -/
def MemPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat) (c : MemCtx)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems) : Prop :=
  ∃ ps', StpR nodes w wid c.T c.W1 c.heap1 c.ps1 q.2.1 q.2.2.1 ps' ∧
    load q.2.1 q.2.2.1 ps' ≤ (elsStep g)^[c.Js.length] c.B1 ∧
    (CellsSmall c.heap1 → CellsSmall q.2.2.1) ∧ FinRec nodes q.2.1 q.2.2.1 ps' c.lp c.a ∧
    (q.1 = .Ok () →
      (∀ ρ, MemAt w c.Js c.lab c.rd c.Js.length ρ → ∃ b, FinRec nodes q.2.1 q.2.2.1 ps' ρ b) ∧
      ThunksOf nodes q.2.2.1 q.2.2.2.elems (fun t => c.E0 t ∨ ∃ ρ,
        MemAt w c.Js c.lab c.rd c.Js.length ρ ∧ t ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).elems) ∧
      PlacesOf ps' q.2.2.2.families (fun σ => c.F0 σ ∨ ∃ ρ,
        MemAt w c.Js c.lab c.rd c.Js.length ρ ∧
          σ ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).families)) ∧
    (∀ e, q.1 = .Err e → ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧
      MemAt w c.Js c.lab c.rd c.Js.length σ)

/-- The post of a turn of the loop of `member_elements` from `k` instances. -/
def MemTurn (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat) (c : MemCtx)
    (k : Nat) (r : ControlFlow (eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems × Usize) ((core.result.Result Unit
      eval.outcome.Place) × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems)) : Prop :=
  match r with
  | .done y => MemPost nodes w wid g c y
  | .cont x' => (∃ ps, MemInv nodes w wid g c ps x'.1 x'.2.1 x'.2.2.1 x'.2.2.2.val) ∧
      c.Js.length - x'.2.2.2.val < c.Js.length - k

theorem memTurn_cont_of {c : MemCtx} {k : Nat} {W : eval.query.world.World}
    {h : eval.heap.Heap} {e : eval.query.world.Elems} {k' : Usize} (hk' : k'.val = k + 1)
    (hlt : k + 1 ≤ c.Js.length) (hi : ∃ ps, MemInv nodes w wid g c ps W h e (k + 1)) :
    MemTurn nodes w wid g c k (.cont (W, h, e, k')) := by
  refine ⟨?_, ?_⟩
  · show ∃ ps, MemInv nodes w wid g c ps W h e k'.val
    rw [hk']
    exact hi
  · show c.Js.length - k'.val < c.Js.length - k
    omega

/-- The invariant after `k` instances at a world after it, but the load. -/
theorem memInv_stable {c : MemCtx} {ps : List Place} {Wk : eval.query.world.World}
    {hk : eval.heap.Heap} {ek : eval.query.world.Elems} {k : Nat}
    (h : MemInv nodes w wid g c ps Wk hk ek k) {W' : eval.query.world.World}
    {h' : eval.heap.Heap} {ps' : List Place} (hS : StpR nodes w wid c.T Wk hk ps W' h' ps') :
    StpR nodes w wid c.T c.W1 c.heap1 c.ps1 W' h' ps' ∧ FinRec nodes W' h' ps' c.lp c.a ∧
    (∀ ρ, MemAt w c.Js c.lab c.rd k ρ → ∃ b, FinRec nodes W' h' ps' ρ b) ∧
    ThunksOf nodes h' ek.elems (fun t => c.E0 t ∨ ∃ ρ,
      MemAt w c.Js c.lab c.rd k ρ ∧ t ∈ (recOf nodes W' h' ps' ρ).elems) ∧
    PlacesOf ps' ek.families (fun σ => c.F0 σ ∨ ∃ ρ,
      MemAt w c.Js c.lab c.rd k ρ ∧ σ ∈ (recOf nodes W' h' ps' ρ).families) := by
  obtain ⟨hSk, -, -, -, hFa, hFin, hEk, hFk⟩ := h
  have hrk := hSk.1.rep
  obtain ⟨hFin', hrec'⟩ := fin_stable hrk hS (L := MemAt w c.Js c.lab c.rd k) hFin
  refine ⟨hSk.trans hS,
    (recOf_stable hS.keepsR hS.1.ext hS.1.pre hrk.table.2.1 hS.1.rep.table.2.1 hFa).1, hFin',
    ?_, ?_⟩
  · refine thunksOf_iff (thunksOf_mono hS.1.ext hEk) fun t => ?_
    exact or_congr Iff.rfl (passAt_congr (R := recOf nodes Wk hk ps)
      (R' := recOf nodes W' h' ps') (P := fun x => t ∈ x.elems) hrec').symm
  · refine placesOf_iff (placesOf_mono hS.1.pre hFk) fun σ => ?_
    exact or_congr Iff.rfl (passAt_congr (R := recOf nodes Wk hk ps)
      (R' := recOf nodes W' h' ps') (P := fun x => σ ∈ x.families) hrec').symm

/-- A turn that adds no place, at a world after it whose load grew by at most three. -/
theorem mem_skip (hg : Grows g) {c : MemCtx} {ps : List Place} {Wk : eval.query.world.World}
    {hk : eval.heap.Heap} {ek : eval.query.world.Elems} {k : Nat}
    (h : MemInv nodes w wid g c ps Wk hk ek k) (hkl : k < c.Js.length)
    {W' : eval.query.world.World} {h' : eval.heap.Heap} {ps' : List Place}
    (hS : StpR nodes w wid c.T Wk hk ps W' h' ps') (hl : load W' h' ps' ≤ load Wk hk ps + 3)
    (hcs : CellsSmall hk → CellsSmall h')
    (hn : ∀ σ, memberPlace? w c.lab c.Js[k] = some σ → σ ∉ c.rd) :
    MemInv nodes w wid g c ps' W' h' ek (k + 1) := by
  have hlk := h.2.2.1
  have hcsk := h.2.2.2.1
  obtain ⟨hS2, hFa, hFin, hE, hF⟩ := memInv_stable h hS
  have hiff := memAt_succ_same (w := w) (rd := c.rd) (l := c.lab) hkl hn
  have h4 := elsStep_ge hg ((elsStep g)^[k] c.B1)
  refine ⟨hS2, hkl, ?_, fun x => hcs (hcsk x), hFa, fun σ hσ => hFin σ ((hiff σ).mp hσ), ?_, ?_⟩
  · rw [Function.iterate_succ_apply']
    omega
  · exact thunksOf_iff hE fun t => or_congr Iff.rfl
      (exists_congr fun σ => and_congr (hiff σ).symm Iff.rfl)
  · exact placesOf_iff hF fun τ => or_congr Iff.rfl
      (exists_congr fun σ => and_congr (hiff σ).symm Iff.rfl)

/-- A turn of the loop of `member_elements`. -/
theorem mem_body_spec (hR : RecallFSpec nodes w wid g) (hg : Grows g) (hwe : WfExprs nodes)
    {ctx : eval.context.Ctx} (hc : WCtx nodes ctx w) {c : MemCtx}
    {reads : eval.query.table.IdSet} (hP : PlacesOf c.ps1 reads (· ∈ c.rd))
    {lu : Usize} (hl : NatRep lu c.lab) {js : alloc.vec.Vec Usize}
    (hjs : List.Forall₂ (fun (x : Usize) J => InstanceRep nodes c.heap1 x.val J) js.val c.Js)
    (hroom : 2 * (elsStep g)^[c.Js.length] c.B1 + 3 ≤ Usize.max)
    {ps : List Place} {Wk : eval.query.world.World} {hk : eval.heap.Heap}
    {ek : eval.query.world.Elems} {k : Usize} (h : MemInv nodes w wid g c ps Wk hk ek k.val) :
    eval.query.world.World.member_elements_loop.body reads ctx.program.exprs.nodes
      ctx.program.exprs.slots ctx.program.definitions ctx.program.measures ctx.program.root
      ctx.annotations ctx.tables ctx.request lu js Wk hk ek k ⦃ MemTurn nodes w wid g c k.val ⦄ := by
  have hSk := h.1
  have hkv := h.2.1
  have hlk := h.2.2.1
  have hcsk := h.2.2.2.1
  have hrk := hSk.1.rep
  have hwk := hSk.1.wf
  have hRf := grows_recF hg
  have hlen : js.val.length = c.Js.length := hjs.length_eq
  have hBf : ∀ j, j ≤ c.Js.length → (elsStep g)^[j] c.B1 ≤ (elsStep g)^[c.Js.length] c.B1 :=
    fun j hj => iterate_le_iterate (grows_elsStep hg) hj _
  have hck : hk.cells.val.length + ps.length ≤ load Wk hk ps := by unfold load; omega
  have hctx : (⟨⟨⟨ctx.program.exprs.nodes, ctx.program.exprs.slots⟩, ctx.program.definitions,
      ctx.program.measures, ctx.program.root⟩, ctx.annotations, ctx.tables, ctx.request⟩ :
      eval.context.Ctx) = ctx := rfl
  unfold eval.query.world.World.member_elements_loop.body
  dsimp only
  split_ifs with hlt
  · have hkl : k.val < c.Js.length := by scalar_tac
    have hkm : k.val + 1 ≤ Usize.max := by scalar_tac
    have hkl' : k.val < js.val.length := by omega
    obtain ⟨u, hu⟩ : ∃ u, js.val[k.val]? = some u := ⟨_, List.getElem?_eq_getElem hkl'⟩
    have hJ1 : InstanceRep nodes c.heap1 u.val c.Js[k.val] := by
      have h1 := (List.forall₂_iff_get.mp hjs).2 k.val hkl' hkl
      have hu' : js.val[k.val] = u := (List.getElem?_eq_some_iff.mp hu).2
      simpa [hu'] using h1
    have hJ : InstanceRep nodes hk u.val c.Js[k.val] := heapExtends_instance hSk.1.ext hJ1
    have hB1 := hBf (k.val + 1) hkl
    have h4 := elsStep_ge hg ((elsStep g)^[k.val] c.B1)
    have hit1 : (elsStep g)^[k.val + 1] c.B1 = elsStep g ((elsStep g)^[k.val] c.B1) :=
      Function.iterate_succ_apply' _ _ _
    rw [vec_index_ok hu, bind_ok]
    step with gv_instance_definition hJ as ⟨d, hd⟩
    rw [hctx]
    step with given_member hc.agree.prog hc.agree.tables d lu as ⟨o, ho⟩
    rw [hd.1, hl.1] at ho
    cases hm : memberOf? w c.Js[k.val] c.lab with
    | none =>
      have ho' : o = none := by
        unfold memberOf? at hm
        cases hD : w.ctx.prog.definitions[c.Js[k.val].definition]? with
        | none => rw [hD] at ho; exact ho
        | some D =>
          rw [hD] at ho hm
          simp only [Option.bind_some] at hm
          dsimp only at ho
          rw [hm] at ho
          exact ho
      subst ho'
      dsimp only
      step as ⟨k', hk'⟩
      have hn : ∀ σ, memberPlace? w c.lab c.Js[k.val] = some σ → σ ∉ c.rd := by
        intro σ hσ
        simp [memberPlace?, hm] at hσ
      exact memTurn_cont_of hk' hkl ⟨ps, mem_skip hg h hkl (StpR.refl hwk hrk) (by omega) id hn⟩
    | some md =>
      obtain ⟨m, rfl, hmr⟩ : ∃ m, o = some m ∧ MemberRep ctx.program.exprs.nodes.val m md := by
        unfold memberOf? at hm
        cases hD : w.ctx.prog.definitions[c.Js[k.val].definition]? with
        | none => rw [hD] at hm; simp at hm
        | some D =>
          rw [hD] at ho hm
          simp only [Option.bind_some] at hm
          dsimp only at ho
          rw [hm] at ho
          exact ho
      rw [← hc.nodes] at hmr
      dsimp only
      obtain ⟨fid, hk1, emk, hG1, hfr⟩ := make_frame_step hwe hwk (by omega) hJ
        (o := some lu) (ol := some c.lab) hl
      obtain ⟨fid', hk1', emk', -, -, -, -, hsm⟩ := gv_make_frame_small
        (Lemma.Machine.gvInternAt_of hwe) hwk (by omega) hJ (o := some lu) (ol := some c.lab) hl
      rw [emk] at emk'
      simp only [Result.ok.injEq, Prod.mk.injEq] at emk'
      obtain ⟨rfl, rfl⟩ := emk'
      have emp : eval.cells.member_place hk u lu m.expr = ok (⟨fid, m.expr⟩, hk1) := by
        unfold eval.cells.member_place
        rw [emk, bind_ok]
        rfl
      rw [emp, bind_ok]
      have hσ : memberPlace? w c.lab c.Js[k.val] =
          some ⟨c.Js[k.val].frame c.lab, md.expr⟩ := by
        simp [memberPlace?, hm]
      have hpσ : PlaceRep nodes hk1 ⟨fid, m.expr⟩ ⟨c.Js[k.val].frame c.lab, md.expr⟩ :=
        ⟨hfr, hmr.2.2.2⟩
      obtain ⟨hS1, hl1⟩ := stpR_heap hrk hG1
      have hr1 := hS1.1.rep
      have hw1 := hS1.1.wf
      step with id_R hwe hw1 hr1 hpσ (by omega) as ⟨pid, Wp, psp, hSp, hpid, hlp⟩
      have hS1p := hS1.trans hSp
      have hP' : PlacesOf psp reads (· ∈ c.rd) := placesOf_mono (hSk.trans hS1p).1.pre hP
      obtain ⟨xs, hxs, -, -⟩ := hP
      step with idSet_contains_spec hxs pid as ⟨b, hb⟩
      have hiff := read_id_iff hP' hSp.1.rep.table.2.1 hxs hpid
      by_cases hrd : (⟨c.Js[k.val].frame c.lab, md.expr⟩ : Place) ∈ c.rd
      · have hbt : b = true := by rw [hb]; exact decide_eq_true (hiff.mpr hrd)
        simp only [hbt, ↓reduceIte]
        have hrec : recF g (load Wp hk1 psp) ≤ (elsStep g)^[k.val + 1] c.B1 := by
          rw [hit1]
          exact hRf.1 (by omega)
        step with hR Wp hk1 psp c.T _ _ hSp.1.wf hSp.1.rep hpσ (by omega)
          as ⟨r, W2, h2, ps2, hS2, hm2, hl2, hok2, herr2, hfo2, hcs2⟩
        have hS02 := hSk.trans (hS1p.trans hS2)
        have hmem : MemAt w c.Js c.lab c.rd c.Js.length ⟨c.Js[k.val].frame c.lab, md.expr⟩ := by
          refine ⟨c.Js[k.val], ?_, hσ, hrd⟩
          rw [List.take_length]
          exact List.getElem_mem hkl
        cases r with
        | Err e =>
          obtain ⟨rfl, hu2⟩ := herr2 _ rfl
          rw [branch_err', bind_ok]
          simp only [from_residual_err', bind_ok, spec_ok]
          refine ⟨ps2, hS02, ?_, fun x => hcs2 (hsm (hcsk x)), ?_, fun hc => by simp at hc, ?_⟩
          · show load W2 h2 ps2 ≤ _
            omega
          · exact (memInv_stable h (hS1p.trans hS2)).2.1
          intro e' he'
          have he : (⟨fid, m.expr⟩ : eval.outcome.Place) = e' := by simpa using he'
          subst he
          exact ⟨_, heapExtends_place hS2.1.ext hpσ, hu2, hmem⟩
        | Ok val =>
          obtain ⟨a2, hra2, hF2⟩ := hok2 val rfl
          rw [branch_ok', bind_ok]
          obtain ⟨-, hFa2, hFin2, hE2, hFm2⟩ := memInv_stable h (hS1p.trans hS2)
          have hR2 : recOf nodes W2 h2 ps2 ⟨c.Js[k.val].frame c.lab, md.expr⟩ = a2 :=
            recOf_eq hS2.1.rep.table.2.1 hF2
          have hc2 : h2.cells.val.length + ps2.length ≤ load W2 h2 ps2 := by unfold load; omega
          step with elems_add_spec hE2 hFm2 hra2 (by omega) (by omega) as ⟨el2, hE3, hF3⟩
          step as ⟨k', hk'⟩
          refine memTurn_cont_of hk' hkl ⟨ps2, hS02, hkl, by omega,
            fun x => hcs2 (hsm (hcsk x)), hFa2, fun σ hσ' => ?_, ?_, ?_⟩
          · rcases (memAt_succ hkl σ).mp hσ' with hσ' | ⟨hσ', -⟩
            · exact hFin2 σ hσ'
            · rw [hσ] at hσ'
              cases hσ'
              exact ⟨a2, hF2⟩
          · refine thunksOf_iff hE3 fun t => ?_
            rw [or_assoc]
            refine or_congr Iff.rfl ?_
            constructor
            · rintro (⟨σ, hσ', ht⟩ | ht)
              · exact ⟨σ, (memAt_succ hkl σ).mpr (Or.inl hσ'), ht⟩
              · exact ⟨_, (memAt_succ hkl _).mpr (Or.inr ⟨hσ, hrd⟩), by rw [hR2]; exact ht⟩
            · rintro ⟨σ, hσ', ht⟩
              rcases (memAt_succ hkl σ).mp hσ' with hσ' | ⟨hσ', -⟩
              · exact Or.inl ⟨σ, hσ', ht⟩
              · rw [hσ] at hσ'
                cases hσ'
                rw [hR2] at ht
                exact Or.inr ht
          · refine placesOf_iff hF3 fun τ => ?_
            rw [or_assoc]
            refine or_congr Iff.rfl ?_
            constructor
            · rintro (⟨σ, hσ', ht⟩ | ht)
              · exact ⟨σ, (memAt_succ hkl σ).mpr (Or.inl hσ'), ht⟩
              · exact ⟨_, (memAt_succ hkl _).mpr (Or.inr ⟨hσ, hrd⟩), by rw [hR2]; exact ht⟩
            · rintro ⟨σ, hσ', ht⟩
              rcases (memAt_succ hkl σ).mp hσ' with hσ' | ⟨hσ', -⟩
              · exact Or.inl ⟨σ, hσ', ht⟩
              · rw [hσ] at hσ'
                cases hσ'
                rw [hR2] at ht
                exact Or.inr ht
      · have hbf : b = false := by rw [hb]; exact decide_eq_false (fun x => hrd (hiff.mp x))
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        step as ⟨k', hk'⟩
        have hn : ∀ σ, memberPlace? w c.lab c.Js[k.val] = some σ → σ ∉ c.rd := by
          intro σ hσ'
          rw [hσ] at hσ'
          cases hσ'
          exact hrd
        exact memTurn_cont_of hk' hkl ⟨psp, mem_skip hg h hkl hS1p (by omega) hsm hn⟩
  · simp only [spec_ok]
    have hke : k.val = c.Js.length := by scalar_tac
    obtain ⟨-, -, -, -, hFa, hFin, hE, hF⟩ := h
    rw [hke] at hFin hE hF hlk
    exact ⟨ps, hSk, hlk, hcsk, hFa, fun _ => ⟨hFin, hE, hF⟩, fun e he => nomatch he⟩

/-- **The loop of `member_elements`.** -/
theorem mem_loop_spec (hR : RecallFSpec nodes w wid g) (hg : Grows g) (hwe : WfExprs nodes)
    {ctx : eval.context.Ctx} (hc : WCtx nodes ctx w) {c : MemCtx}
    {reads : eval.query.table.IdSet} (hP : PlacesOf c.ps1 reads (· ∈ c.rd))
    {lu : Usize} (hl : NatRep lu c.lab) {js : alloc.vec.Vec Usize}
    (hjs : List.Forall₂ (fun (x : Usize) J => InstanceRep nodes c.heap1 x.val J) js.val c.Js)
    (hroom : 2 * (elsStep g)^[c.Js.length] c.B1 + 3 ≤ Usize.max)
    (x : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Usize)
    (hx : ∃ ps, MemInv nodes w wid g c ps x.1 x.2.1 x.2.2.1 x.2.2.2.val) :
    eval.query.world.World.member_elements_loop x.1 x.2.1 reads x.2.2.1 ctx.program.exprs.nodes
      ctx.program.exprs.slots ctx.program.definitions ctx.program.measures ctx.program.root
      ctx.annotations ctx.tables ctx.request lu js x.2.2.2 ⦃ MemPost nodes w wid g c ⦄ := by
  unfold eval.query.world.World.member_elements_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Usize) =>
      c.Js.length - q.2.2.2.val)
    (inv := fun q => ∃ ps, MemInv nodes w wid g c ps q.1 q.2.1 q.2.2.1 q.2.2.2.val)
  · rintro ⟨Wk, hk, ek, k⟩ ⟨ps, h⟩
    dsimp only
    refine spec_mono (mem_body_spec hR hg hwe hc hP hl hjs hroom h) ?_
    rintro (y | y) hr <;> exact hr
  · exact hx

/-! ## `member_elements` -/

/-- The operand and the label of a projection. -/
def projKind : Expr → Option (Expr × Nat)
  | .project e l _ _ => some (e, l)
  | _ => none

/-- The operand and the label of the node of a projection. -/
def projNode : ir.program.Node → Option (Usize × Usize)
  | .Project j u _ _ => some (j, u)
  | _ => none

theorem projNode_of_expr {i : Nat} {x : Expr} (hx : ExprRep nodes i x) :
    ∃ n, nodes[i]? = some n ∧ ((projKind x = none ∧ projNode n = none) ∨
      ∃ e l j u, projKind x = some (e, l) ∧ projNode n = some (j, u) ∧
        ExprRep nodes j.val e ∧ NatRep u l) := by
  cases hx <;> refine ⟨_, by assumption, ?_⟩ <;>
    first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr ⟨_, _, _, _, rfl, rfl, by assumption, by assumption⟩

theorem memberSrc_of_kind {R : Place → ARec} {π : Place} {rd : List Place} {e : Expr} {l : Nat}
    (h : projKind π.expr = some (e, l)) :
    memberSrc w R π rd =
      ((R ⟨π.frame, e⟩).rep.parts.insts.filterMap (memberPlace? w l)).filter
        fun p => decide (p ∈ rd) := by
  obtain ⟨Φ, x⟩ := π
  cases x <;> simp only [projKind, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem memberFin_of_kind {R : Place → ARec} {π : Place} {rd : List Place} {e : Expr} {l : Nat}
    (h : projKind π.expr = some (e, l)) :
    memberFin w R π rd = ⟨π.frame, e⟩ :: memberSrc w R π rd := by
  obtain ⟨Φ, x⟩ := π
  cases x <;> simp only [projKind, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem memberSrc_of_none {R : Place → ARec} {π : Place} {rd : List Place}
    (h : projKind π.expr = none) : memberSrc w R π rd = [] := by
  obtain ⟨Φ, x⟩ := π
  cases x <;> simp_all [projKind, memberSrc]

theorem memberFin_of_none {R : Place → ARec} {π : Place} {rd : List Place}
    (h : projKind π.expr = none) : memberFin w R π rd = [] := by
  obtain ⟨Φ, x⟩ := π
  cases x <;> simp_all [projKind, memberFin]

/-- The rest of `member_elements` once the node is known: the operand `j`, the label `u`. -/
def memCore (self : eval.query.world.World) (heap : eval.heap.Heap) (pi : eval.outcome.Place)
    (reads : eval.query.table.IdSet) (el : eval.query.world.Elems) (j u : Usize) :
    Result ((core.result.Result Unit eval.outcome.Place) ×
      eval.query.world.World × eval.heap.Heap × eval.query.world.Elems) := do
  let (r, self1, heap1) ← eval.query.world.World.rep self heap { pi with expr := j }
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let js ← eval.query.world.insts_of heap1 val
    eval.query.world.World.member_elements_loop self1 heap1 reads el
      self.ctx.program.exprs.nodes self.ctx.program.exprs.slots
      self.ctx.program.definitions self.ctx.program.measures
      self.ctx.program.root self.ctx.annotations self.ctx.tables
      self.ctx.request u js 0#usize
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame eval.outcome.Place) residual
    ok (r1, self1, heap1, el)

theorem member_elements_none {self : eval.query.world.World} {heap : eval.heap.Heap}
    {pi : eval.outcome.Place} {reads : eval.query.table.IdSet} {el : eval.query.world.Elems}
    {n : ir.program.Node} (hn : self.ctx.program.exprs.nodes.val[pi.expr.val]? = some n)
    (hb : projNode n = none) :
    eval.query.world.World.member_elements self heap pi reads el =
      ok (core.result.Result.Ok (), self, heap, el) := by
  unfold eval.query.world.World.member_elements
  rw [s1_node_index self.ctx pi n hn, bind_ok]
  cases n <;> simp_all [projNode]

theorem member_elements_some {self : eval.query.world.World} {heap : eval.heap.Heap}
    {pi : eval.outcome.Place} {reads : eval.query.table.IdSet} {el : eval.query.world.Elems}
    {n : ir.program.Node} {j u : Usize}
    (hn : self.ctx.program.exprs.nodes.val[pi.expr.val]? = some n)
    (hb : projNode n = some (j, u)) :
    eval.query.world.World.member_elements self heap pi reads el =
      memCore self heap pi reads el j u := by
  unfold eval.query.world.World.member_elements
  rw [s1_node_index self.ctx pi n hn, bind_ok]
  cases n <;> simp only [projNode, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rfl

/-- **`member_elements`** (`ElemFromE.member`): at `project e l ..`, the operand place recalled and
finished; for every instance of its set of outcomes, in order, the place of its member `l`, when it
has one and it is read (`rd`), recalled and finished, the elements and families of its record added
(`memberSrc`); on `Err`, one of these (`memberFin`), not finished. -/
theorem member_elements_R (hR : RecallFSpec nodes w wid g) (hg : Grows g) (hwe : WfExprs nodes)
    {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hc : WCtx nodes W.ctx w) (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π)
    {reads : eval.query.table.IdSet} {rd : List Place} (hrd : PlacesOf ps reads (· ∈ rd))
    {el : eval.query.world.Elems} {E0 : Thunk → Prop} {F0 : Place → Prop}
    (hE : ThunksOf nodes heap el.elems E0) (hF : PlacesOf ps el.families F0)
    (hroom : 2 * elsF g (load W heap ps) + 3 ≤ Usize.max) :
    eval.query.world.World.member_elements W heap p reads el ⦃ ElemsPost nodes w wid T W heap ps
      (elsF g (load W heap ps)) (fun R => memberFin w R π rd) (fun R => memberSrc w R π rd) E0 F0
      (fun R σ => σ ∈ memberFin w R π rd) ⦄ := by
  have hN : W.ctx.program.exprs.nodes.val = nodes := hc.nodes.symm
  obtain ⟨n, hn, hcase⟩ := projNode_of_expr hp.2
  have hRf := grows_recF hg
  have hre : recF g (load W heap ps) ≤ elsF g (load W heap ps) :=
    le_elsF hg (k := 0) (Nat.zero_le _)
  rcases hcase with ⟨hk, hb⟩ | ⟨e, l, j, u, hk, hb, he, hl⟩
  · rw [member_elements_none (hN ▸ hn) hb, spec_ok]
    refine ⟨ps, StpR.refl hw h, ((grows_elsF hg).2 _), id, fun _ => ⟨?_, ?_, ?_⟩,
      fun e he => nomatch he⟩
    · simp [memberFin_of_none hk]
    · exact thunksOf_iff hE fun t => by simp [memberSrc_of_none hk]
    · exact placesOf_iff hF fun σ => by simp [memberSrc_of_none hk]
  · rw [member_elements_some (hN ▸ hn) hb]
    unfold memCore
    have hp1 : PlaceRep nodes heap { p with expr := j } ⟨π.frame, e⟩ := ⟨hp.1, he⟩
    step with rep_F hR hw h hp1 (by omega)
      as ⟨r, W1, heap1, ps1, hS1, hm1, hl1, hok1, herr1, hfo1, hcs1⟩
    cases r with
    | Err e' =>
      obtain ⟨rfl, hu⟩ := herr1 _ rfl
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      refine ⟨ps1, hS1, hl1.trans hre, hcs1, fun hc => by simp at hc, fun e2 he2 => ?_⟩
      have he' : { p with expr := j } = e2 := by simpa using he2
      subst he'
      refine ⟨⟨π.frame, e⟩, heapExtends_place hS1.1.ext hp1, hu, ?_⟩
      show _ ∈ memberFin w _ π rd
      rw [memberFin_of_kind hk]
      exact List.mem_cons_self
    | Ok val =>
      obtain ⟨a, hra, hFa⟩ := hok1 val rfl
      rw [branch_ok', bind_ok]
      dsimp only
      step with insts_of_spec hra as ⟨js, hjs, hjl⟩
      have hw1 : WfHeap nodes heap1 := hS1.1.wf
      have hr1 : WorldRep nodes heap1 W1 w wid ps1 T := hS1.1.rep
      have hlen : a.rep.parts.insts.length ≤ recF g (load W heap ps) := by
        have := hjs.length_eq
        have : heap1.cells.val.length ≤ load W1 heap1 ps1 := by unfold load; omega
        omega
      have hit : (elsStep g)^[a.rep.parts.insts.length] (recF g (load W heap ps)) ≤
          elsF g (load W heap ps) := le_elsF hg hlen
      refine spec_mono (mem_loop_spec (c := ⟨T, W1, heap1, ps1, recF g (load W heap ps),
        ⟨π.frame, e⟩, a, a.rep.parts.insts, l, rd, E0, F0⟩) hR hg hwe hc
        (placesOf_mono hS1.1.pre hrd) hl hjs (by dsimp only; omega)
        (W1, heap1, el, 0#usize) ⟨ps1, StpR.refl hw1 hr1, Nat.zero_le _, hl1, id, hFa,
          fun ρ hρ => ?_, ?_, ?_⟩) ?_
      · obtain ⟨J, hJ, -⟩ := hρ
        simp at hJ
      · refine thunksOf_iff (thunksOf_mono hS1.1.ext hE) fun t => ?_
        simp [MemAt]
      · refine placesOf_iff (placesOf_mono hS1.1.pre hF) fun σ => ?_
        simp [MemAt]
      · rintro q ⟨ps', hS, hl', hcs, hFa', hok, herr⟩
        have hRa : recOf nodes q.2.1 q.2.2.1 ps' ⟨π.frame, e⟩ = a :=
          recOf_eq hS.1.rep.table.2.1 hFa'
        have hsrc : ∀ σ, σ ∈ memberSrc w (recOf nodes q.2.1 q.2.2.1 ps') π rd ↔
            MemAt w a.rep.parts.insts l rd a.rep.parts.insts.length σ := by
          intro σ
          rw [memberSrc_of_kind hk, hRa]
          simp only [MemAt, List.take_length, List.mem_filter, List.mem_filterMap,
            decide_eq_true_eq]
          constructor
          · rintro ⟨⟨J, hJ, h1⟩, h2⟩
            exact ⟨J, hJ, h1, h2⟩
          · rintro ⟨J, hJ, h1, h2⟩
            exact ⟨⟨J, hJ, h1⟩, h2⟩
        have hfin := memberFin_of_kind (w := w) (R := recOf nodes q.2.1 q.2.2.1 ps') (rd := rd) hk
        refine ⟨ps', hS1.trans hS, hl'.trans hit, fun x => hcs (hcs1 x), fun hq1 => ?_,
          fun e2 he2 => ?_⟩
        · obtain ⟨hFin, hE', hF'⟩ := hok hq1
          refine ⟨fun σ hσ => ?_, thunksOf_iff hE' fun t => ?_, placesOf_iff hF' fun σ => ?_⟩
          · change σ ∈ memberFin w (recOf nodes q.2.1 q.2.2.1 ps') π rd at hσ
            rw [hfin] at hσ
            rcases List.mem_cons.mp hσ with rfl | hσ
            · exact ⟨a, hFa'⟩
            · exact hFin σ ((hsrc σ).mp hσ)
          · exact or_congr Iff.rfl
              ⟨fun ⟨ρ, h1, h2⟩ => ⟨ρ, (hsrc ρ).mpr h1, h2⟩, fun ⟨ρ, h1, h2⟩ => ⟨ρ, (hsrc ρ).mp h1, h2⟩⟩
          · exact or_congr Iff.rfl
              ⟨fun ⟨ρ, h1, h2⟩ => ⟨ρ, (hsrc ρ).mpr h1, h2⟩, fun ⟨ρ, h1, h2⟩ => ⟨ρ, (hsrc ρ).mp h1, h2⟩⟩
        · obtain ⟨σ, h1, h2, h3⟩ := herr e2 he2
          refine ⟨σ, h1, h2, ?_⟩
          show σ ∈ memberFin w (recOf nodes q.2.1 q.2.2.1 ps') π rd
          rw [hfin]
          exact List.mem_cons_of_mem _ ((hsrc σ).mpr h3)

end Lemma.Link.QueryWorld
