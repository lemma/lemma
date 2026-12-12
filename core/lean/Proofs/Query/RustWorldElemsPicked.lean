module
public import Proofs.Query.RustWorldElemsEnd

/-! Part C9c of goal 5, run 1: **`picked_elements`** (`world.rs`; `ElemFromE.picked`) against
`pickedSrc` (QueryRecord.lean): at an expression that picks from a list `l` (`Expr.picksFrom?`),
when the record of the list place is `Top`, the elements and families of the record of every
pending element of it added. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record

variable {nodes : List ir.program.Node} {w : World} {wid : Bool} {g : Nat → Nat}

/-! ## The loop -/

/-- The rest of a turn of the loop of `picked_elements` once the element is pending at `p`. -/
def pickRecall (self : eval.query.world.World) (heap : eval.heap.Heap)
    (el : eval.query.world.Elems) (k : Usize) (p : eval.outcome.Place) :
    Result (ControlFlow (eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems × Usize) ((core.result.Result Unit
      eval.outcome.Place) × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems)) := do
  let (r, self1, heap1) ← eval.query.world.World.recall self heap p
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let el1 ← eval.query.world.Elems.add el val
    let k1 ← k + 1#usize
    ok (cont (self1, heap1, el1, k1))
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame eval.outcome.Place) residual
    ok (done (r1, self1, heap1, el))

/-- The body of the loop of `picked_elements`. -/
def pickBody (is : eval.query.table.IdSet) (self : eval.query.world.World)
    (heap : eval.heap.Heap) (el : eval.query.world.Elems) (k : Usize) :
    Result (ControlFlow (eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems × Usize) ((core.result.Result Unit
      eval.outcome.Place) × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems)) := do
  let i := alloc.vec.Vec.len is.items
  if k < i
  then
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) is.items k
    let o ← eval.query.world.pending_place heap i1
    match o with
    | none => let k1 ← k + 1#usize
              ok (cont (self, heap, el, k1))
    | some p => pickRecall self heap el k p
  else ok (done (core.result.Result.Ok (), self, heap, el))

theorem pickBody_eq (is : eval.query.table.IdSet) (self : eval.query.world.World)
    (heap : eval.heap.Heap) (el : eval.query.world.Elems) (k : Usize) :
    eval.query.world.World.picked_elements_loop.body is self heap el k =
      pickBody is self heap el k := rfl

theorem pendingPlaces_take_succ {ts : List Thunk} {k : Nat} (hk : k < ts.length) :
    pendingPlaces (ts.take (k + 1)) = pendingPlaces (ts.take k) ++ (pendingPlace ts[k]).toList := by
  unfold pendingPlaces
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.filterMap_append]
  cases h : pendingPlace ts[k] <;> simp [h]

theorem exists_mem_congr {R R' : Place → ARec} {L : List Place} (he : ∀ ρ ∈ L, R' ρ = R ρ)
    (P : ARec → Prop) : (∃ ρ ∈ L, P (R' ρ)) ↔ ∃ ρ ∈ L, P (R ρ) := by
  constructor
  · rintro ⟨ρ, hm, hp⟩
    exact ⟨ρ, hm, he ρ hm ▸ hp⟩
  · rintro ⟨ρ, hm, hp⟩
    exact ⟨ρ, hm, (he ρ hm).symm ▸ hp⟩

/-- The fixed data of the loop of `picked_elements`: from the world `W1` after the list place
`lp` was recalled with the record `a`, whose elements the loop walks. -/
structure PickCtx where
  T : List Key
  W1 : eval.query.world.World
  heap1 : eval.heap.Heap
  ps1 : List Place
  B1 : Nat
  lp : Place
  a : ARec
  E0 : Thunk → Prop
  F0 : Place → Prop

/-- The invariant of the loop of `picked_elements` after `k` elements. -/
def PickInvP (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat) (c : PickCtx)
    (ps : List Place) (Wk : eval.query.world.World) (hk : eval.heap.Heap)
    (ek : eval.query.world.Elems) (k : Nat) : Prop :=
  StpR nodes w wid c.T c.W1 c.heap1 c.ps1 Wk hk ps ∧ k ≤ c.a.elems.length ∧
    load Wk hk ps ≤ (elsStep g)^[k] c.B1 ∧ (CellsSmall c.heap1 → CellsSmall hk) ∧
    FinRec nodes Wk hk ps c.lp c.a ∧
    (∀ ρ ∈ pendingPlaces (c.a.elems.take k), ∃ b, FinRec nodes Wk hk ps ρ b) ∧
    ThunksOf nodes hk ek.elems (fun t => c.E0 t ∨
      ∃ ρ ∈ pendingPlaces (c.a.elems.take k), t ∈ (recOf nodes Wk hk ps ρ).elems) ∧
    PlacesOf ps ek.families (fun σ => c.F0 σ ∨
      ∃ ρ ∈ pendingPlaces (c.a.elems.take k), σ ∈ (recOf nodes Wk hk ps ρ).families)

/-- The post of the loop of `picked_elements`. -/
def PickPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat) (c : PickCtx)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems) : Prop :=
  ∃ ps', StpR nodes w wid c.T c.W1 c.heap1 c.ps1 q.2.1 q.2.2.1 ps' ∧
    load q.2.1 q.2.2.1 ps' ≤ (elsStep g)^[c.a.elems.length] c.B1 ∧
    (CellsSmall c.heap1 → CellsSmall q.2.2.1) ∧ FinRec nodes q.2.1 q.2.2.1 ps' c.lp c.a ∧
    (q.1 = .Ok () →
      (∀ σ ∈ pendingPlaces c.a.elems, ∃ b, FinRec nodes q.2.1 q.2.2.1 ps' σ b) ∧
      ThunksOf nodes q.2.2.1 q.2.2.2.elems (fun t => c.E0 t ∨
        ∃ ρ ∈ pendingPlaces c.a.elems, t ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).elems) ∧
      PlacesOf ps' q.2.2.2.families (fun σ => c.F0 σ ∨
        ∃ ρ ∈ pendingPlaces c.a.elems, σ ∈ (recOf nodes q.2.1 q.2.2.1 ps' ρ).families)) ∧
    (∀ e, q.1 = .Err e → ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧
      σ ∈ pendingPlaces c.a.elems)

/-- The post of a turn of the loop of `picked_elements` from `k` elements. -/
def PickTurn (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat) (c : PickCtx)
    (k : Nat) (r : ControlFlow (eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems × Usize) ((core.result.Result Unit
      eval.outcome.Place) × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.Elems)) : Prop :=
  match r with
  | .done y => PickPost nodes w wid g c y
  | .cont x' => (∃ ps, PickInvP nodes w wid g c ps x'.1 x'.2.1 x'.2.2.1 x'.2.2.2.val) ∧
      c.a.elems.length - x'.2.2.2.val < c.a.elems.length - k

theorem pickTurn_cont_of {c : PickCtx} {k : Nat} {W : eval.query.world.World}
    {h : eval.heap.Heap} {e : eval.query.world.Elems} {k' : Usize} (hk' : k'.val = k + 1)
    (hlt : k + 1 ≤ c.a.elems.length) (hi : ∃ ps, PickInvP nodes w wid g c ps W h e (k + 1)) :
    PickTurn nodes w wid g c k (.cont (W, h, e, k')) := by
  refine ⟨?_, ?_⟩
  · show ∃ ps, PickInvP nodes w wid g c ps W h e k'.val
    rw [hk']
    exact hi
  · show c.a.elems.length - k'.val < c.a.elems.length - k
    omega

theorem pickTurn_err {c : PickCtx} {k : Nat} {W : eval.query.world.World} {h : eval.heap.Heap}
    {e : eval.query.world.Elems} {pl : eval.outcome.Place} {ps' : List Place} {π : Place}
    (hS : StpR nodes w wid c.T c.W1 c.heap1 c.ps1 W h ps')
    (hl : load W h ps' ≤ (elsStep g)^[c.a.elems.length] c.B1)
    (hcs : CellsSmall c.heap1 → CellsSmall h) (hFa : FinRec nodes W h ps' c.lp c.a)
    (hp : PlaceRep nodes h pl π) (hu : Unfin W ps' π) (hm : π ∈ pendingPlaces c.a.elems) :
    PickTurn nodes w wid g c k (.done (.Err pl, W, h, e)) := by
  refine ⟨ps', hS, hl, hcs, hFa, ?_, ?_⟩
  · intro hc
    simp at hc
  · intro e' he'
    have he : pl = e' := by simpa using he'
    subst he
    exact ⟨π, hp, hu, hm⟩

theorem pickInv_stable {c : PickCtx} {ps : List Place} {Wk : eval.query.world.World}
    {hk : eval.heap.Heap} {ek : eval.query.world.Elems} {k : Nat}
    (h : PickInvP nodes w wid g c ps Wk hk ek k) {W' : eval.query.world.World}
    {h' : eval.heap.Heap} {ps' : List Place} (hS : StpR nodes w wid c.T Wk hk ps W' h' ps') :
    StpR nodes w wid c.T c.W1 c.heap1 c.ps1 W' h' ps' ∧ FinRec nodes W' h' ps' c.lp c.a ∧
    (∀ ρ ∈ pendingPlaces (c.a.elems.take k), ∃ b, FinRec nodes W' h' ps' ρ b) ∧
    ThunksOf nodes h' ek.elems (fun t => c.E0 t ∨
      ∃ ρ ∈ pendingPlaces (c.a.elems.take k), t ∈ (recOf nodes W' h' ps' ρ).elems) ∧
    PlacesOf ps' ek.families (fun σ => c.F0 σ ∨
      ∃ ρ ∈ pendingPlaces (c.a.elems.take k), σ ∈ (recOf nodes W' h' ps' ρ).families) := by
  obtain ⟨hSk, -, -, -, hFa, hFin, hEk, hFk⟩ := h
  have hrk := hSk.1.rep
  obtain ⟨hFin', hrec'⟩ := fin_stable hrk hS
    (L := fun ρ => ρ ∈ pendingPlaces (c.a.elems.take k)) hFin
  refine ⟨hSk.trans hS,
    (recOf_stable hS.keepsR hS.1.ext hS.1.pre hrk.table.2.1 hS.1.rep.table.2.1 hFa).1, hFin',
    ?_, ?_⟩
  · refine thunksOf_iff (thunksOf_mono hS.1.ext hEk) fun t => ?_
    exact or_congr Iff.rfl (exists_mem_congr hrec' (fun x => t ∈ x.elems)).symm
  · refine placesOf_iff (placesOf_mono hS.1.pre hFk) fun σ => ?_
    exact or_congr Iff.rfl (exists_mem_congr hrec' (fun x => σ ∈ x.families)).symm

/-- A turn whose element is not pending. -/
theorem pick_skip (hg : Grows g) {c : PickCtx} {ps : List Place} {Wk : eval.query.world.World}
    {hk : eval.heap.Heap} {ek : eval.query.world.Elems} {k : Nat}
    (h : PickInvP nodes w wid g c ps Wk hk ek k) (hkl : k < c.a.elems.length)
    (hn : pendingPlace c.a.elems[k] = none) :
    PickInvP nodes w wid g c ps Wk hk ek (k + 1) := by
  obtain ⟨hSk, -, hlk, hcsk, hFa, hFin, hEk, hFk⟩ := h
  have hpp : pendingPlaces (c.a.elems.take (k + 1)) = pendingPlaces (c.a.elems.take k) := by
    rw [pendingPlaces_take_succ hkl, hn, Option.toList_none, List.append_nil]
  refine ⟨hSk, hkl, ?_, hcsk, hFa, hpp ▸ hFin, hpp ▸ hEk, hpp ▸ hFk⟩
  have h4 := elsStep_ge hg ((elsStep g)^[k] c.B1)
  rw [Function.iterate_succ_apply']
  omega

/-- A turn whose element is pending at the place `p` of `π`. -/
theorem pick_recall_spec (hR : RecallFSpec nodes w wid g) (hg : Grows g) {c : PickCtx}
    {ps : List Place} {Wk : eval.query.world.World} {hk : eval.heap.Heap}
    {ek : eval.query.world.Elems} {k : Usize}
    (h : PickInvP nodes w wid g c ps Wk hk ek k.val) (hkl : k.val < c.a.elems.length)
    (hkm : k.val + 1 ≤ Usize.max)
    (hroom : 2 * (elsStep g)^[c.a.elems.length] c.B1 + 3 ≤ Usize.max)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes hk p π)
    (hπ : pendingPlace c.a.elems[k.val] = some π) :
    pickRecall Wk hk ek k p ⦃ PickTurn nodes w wid g c k.val ⦄ := by
  have hrk := h.1.1.rep
  have hwk := h.1.1.wf
  have hlk := h.2.2.1
  have hcsk := h.2.2.2.1
  have hRf := grows_recF hg
  have hlk1 : (elsStep g)^[k.val + 1] c.B1 ≤ (elsStep g)^[c.a.elems.length] c.B1 :=
    iterate_le_iterate (grows_elsStep hg) hkl _
  have hrec : recF g (load Wk hk ps) ≤ (elsStep g)^[k.val + 1] c.B1 := by
    have := hRf.1 (show load Wk hk ps ≤ (elsStep g)^[k.val] c.B1 + 4 by omega)
    rw [Function.iterate_succ_apply']
    exact this
  unfold pickRecall
  step with hR Wk hk ps c.T p π hwk hrk hp (by omega)
    as ⟨r, W2, h2, ps2, hS2, hm2, hl2, hok2, herr2, hfo2, hcs2⟩
  obtain ⟨hS02, hFa2, hFin2, hE2, hFm2⟩ := pickInv_stable h hS2
  cases r with
  | Err e =>
    obtain ⟨rfl, hu⟩ := herr2 _ rfl
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok, spec_ok]
    exact pickTurn_err hS02 (by omega) (fun x => hcs2 (hcsk x)) hFa2
      (heapExtends_place hS2.1.ext hp) hu
      (List.mem_filterMap.mpr ⟨c.a.elems[k.val], List.getElem_mem hkl, hπ⟩)
  | Ok val =>
    obtain ⟨a2, hra2, hF2⟩ := hok2 val rfl
    rw [branch_ok', bind_ok]
    dsimp only
    have hR2 : recOf nodes W2 h2 ps2 π = a2 := recOf_eq hS2.1.rep.table.2.1 hF2
    have hc2 : h2.cells.val.length + ps2.length ≤ load W2 h2 ps2 := by unfold load; omega
    step with elems_add_spec hE2 hFm2 hra2 (by omega) (by omega) as ⟨el2, hE3, hF3⟩
    step as ⟨k', hk'⟩
    have hpp : pendingPlaces (c.a.elems.take (k.val + 1)) =
        pendingPlaces (c.a.elems.take k.val) ++ [π] := by
      rw [pendingPlaces_take_succ hkl, hπ, Option.toList_some]
    have hsrc : ∀ (P : ARec → Prop), (∃ ρ ∈ pendingPlaces (c.a.elems.take (k.val + 1)),
        P (recOf nodes W2 h2 ps2 ρ)) ↔
        (∃ ρ ∈ pendingPlaces (c.a.elems.take k.val), P (recOf nodes W2 h2 ps2 ρ)) ∨ P a2 := by
      intro P
      rw [hpp]
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨ρ, hm | hm, hq⟩
        · exact Or.inl ⟨ρ, hm, hq⟩
        · subst hm
          rw [hR2] at hq
          exact Or.inr hq
      · rintro (⟨ρ, hm, hq⟩ | hq)
        · exact ⟨ρ, Or.inl hm, hq⟩
        · exact ⟨π, Or.inr rfl, by rw [hR2]; exact hq⟩
    refine pickTurn_cont_of hk' hkl ⟨ps2, hS02, hkl, by omega, fun x => hcs2 (hcsk x), hFa2,
      ?_, ?_, ?_⟩
    · intro ρ hρ
      rw [hpp, List.mem_append, List.mem_singleton] at hρ
      rcases hρ with hρ | rfl
      · exact hFin2 ρ hρ
      · exact ⟨a2, hF2⟩
    · refine thunksOf_iff hE3 fun t => ?_
      exact or_assoc.trans (or_congr Iff.rfl (hsrc (fun x => t ∈ x.elems)).symm)
    · refine placesOf_iff hF3 fun σ => ?_
      exact or_assoc.trans (or_congr Iff.rfl (hsrc (fun x => σ ∈ x.families)).symm)

/-- A turn of the loop of `picked_elements`. -/
theorem pick_body_spec (hR : RecallFSpec nodes w wid g) (hg : Grows g) {c : PickCtx}
    {is : eval.query.table.IdSet}
    (hts : List.Forall₂ (fun i t => ThunkRep nodes c.heap1 i t) (is.items.val.map (·.val))
      c.a.elems)
    (hroom : 2 * (elsStep g)^[c.a.elems.length] c.B1 + 3 ≤ Usize.max)
    {ps : List Place} {Wk : eval.query.world.World} {hk : eval.heap.Heap}
    {ek : eval.query.world.Elems} {k : Usize} (h : PickInvP nodes w wid g c ps Wk hk ek k.val) :
    pickBody is Wk hk ek k ⦃ PickTurn nodes w wid g c k.val ⦄ := by
  have hlen : is.items.val.length = c.a.elems.length := by
    simpa using hts.length_eq
  unfold pickBody
  dsimp only
  split_ifs with hlt
  · have hkl : k.val < c.a.elems.length := by scalar_tac
    have hil : k.val < is.items.val.length := by omega
    have hkm : k.val + 1 ≤ Usize.max := by scalar_tac
    step as ⟨i1, hi1⟩
    have ht1 : ThunkRep nodes c.heap1 i1.val c.a.elems[k.val] := by
      have := (List.forall₂_iff_get.mp hts).2 k.val (by simpa using hil) hkl
      simpa [← hi1] using this
    have htk : ThunkRep nodes hk i1.val c.a.elems[k.val] := Lists.thunkMono h.1.1.ext ht1
    step with pending_place_spec htk as ⟨o1, ho1r, ho1p⟩
    cases hτv : c.a.elems[k.val] with
    | ready v =>
      rw [ho1r v hτv]
      dsimp only
      step as ⟨k', hk'⟩
      have hn : pendingPlace c.a.elems[k.val] = none := by rw [hτv]; rfl
      exact pickTurn_cont_of hk' hkl ⟨ps, pick_skip hg h hkl hn⟩
    | pending ex Ψ =>
      obtain ⟨pp, rfl, hpp⟩ := ho1p ex Ψ hτv
      dsimp only
      have hρ : pendingPlace c.a.elems[k.val] = some ⟨Ψ, ex⟩ := by rw [hτv]; rfl
      exact pick_recall_spec hR hg h hkl hkm hroom hpp hρ
  · simp only [spec_ok]
    have hke : k.val = c.a.elems.length := by have := h.2.1; scalar_tac
    obtain ⟨hSk, -, hlk, hcsk, hFa, hFin, hEk, hFk⟩ := h
    rw [hke, List.take_length] at hFin hEk hFk
    rw [hke] at hlk
    exact ⟨ps, hSk, hlk, hcsk, hFa, fun _ => ⟨hFin, hEk, hFk⟩, fun e he => nomatch he⟩

/-- **The loop of `picked_elements`**: over the elements of the record `a` of the list place,
the record of each pending one recalled and its elements and families added. -/
theorem pick_loop_spec (hR : RecallFSpec nodes w wid g) (hg : Grows g) {c : PickCtx}
    {is : eval.query.table.IdSet}
    (hts : List.Forall₂ (fun i t => ThunkRep nodes c.heap1 i t) (is.items.val.map (·.val))
      c.a.elems)
    (hroom : 2 * (elsStep g)^[c.a.elems.length] c.B1 + 3 ≤ Usize.max)
    (x : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Usize)
    (hx : ∃ ps, PickInvP nodes w wid g c ps x.1 x.2.1 x.2.2.1 x.2.2.2.val) :
    loop (fun (s1, h1, e1, k1) =>
        eval.query.world.World.picked_elements_loop.body is s1 h1 e1 k1) x ⦃
      PickPost nodes w wid g c ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.world.World × eval.heap.Heap × eval.query.world.Elems × Usize) =>
      c.a.elems.length - q.2.2.2.val)
    (inv := fun q => ∃ ps, PickInvP nodes w wid g c ps q.1 q.2.1 q.2.2.1 q.2.2.2.val)
  · rintro ⟨Wk, hk, ek, k⟩ ⟨ps, h⟩
    dsimp only
    rw [pickBody_eq]
    refine spec_mono (pick_body_spec hR hg hts hroom h) ?_
    rintro (y | y) hr <;> exact hr
  · exact hx

/-! ## `picked_elements` -/

/-- The places that `picked_elements` at `π` finishes: the list place picked from and, when its
record is `Top`, the places of its pending elements (`pickReads`). On `Err`, the place it gives is
one of them. -/
noncomputable def pickFin (R : Place → ARec) (π : Place) : List Place :=
  match π.expr.picksFrom? with
  | some l => ⟨π.frame, l⟩ :: pickReads R π
  | none => []

/-- **`picked_elements`** (`ElemFromE.picked`): the elements and families of the records of
`pickedSrc` added, the places of `pickFin` finished; on `Err`, one of these, not finished. -/
theorem picked_elements_R (hR : RecallFSpec nodes w wid g) (hg : Grows g) {T : List Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hN : W.ctx.program.exprs.nodes.val = nodes) (hw : WfHeap nodes heap)
    (h : WorldRep nodes heap W w wid ps T) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) {el : eval.query.world.Elems} {E0 : Thunk → Prop}
    {F0 : Place → Prop} (hE : ThunksOf nodes heap el.elems E0) (hF : PlacesOf ps el.families F0)
    (hroom : 2 * elsF g (load W heap ps) + 3 ≤ Usize.max) :
    eval.query.world.World.picked_elements W heap p el ⦃ ElemsPost nodes w wid T W heap ps
      (elsF g (load W heap ps)) (fun R => pickFin R π) (fun R => pickedSrc R π) E0 F0
      (fun R σ => σ ∈ pickFin R π) ⦄ := by
  have hre : recF g (load W heap ps) ≤ elsF g (load W heap ps) :=
    le_elsF hg (k := 0) (Nat.zero_le _)
  obtain ⟨Φ, x⟩ := π
  obtain ⟨n, hn, hpk⟩ := picks_from_spec hp.2
  unfold eval.query.world.World.picked_elements
  rw [s1_node_index W.ctx p n (hN ▸ hn), bind_ok]
  step with hpk as ⟨o, ho⟩
  rcases ho with ⟨rfl, hnone⟩ | ⟨u, l, rfl, hsome, hl⟩
  · simp only [spec_ok]
    refine ⟨ps, StpR.refl hw h, (grows_elsF hg).2 _, id, fun _ => ⟨?_, ?_, ?_⟩,
      fun e he => nomatch he⟩
    · simp [pickFin, hnone]
    · exact thunksOf_iff hE fun t => by simp [pickedSrc, pickReads, hnone]
    · exact placesOf_iff hF fun σ => by simp [pickedSrc, pickReads, hnone]
  · dsimp only
    have hlp : PlaceRep nodes heap { p with expr := u } ⟨Φ, l⟩ := ⟨hp.1, hl⟩
    step with hR W heap ps T { p with expr := u } ⟨Φ, l⟩ hw h hlp (by omega)
      as ⟨r, W1, heap1, ps1, hS1, hm1, hl1, hok1, herr1, hfo1, hcs1⟩
    cases r with
    | Err e =>
      obtain ⟨rfl, hu1⟩ := herr1 _ rfl
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      refine ⟨ps1, hS1, hl1.trans hre, hcs1, fun hc => by simp at hc, fun e' he' => ?_⟩
      have he : { p with expr := u } = e' := by simpa using he'
      subst he
      exact ⟨⟨Φ, l⟩, heapExtends_place hS1.1.ext hlp, hu1, by simp [pickFin, hsome]⟩
    | Ok val =>
      obtain ⟨a, hra, hFa⟩ := hok1 val rfl
      rw [branch_ok', bind_ok]
      dsimp only
      have hw1 : WfHeap nodes heap1 := hS1.1.wf
      have hr1 : WorldRep nodes heap1 W1 w wid ps1 T := hS1.1.rep
      have hRa1 : recOf nodes W1 heap1 ps1 ⟨Φ, l⟩ = a := recOf_eq hr1.table.2.1 hFa
      step with rep_is_top_spec hra.1 as ⟨b, hb⟩
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte]
        have htop : a.rep.isTop = true := (isTop_iff _).mpr (hb.mp hbt)
        have hts := recordRep_elems hra
        have hlen := recordRep_elems_le hra
        have hcl1 : heap1.cells.val.length ≤ load W1 heap1 ps1 := by unfold load; omega
        have hit : (elsStep g)^[a.elems.length] (recF g (load W heap ps)) ≤
            elsF g (load W heap ps) := le_elsF hg (by omega)
        unfold eval.query.world.World.picked_elements_loop
        refine spec_mono (pick_loop_spec (c := ⟨T, W1, heap1, ps1, recF g (load W heap ps),
          ⟨Φ, l⟩, a, E0, F0⟩) hR hg hts (by dsimp only; omega) (W1, heap1, el, 0#usize)
          ⟨ps1, StpR.refl hw1 hr1, Nat.zero_le _, hl1, id, hFa, by simp [pendingPlaces], ?_, ?_⟩) ?_
        · refine thunksOf_iff (thunksOf_mono hS1.1.ext hE) fun t => ?_
          simp [pendingPlaces]
        · refine placesOf_iff (placesOf_mono hS1.1.pre hF) fun σ => ?_
          simp [pendingPlaces]
        · rintro q ⟨ps2, hS2, hl2, hcs2, hFa2, hok2, herr2⟩
          have hRa : recOf nodes q.2.1 q.2.2.1 ps2 ⟨Φ, l⟩ = a := recOf_eq hS2.1.rep.table.2.1 hFa2
          have hsrc : pickedSrc (recOf nodes q.2.1 q.2.2.1 ps2) ⟨Φ, x⟩ = pendingPlaces a.elems := by
            simp only [pickedSrc, pickReads, hsome, hRa, htop, ↓reduceIte]
          have hfin : pickFin (recOf nodes q.2.1 q.2.2.1 ps2) ⟨Φ, x⟩ =
              ⟨Φ, l⟩ :: pendingPlaces a.elems := by
            simp only [pickFin, pickReads, hsome, hRa, htop, ↓reduceIte]
          refine ⟨ps2, hS1.trans hS2, hl2.trans hit, fun x => hcs2 (hcs1 x), fun hq1 => ?_,
            fun e he => ?_⟩
          · obtain ⟨hFin, hE2, hF2⟩ := hok2 hq1
            beta_reduce
            rw [hfin, hsrc]
            refine ⟨fun σ hσ => ?_, hE2, hF2⟩
            rcases List.mem_cons.mp hσ with rfl | hσ
            · exact ⟨a, hFa2⟩
            · exact hFin σ hσ
          · obtain ⟨σ, hpe, hu, hm⟩ := herr2 e he
            refine ⟨σ, hpe, hu, ?_⟩
            beta_reduce
            rw [hfin]
            exact List.mem_cons_of_mem _ hm
      · have hbf : b = false := by simpa using hbt
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, spec_ok]
        have hntop : a.rep.isTop = false := by
          cases e : a.rep.isTop
          · rfl
          · exact absurd (hb.mpr ((isTop_iff _).mp e)) hbt
        refine ⟨ps1, hS1, hl1.trans hre, hcs1, fun _ => ⟨?_, ?_, ?_⟩, fun e he => nomatch he⟩
        · intro σ hσ
          simp only [pickFin, pickReads, hsome, hRa1, hntop, Bool.false_eq_true, ↓reduceIte,
            List.mem_cons, List.not_mem_nil, or_false] at hσ
          subst hσ
          exact ⟨a, hFa⟩
        · exact thunksOf_iff (thunksOf_mono hS1.1.ext hE) fun t => by
            simp [pickedSrc, pickReads, hsome, hRa1, hntop]
        · exact placesOf_iff (placesOf_mono hS1.1.pre hF) fun σ => by
            simp [pickedSrc, pickReads, hsome, hRa1, hntop]

end Lemma.Link.QueryWorld
