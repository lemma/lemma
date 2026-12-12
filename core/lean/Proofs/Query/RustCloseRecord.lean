module
public import Proofs.Query.RustCloseRoute

/-! Part C10a of goal 5, run 2: **`World::record` in the run of `close`**, and `Machine::follows`
and `starts`, which read whether a record is `Top`.

`record` is `ensure` (`EnsureAt`, for a place asked for) and then `recall` (`RecallFSpec`): in a step
of the world, the record of the place, exact (`ARec.Rep`, from the finished record,
`finRec_exact`). `follows` and `starts` follow every place for `Reaches` and, for `Pending`, a place
exactly when its record is `Top`, which is `MayBePresent` (`isTop_iff`): `Follows` of B4. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {wid : Bool} {G : List Key → Prop}

/-- A step of `recall` is a step of the world in the run. -/
theorem cStep_of_stpR {W W1 : eval.query.world.World} {heap heap1 : eval.heap.Heap}
    {ps ps1 : List Place} {T : List Key} (hM : CWorld nodes ctx w wid G W heap ps T)
    (h : StpR nodes w wid T W heap ps W1 heap1 ps1) (hs : CellsSmall heap → CellsSmall heap1) :
    CStep nodes ctx w wid G W heap ps T W1 heap1 ps1 T := by
  obtain ⟨⟨hext, hwf, hctx, hkr, -, -, hpre, hrep⟩, hrk⟩ := h
  have hk : Keeps W W1 := hkr.1.1
  refine ⟨hext, hpre, List.prefix_refl _, keepsW_of_keeps hk, hrk, ⟨hctx.trans hM.hctx,
    Lemma.Machine.requestRep_mono hext hM.wf.2.1 hM.req hM.wfReq,
    Lemma.Machine.wfRequest_mono hext hM.wfReq, hwf, hs hM.small, hrep, hM.run,
    idle_of_keeps hM.idle hk.2.2.1, by rw [hk.2.2.2]; exact hM.wanted⟩⟩

/-- **`World::record`** of a place asked for: in a step of the world, its record, exact. The room:
that of `ensure` and that of `recall` at its bound. -/
theorem record_specC {gE g : Nat → Nat} {Ask : List Key → Place → Prop} {D : Finset Place}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {p : eval.outcome.Place} {π : Place} (hg : Grows g)
    (hR : RecallFSpec nodes w wid g)
    (hens : EnsureAt nodes ctx w A wid gE G Ask D π) (hM : CWorld nodes ctx w wid G W heap ps T)
    (hp : PlaceRep nodes heap p π) (hA : Ask T π)
    (hroom : canF gE D (wl W heap ps T) + 2 ≤ Usize.max)
    (hroomR : recF g (canF gE D (wl W heap ps T)) + 2 ≤ Usize.max) :
    eval.query.world.World.record W heap p ⦃ r => ∃ ps' T' a,
      CStep nodes ctx w wid G W heap ps T r.2.1 r.2.2 ps' T' ∧ π ∈ ps' ∧
      RecordRep nodes r.2.2 ps' r.1 a ∧ ARec.Rep w π a ∧
      wl r.2.1 r.2.2 ps' T' ≤ recF g (canF gE D (wl W heap ps T)) + canF gE D (wl W heap ps T) ⦄ := by
  unfold eval.query.world.World.record
  have hroomE : (ensH gE)^[ensN D.card] (load W heap ps + 2 + T.length +
      W.reached.entries.val.length) + 3 ≤ Usize.max := by
    unfold canF wl at hroom
    omega
  have hE := hens W heap ps T p hM.hctx hM.req hM.wf hM.small hM.rep hM.run hp hA
    (fun i σ hi _ => absurd hi (hM.idle i)) hM.wanted hroomE
  refine spec_bind hE ?_
  rintro ⟨id, W1, heap1⟩ hpost
  obtain ⟨hext, hwf1, hsm1, hctx1, hkw, hrk, hwant1, ps1, T1, hpre, htpre, hG1, hrep1, hid,
    hfin, hbound⟩ := hpost
  dsimp only at hext hwf1 hsm1 hctx1 hkw hrk hwant1 hrep1 hid hfin hbound
  have hst1 : CStep nodes ctx w wid G W heap ps T W1 heap1 ps1 T1 := by
    refine ⟨hext, hpre, htpre, hkw, hrk, ⟨hctx1.trans hM.hctx,
      Lemma.Machine.requestRep_mono hext hM.wf.2.1 hM.req hM.wfReq,
      Lemma.Machine.wfRequest_mono hext hM.wfReq, hwf1, hsm1, hrep1, hG1, ?_, hwant1⟩⟩
    exact idle_of_keeps hM.idle hkw.2.2.1
  have hp1 : PlaceRep nodes heap1 p π := placeRep_mono (nodesMono_refl nodes) hext hp
  have hld : load W1 heap1 ps1 ≤ canF gE D (wl W heap ps T) := by
    unfold canF wl at *
    omega
  have hrr : recF g (load W1 heap1 ps1) + 2 ≤ Usize.max :=
    le_trans (Nat.add_le_add_right ((grows_recF hg).1 hld) 2) hroomR
  refine spec_bind (hR W1 heap1 ps1 T1 p π hwf1 hrep1 hp1 hrr) ?_
  rintro ⟨o, W2, heap2⟩ ⟨ps2, hS, hmem, hl2, hok, herr, -, hcs⟩
  dsimp only at hS hmem hl2 hok herr hcs
  have hst2 := hst1.trans (cStep_of_stpR hst1.state hS hcs)
  have hwl2 : wl W2 heap2 ps2 T1 ≤ recF g (canF gE D (wl W heap ps T)) +
      canF gE D (wl W heap ps T) := by
    have h1 : load W2 heap2 ps2 ≤ recF g (canF gE D (wl W heap ps T)) :=
      le_trans hl2 ((grows_recF hg).1 hld)
    have h2 : W2.reached = W1.reached := hS.1.reached
    unfold wl
    rw [h2]
    unfold canF wl at *
    omega
  cases o with
  | Ok r =>
    show (ok (r, W2, heap2) :
      Result (eval.query.table.Record × eval.query.world.World × eval.heap.Heap)) ⦃ _ ⦄
    rw [spec_ok]
    obtain ⟨a, hra, hfr⟩ := hok r rfl
    exact ⟨ps2, T1, a, hst2, hmem, hra, finRec_exact hS.1.rep hfr, hwl2⟩
  | Err e =>
    exfalso
    obtain ⟨-, hun⟩ := herr e rfl
    have hf2 := hS.1.keeps.1.1.1 id.val hfin
    have hi2 : ps2[id.val]? = some π := by
      obtain ⟨U, hU⟩ := hS.1.pre
      rw [← hU]
      exact getElem?_append_of hid
    have := hun id.val hi2
    rw [hf2] at this
    cases this

/-! ## `follows` and `starts` -/

/-- The kind of the closure of the machine is that of the Lean closure. -/
theorem follows_iff_kind {k : eval.query.machine.Closure} {kind : ClosureKind}
    (hk : KindRep k kind) {ρ : Place} {a : ARec} (ha : ARec.Rep w ρ a) {b : Bool}
    (hb : k = .Pending → (b = true ↔ ∃ P, a.rep = .top P)) (hr : k = .Reaches → b = true) :
    (b = true ↔ Closure.Follows w kind ρ) := by
  cases k <;> cases kind <;> simp only [KindRep] at hk
  · simp [Closure.Follows, hr rfl]
  · rw [hb rfl, Closure.Follows, ← Record.isTop_iff ha]
    constructor
    · rintro ⟨P, hP⟩; rw [hP]; rfl
    · intro h
      cases hh : a.rep <;> simp_all [ARep.isTop]

end Lemma.Link.QueryClose
