module
public import Proofs.Query.RustMustStep

/-! Part C10b of goal 5, run 2: **`Musts::member_lacks`** and **`Musts::member_set`**
(`machine.rs`).

The member `l` of an instance `J` has the place `memberPlace? w l J` (`member_place`, a step of
the world, `member_place_mstep`). `member_lacks` gives no place when the instance has no such member
or when the canonical place of the member place has a set (`HasSet`), else that canonical place,
with no set (`GetErr`). `member_set` of a member place whose canonical place has a set gives that
set, which is `mustSet` of the member place (its `Err` panic is impossible: the canonical place is
decided once, `done_unique`, and has one id, `Nodup`); every key when there is no member. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Link.QueryClose Lemma.Ir.Record

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {G : List Key → Prop}

/-- The canonical place of `σ` has a set: its id is in the index. -/
def HasSet (w : World) (T : List Key) (ps : List Place) (ms : eval.query.machine.Musts)
    (σ : Place) : Prop :=
  ∃ (c : Nat) (π' : Place), Done w T σ π' ∧ ps[c]? = some π' ∧ keyGet ms.index c 0 0 ≠ none

theorem hasSet_mono {T T' : List Key} {ps ps' : List Place} {ms : eval.query.machine.Musts}
    {σ : Place} (ht : T <+: T') (hp : ps <+: ps') (h : HasSet w T ps ms σ) :
    HasSet w T' ps' ms σ := by
  obtain ⟨c, π', hd, hc, hk⟩ := h
  obtain ⟨t, rfl⟩ := hp
  exact ⟨c, π', done_prefix ht hd, getElem?_append_of hc, hk⟩

/-- `Ctx::member` of the definition of an instance, as `memberOf?`. -/
theorem member_of_post (hc : WCtx nodes ctx w) {d lu : Usize} {J : Instance} {lab : Nat}
    (hd : NatRep d J.definition) (hl : NatRep lu lab) {o : Option ir.program.Member}
    (ho : match w.ctx.prog.definitions[d.val]? with
      | none => o = none
      | some D =>
        match D.member lu.val with
        | none => o = none
        | some md => ∃ m, o = some m ∧ MemberRep ctx.program.exprs.nodes.val m md) :
    match memberOf? w J lab with
    | none => o = none
    | some md => ∃ m, o = some m ∧ MemberRep nodes m md := by
  rw [hd.1, hl.1] at ho
  unfold memberOf?
  cases hD : w.ctx.prog.definitions[J.definition]? with
  | none => rw [hD] at ho; exact ho
  | some D =>
    rw [hD] at ho
    simp only [Option.bind_some]
    dsimp only at ho
    cases hm : D.member lab with
    | none => rw [hm] at ho; exact ho
    | some md =>
      rw [hm] at ho
      obtain ⟨m, rfl, hmr⟩ := ho
      rw [← hc.nodes] at hmr
      exact ⟨m, rfl, hmr⟩

/-- **`Musts::member_lacks`**: no place when the instance has no member `l` or when the canonical
place of its member place has a set; else that canonical place, with no set. -/
theorem member_lacks_spec {gE g : Nat → Nat} {Ask : List Key → Place → Prop} {D : Finset Place}
    (hwe : WfExprs nodes) (hgE : Monotone gE) (hc : WCtx nodes ctx w)
    (hens : ∀ σ, EnsureAt nodes ctx w A false gE G Ask D σ)
    {ms : eval.query.machine.Musts} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {T : List Key} (hM : MWorld nodes ctx w false G W heap ps T)
    (hms : MustsRep heap w A ps ms) {u lu : Usize} {J : Instance} {lab : Nat}
    (hJ : InstanceRep nodes heap u.val J) (hl : NatRep lu lab)
    (hAsk : ∀ σ, memberPlace? w lab J = some σ → Ask T σ)
    (hroom : mF gE g D (wl W heap ps T) + 2 ≤ Usize.max) :
    eval.query.machine.Musts.member_lacks ms W heap u lu ⦃ r => ∃ ps' T',
      MStep nodes ctx w false G W heap ps T r.2.1 r.2.2 ps' T' ∧ MustsRep r.2.2 w A ps' ms ∧
      wl r.2.1 r.2.2 ps' T' ≤ mF gE g D (wl W heap ps T) ∧
      (r.1 = none → ∀ σ, memberPlace? w lab J = some σ → HasSet w T' ps' ms σ) ∧
      (∀ y, r.1 = some y → ∃ σ, memberPlace? w lab J = some σ ∧
        GetErr nodes w r.2.1 r.2.2 ps' T' ms (· = σ) y) ⦄ := by
  have hx : wl W heap ps T ≤ mF gE g D (wl W heap ps T) := by
    have h1 := (grows_canF hgE D).2 (wl W heap ps T + 2)
    have h2 := canF2_le_mF (gE := gE) (g := g) D (wl W heap ps T)
    omega
  unfold eval.query.machine.Musts.member_lacks
  rw [hM.hctx]
  refine spec_bind (gv_instance_definition hJ) ?_
  intro d hd
  refine spec_bind (given_member hc.agree.prog hc.agree.tables d lu) ?_
  intro o ho
  have ho' := member_of_post hc hd hl ho
  cases hm : memberOf? w J lab with
  | none =>
    rw [hm] at ho'
    subst ho'
    show (ok (none, W, heap) : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨ps, T, MStep.refl hM, hms, hx, fun _ σ hσ => ?_, fun y hy => by cases hy⟩
    simp [memberPlace?, hm] at hσ
  | some md =>
    rw [hm] at ho'
    obtain ⟨m, rfl, hmr⟩ := ho'
    have hσ : memberPlace? w lab J = some ⟨J.frame lab, md.expr⟩ := by
      simp [memberPlace?, hm]
    dsimp only
    refine spec_bind (member_place_mstep hwe hM hJ hl hmr.2.2.2 (by omega)) ?_
    rintro ⟨q, heap1⟩ ⟨hst1, hwl1, hq⟩
    dsimp only at hst1 hwl1 hq
    have hc1 : canF gE D (wl W heap1 ps T) ≤ mF gE g D (wl W heap ps T) :=
      ((grows_canF hgE D).1 hwl1).trans (canF2_le_mF D _)
    refine spec_bind (canonical_of_spec hwe (hens _) hst1.state hq (hAsk _ hσ) (by omega)) ?_
    rintro ⟨c, W2, heap2⟩ ⟨ps2, T2, π', hst2, hc2, hdone, hcc, hwl2⟩
    dsimp only at hst2 hc2 hdone hcc hwl2
    have hst := hst1.trans hst2
    have hms2 := mustsRep_mono hst.ext hst.pre hms
    have hwl : wl W2 heap2 ps2 T2 ≤ mF gE g D (wl W heap ps T) := hwl2.trans hc1
    obtain ⟨o1, ho1, hov⟩ := spec_imp_exists (get_spec ms.index (c, 0#usize, 0#usize) hms.1)
    show (do
      let o1 ← ms.index.get (c, 0#usize, 0#usize)
      if core.option.Option.is_some o1 = true then ok (none, W2, heap2)
      else do
        let p ← W2.table.place c
        ok (some p, W2, heap2)) ⦃ _ ⦄
    rw [ho1, bind_ok]
    cases o1 with
    | none =>
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨p, hp1, hpr, -⟩ := spec_imp_exists (placeTable_place_spec hst2.state.rep.table hc2)
      rw [hp1, bind_ok, spec_ok]
      refine ⟨ps2, T2, hst, hms2, hwl, (fun h => by cases h), fun y hy => ?_⟩
      have hy' : p = y := by simpa using hy
      subst hy'
      exact ⟨_, hσ, c, _, π', rfl, hdone, hpr, hc2, by simpa using hov.symm, hcc⟩
    | some k =>
      simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, spec_ok]
      refine ⟨ps2, T2, hst, hms2, hwl, fun _ σ hσ' => ?_, fun y hy => by cases hy⟩
      rw [hσ] at hσ'
      cases hσ'
      refine ⟨c.val, π', hdone, hc2, ?_⟩
      have : keyGet ms.index c.val 0 0 = some k.val := by simpa using hov.symm
      rw [this]
      simp

/-- The set of the member `l` of an instance: `mustSet` of its member place, every key when it
has none. -/
noncomputable def memberSet (w : World) (A : Annotations) (lab : Nat) (J : Instance) : Set Key :=
  match memberPlace? w lab J with
  | none => Set.univ
  | some σ => mustSet w A σ

/-- **`Musts::member_set`** of an instance whose member place, if any, has a set: that set. -/
theorem member_set_spec {gE g : Nat → Nat} {Ask : List Key → Place → Prop} {D : Finset Place}
    (hwe : WfExprs nodes) (hgE : Monotone gE) (hc : WCtx nodes ctx w)
    (hens : ∀ σ, EnsureAt nodes ctx w A false gE G Ask D σ)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    {ms : eval.query.machine.Musts} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {T : List Key} (hM : MWorld nodes ctx w false G W heap ps T)
    (hms : MustsRep heap w A ps ms) {u lu : Usize} {J : Instance} {lab : Nat}
    (hJ : InstanceRep nodes heap u.val J) (hl : NatRep lu lab)
    (hAsk : ∀ T', T <+: T' → G T' → ∀ σ, memberPlace? w lab J = some σ → Ask T' σ)
    (hH : ∀ σ, memberPlace? w lab J = some σ → HasSet w T ps ms σ)
    (hroom : mF gE g D (wl W heap ps T) + 2 ≤ Usize.max) :
    eval.query.machine.Musts.member_set ms W heap u lu ⦃ r => ∃ ps' T',
      MStep nodes ctx w false G W heap ps T r.2.1 r.2.2 ps' T' ∧ MustsRep r.2.2 w A ps' ms ∧
      wl r.2.1 r.2.2 ps' T' ≤ mF gE g D (wl W heap ps T) ∧
      KSet r.2.2 r.1 (memberSet w A lab J) ⦄ := by
  have hx : wl W heap ps T ≤ mF gE g D (wl W heap ps T) := by
    have h1 := (grows_canF hgE D).2 (wl W heap ps T + 2)
    have h2 := canF2_le_mF (gE := gE) (g := g) D (wl W heap ps T)
    omega
  unfold eval.query.machine.Musts.member_set
  rw [hM.hctx]
  refine spec_bind (gv_instance_definition hJ) ?_
  intro d hd
  refine spec_bind (given_member hc.agree.prog hc.agree.tables d lu) ?_
  intro o ho
  have ho' := member_of_post hc hd hl ho
  cases hm : memberOf? w J lab with
  | none =>
    rw [hm] at ho'
    subst ho'
    show (ok (eval.query.machine.KeySet.All, W, heap) : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨ps, T, MStep.refl hM, hms, hx, ?_⟩
    have : memberSet w A lab J = Set.univ := by simp [memberSet, memberPlace?, hm]
    rw [this]
    rfl
  | some md =>
    rw [hm] at ho'
    obtain ⟨m, rfl, hmr⟩ := ho'
    have hσ : memberPlace? w lab J = some ⟨J.frame lab, md.expr⟩ := by
      simp [memberPlace?, hm]
    have hS : memberSet w A lab J = mustSet w A ⟨J.frame lab, md.expr⟩ := by
      simp [memberSet, hσ]
    dsimp only
    refine spec_bind (member_place_mstep hwe hM hJ hl hmr.2.2.2 (by omega)) ?_
    rintro ⟨q, heap1⟩ ⟨hst1, hwl1, hq⟩
    dsimp only at hst1 hwl1 hq
    have hc1 : canF gE D (wl W heap1 ps T) ≤ mF gE g D (wl W heap ps T) :=
      ((grows_canF hgE D).1 hwl1).trans (canF2_le_mF D _)
    have hms1 := mustsRep_mono hst1.ext hst1.pre hms
    have hA1 := hAsk T hst1.tpre hst1.state.run _ hσ
    refine spec_bind (musts_get_spec hwe (hens _) hst1.state hms1 hq hA1 (by omega)) ?_
    rintro ⟨r2, W2, heap2⟩ ⟨ps2, T2, π', hst2, hdone, hms2, hwl2, hok, herr⟩
    dsimp only at hst2 hdone hms2 hwl2 hok herr
    have hst := hst1.trans hst2
    cases r2 with
    | Ok s =>
      show (ok (s, W2, heap2) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      refine ⟨ps2, T2, hst, hms2, hwl2.trans hc1, ?_⟩
      rw [hS, hcan T2 _ π' hst.state.run (hAsk T2 hst.tpre hst.state.run _ hσ) hdone]
      exact hok s rfl
    | Err y =>
      exfalso
      obtain ⟨c, -, hc2, hk, -⟩ := herr y rfl
      obtain ⟨c0, π0, hd0, hc0, hk0⟩ := hH _ hσ
      have he : π0 = π' := done_unique (done_prefix hst.tpre hd0) hdone
      subst he
      obtain ⟨t, ht⟩ := hst.pre
      have hc0' : ps2[c0]? = some π0 := by rw [← ht]; exact getElem?_append_of hc0
      have hnd := hst2.state.rep.table.2.1
      have h1 : c0 < ps2.length := (List.getElem?_eq_some_iff.mp hc0').1
      have hce : c0 = c.val := (List.Nodup.getElem?_inj h1 hnd).mp (hc0'.trans hc2.symm)
      subst hce
      exact hk0 hk

end Lemma.Link.QueryMust
