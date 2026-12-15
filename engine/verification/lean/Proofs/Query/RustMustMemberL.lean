module
public import Proofs.Query.RustMustStepL
public import Proofs.Query.RustMustMember

/-! Route B, layer 6 (rd-run-19): **`Musts::member_lacks` and `Musts::member_set` in the ledger**; the frame of the member place made is an object of the universe (`hU`). -/

@[expose] public section

open Classical Lemma.Machine

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Link.RoomLedger Lemma.Ir.Record

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {A : Annotations} {G : List Key → Prop}

/-- **`Musts::member_lacks`**: no place when the instance has no member `l` or when the canonical
place of its member place has a set; else that canonical place, with no set. -/
theorem member_lacks_specL {Ask : List Key → Place → Prop} 
    (hwe : WfExprs nodes) (hc : WCtx nodes ctx w)
    (hens : ∀ σ, EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A false Λ.SD G Ask σ)
    {ms : eval.query.machine.Musts} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {T : List Key} (hM : MWorldL nodes Λ ctx w false G W heap ps T)
    (hms : MustsRep heap w A ps ms) {u lu : Usize} {J : Instance} {lab : Nat}
    (hJ : InstanceRep nodes heap u.val J) (hl : NatRep lu lab)
    (hAsk : ∀ σ, memberPlace? w lab J = some σ → Ask T σ)
    (hU : ∀ σ, memberPlace? w lab J = some σ → ∃ i, FrameRep nodes heap i σ.frame) :
    eval.query.machine.Musts.member_lacks ms W heap u lu ⦃ r => Machine.GlobalBytes.MemberProbe W.ctx heap u lu ∧ ∃ ps' T',
      MustStepL nodes Λ ctx w false G W heap ps T r.2.1 r.2.2 ps' T' ∧ MustsRep r.2.2 w A ps' ms ∧
      (r.1 = none → ∀ σ, memberPlace? w lab J = some σ → HasSet w T' ps' ms σ) ∧
      (∀ y, r.1 = some y → ∃ σ, memberPlace? w lab J = some σ ∧
        GetErrAt nodes w r.2.2 ps' T' ms (FinishedCanon r.2.1) (· = σ) y) ⦄ := by
  unfold eval.query.machine.Musts.member_lacks
  rw [hM.hctx]
  refine spec_bind (with_call (gv_instance_definition hJ)) ?_
  rintro d ⟨defn,hd⟩
  refine spec_bind (with_call (given_member hc.agree.prog hc.agree.tables d lu)) ?_
  rintro o ⟨member,ho⟩
  have ho' := member_of_post hc hd hl ho
  cases hm : memberOf? w J lab with
  | none =>
    rw [hm] at ho'
    subst ho'
    show (ok (none, W, heap) : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨⟨d,defn,.inl member⟩,ps, T, MustStepL.refl hM, hms, fun _ σ hσ => ?_, fun y hy => by cases hy⟩
    simp [memberPlace?, hm] at hσ
  | some md =>
    rw [hm] at ho'
    obtain ⟨m, rfl, hmr⟩ := ho'
    have hσ : memberPlace? w lab J = some ⟨J.frame lab, md.expr⟩ := by
      simp [memberPlace?, hm]
    dsimp only
    refine spec_bind (with_call (member_place_mstepL hwe hM hJ hl hmr.2.2.2 (hU _ hσ))) ?_
    rintro ⟨q, heap1⟩ ⟨place,hst1, hq,paid⟩
    dsimp only at hst1 hq
    refine spec_bind (canonical_of_specLF hwe (hens _) hst1.stateL hq (hAsk _ hσ)) ?_
    rintro ⟨c, W2, heap2⟩ ⟨ps2, T2, π', hst2, hc2, hdone, hcc, hf, -⟩
    dsimp only at hst2 hc2 hdone hcc
    have hst := hst1.trans hst2
    have hms2 := mustsRep_mono hst.ext hst.pre hms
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
      refine ⟨⟨d,defn,.inr ⟨m,q,heap1,member,place,paid⟩⟩,ps2, T2, hst, hms2, (fun h => by cases h), fun y hy => ?_⟩
      have hy' : p = y := by simpa using hy
      subst hy'
      exact ⟨_, hσ, c, _, π', rfl, hdone, hpr, hc2, by simpa using hov.symm, hcc, hf⟩
    | some k =>
      simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, spec_ok]
      refine ⟨⟨d,defn,.inr ⟨m,q,heap1,member,place,paid⟩⟩,ps2, T2, hst, hms2, fun _ σ hσ' => ?_, fun y hy => by cases hy⟩
      rw [hσ] at hσ'
      cases hσ'
      refine ⟨c.val, π', hdone, hc2, ?_⟩
      have : keyGet ms.index c.val 0 0 = some k.val := by simpa using hov.symm
      rw [this]
      simp

/-- A missing definition contributes All without a lookup. When a member
exists its held frame precedes the successful get. -/
def MemberRead (ms : eval.query.machine.Musts) (W : eval.query.world.World)
    (h : eval.heap.Heap) (u l : Usize) (s : eval.query.machine.KeySet)
    (V : eval.query.world.World) (hv : eval.heap.Heap) : Prop :=
  ∃ d, eval.cells.instance_definition h u = ok d ∧
    ((W.ctx.member d l = ok none ∧ s = .All ∧ V = W ∧ hv = h) ∨
      ∃ m q hx, W.ctx.member d l = ok (some m) ∧ eval.cells.member_place h u l m.expr = ok (q,hx) ∧
        Machine.GlobalBytes.MemberPlaceWrite h u l m.expr q hx ∧ LookupAt ms W hx q (.Ok s) V hv)

/-- **`Musts::member_set`** of an instance whose member place, if any, has a set: that set. -/
theorem member_set_specL {Ask : List Key → Place → Prop} 
    (hwe : WfExprs nodes) (hc : WCtx nodes ctx w)
    (hens : ∀ σ, EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A false Λ.SD G Ask σ)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    {ms : eval.query.machine.Musts} (cache : CacheKeys ms.sets) {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {T : List Key} (hM : MWorldL nodes Λ ctx w false G W heap ps T)
    (hms : MustsRep heap w A ps ms) {u lu : Usize} {J : Instance} {lab : Nat}
    (hJ : InstanceRep nodes heap u.val J) (hl : NatRep lu lab)
    (hAsk : ∀ T', T <+: T' → G T' → ∀ σ, memberPlace? w lab J = some σ → Ask T' σ)
    (hH : ∀ σ, memberPlace? w lab J = some σ → HasSet w T ps ms σ)
    (hU : ∀ σ, memberPlace? w lab J = some σ → ∃ i, FrameRep nodes heap i σ.frame) :
    eval.query.machine.Musts.member_set ms W heap u lu ⦃ r =>
      MemberRead ms W heap u lu r.1 r.2.1 r.2.2 ∧ ∃ ps' T',
      MustStepL nodes Λ ctx w false G W heap ps T r.2.1 r.2.2 ps' T' ∧ MustsRep r.2.2 w A ps' ms ∧
      KSet r.2.2 r.1 (memberSet w A lab J) ⦄ := by
  unfold eval.query.machine.Musts.member_set
  rw [hM.hctx]
  refine spec_bind (with_call (gv_instance_definition hJ)) ?_
  rintro d ⟨defn,hd⟩
  refine spec_bind (with_call (given_member hc.agree.prog hc.agree.tables d lu)) ?_
  rintro o ⟨member,ho⟩
  rw [← hM.hctx] at member
  have ho' := member_of_post hc hd hl ho
  cases hm : memberOf? w J lab with
  | none =>
    rw [hm] at ho'
    subst ho'
    show (ok (eval.query.machine.KeySet.All, W, heap) : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨⟨d,defn,Or.inl ⟨member,rfl,rfl,rfl⟩⟩,ps, T, MustStepL.refl hM, hms, ?_⟩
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
    refine spec_bind (with_call (member_place_mstepL hwe hM hJ hl hmr.2.2.2 (hU _ hσ))) ?_
    rintro ⟨q, heap1⟩ ⟨place,hst1, hq,paid⟩
    dsimp only at hst1 hq
    have hms1 := mustsRep_mono hst1.ext hst1.pre hms
    have hA1 := hAsk T hst1.tpre hst1.state.run _ hσ
    refine spec_bind (with_call (musts_get_specL hwe (hens _) hst1.stateL hms1 hq hA1)) ?_
    rintro ⟨r2, W2, heap2⟩ ⟨get,ps2, T2, π', hst2, -, hdone, hms2, hok, herr⟩
    dsimp only at hst2 hdone hms2 hok herr
    have hst := hst1.trans hst2
    cases r2 with
    | Ok s =>
      show (ok (s, W2, heap2) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      refine ⟨⟨d,defn,Or.inr ⟨m,q,heap1,member,place,paid,lookupAt cache get⟩⟩,ps2, T2, hst, hms2, ?_⟩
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
