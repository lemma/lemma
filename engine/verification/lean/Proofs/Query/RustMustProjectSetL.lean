module
public import Proofs.Query.RustMustProjectL
public import Proofs.Query.RustMustProjectSet

/-! Route B, layer 6 (rd-run-19): **`Musts::project_set` in the ledger** (`project_set_specL`); the frames of the member places of the instances the operand may be are objects of the universe (`hU`); the places wanted added are at most `nd` of the projection (rd-run-23): the instances the operand may give. -/

@[expose] public section

open Classical Lemma.Machine Lemma.Ir.Room

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Link.RoomLedger Lemma.Ir.Record

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {A : Annotations} {G : List Key → Prop}

/-- **The places one top of `must` may add to the stack past its first** (`nd`): at a projection,
the instances its operand may give (`project_set` pushes the member place of each instance that has
no set, the first as the error and the others as `wanted`); no other form adds any. -/
noncomputable def nd (w : World) (π : Place) : Nat :=
  match π.expr with
  | .project e _ _ _ => {j : Instance | MayOut w ⟨π.frame, e⟩ (.val (.inst j))}.ncard
  | _ => 0

/-- The instances of a record of the operand, distinct and exactly those it may give, are `nd`
many. -/
theorem nd_project {Φ : Frame} {e : Expr} {lab : Nat} {ds : Finset Nat} {ty : Ty}
    {Js : List Instance} (hnd : Js.Nodup)
    (hI : ∀ j, MayOut w ⟨Φ, e⟩ (.val (.inst j)) ↔ j ∈ Js) :
    nd w ⟨Φ, .project e lab ds ty⟩ = Js.length := by
  have hs : {j : Instance | MayOut w ⟨Φ, e⟩ (.val (.inst j))} = ↑Js.toFinset := by
    ext j
    simp [hI]
  simp only [nd]
  rw [hs, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]

/-- From the first operand read through either the missing tail or the
member intersections. The machine starts every attempt with empty wanted. -/
def ProjectionPath (ms : eval.query.machine.Musts) (W : eval.query.world.World)
    (h : eval.heap.Heap) (frame e l : Usize) (wanted : alloc.vec.Vec eval.outcome.Place)
    (result : KeyAnswer) (V : eval.query.world.World) (hv : eval.heap.Heap)
    (more : alloc.vec.Vec eval.outcome.Place) : Prop :=
  ∃ operand X hx, LookupAt ms W h ⟨frame,e⟩ operand X hx ∧
    match operand with
    | .Err q => result = .Err q ∧ V = X ∧ hv = hx ∧ more = wanted
    | .Ok s => ∃ recd Y hy js Z hz missing,
        X.record hx ⟨frame,e⟩ = ok (recd,Y,hy) ∧ GatheredAt hy recd.rep js ∧
        History (missingBody ms l js) (MissingTurn ms l js)
          (Y,hy,alloc.vec.Vec.new _,0#usize) (tup Z (hz,missing)) ∧
        GraphRoom missing.val.length placeBytes ∧
        match result with
        | .Ok out => missing.val = [] ∧ more = wanted ∧ ∃ all,
            History (membersBody ms l js) (MembersTurn ms l js)
              (Z,hz,.All,0#usize) (tup V (hv,all)) ∧
            eval.query.machine.KeySet.union s all = ok out ∧ StoredKeys out
        | .Err q => V = Z ∧ hv = hz ∧ missing.val = q :: more.val ∧
            GraphRoom more.val.length placeBytes ∧ WantedPath missing wanted more

/-- **`Musts::project_set`**: `formSet` of the projection, or the canonical place (not computed) of
a place it needs, and those of the other member places with no set after `wanted`. -/
theorem project_set_specL {Ask : List Key → Place → Prop}
    (hwe : WfExprs nodes) (hc : WCtx nodes ctx w)
    (hens : ∀ σ, EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A false Λ.SD G Ask σ)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    {ms : eval.query.machine.Musts} (cache : CacheKeys ms.sets) {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {T : List Key} (hM : MWorldL nodes Λ ctx w false G W heap ps T)
    (hms : MustsRep heap w A ps ms) {frame eu lu : Usize} {Φ : Frame} {e : Expr} {lab : Nat}
    {ds : Finset Nat} {ty : Ty} (hΦ : FrameRep nodes heap frame.val Φ)
    (he : ExprRep nodes eu.val e) (hl : NatRep lu lab)
    (hAsk : ∀ T', T <+: T' → G T' → ∀ σ, MustNeeds w ⟨Φ, .project e lab ds ty⟩ σ → Ask T' σ)
    (hU : ∀ j, MayOut w ⟨Φ, e⟩ (.val (.inst j)) → ∀ σ, memberPlace? w lab j = some σ →
      ∃ i, FrameRep nodes heap i σ.frame)
    {wanted : alloc.vec.Vec eval.outcome.Place}
    (hroom : wanted.val.length + S Λ.P Λ.A Λ.N ≤ Usize.max) :
    eval.query.machine.Musts.project_set ms W heap frame eu lu wanted ⦃ r =>
      (wanted.val = [] → ProjectionPath ms W heap frame eu lu wanted r.1 r.2.1 r.2.2.1 r.2.2.2) ∧
      ∃ ps' T',
      MustStepL nodes Λ ctx w false G W heap ps T r.2.1 r.2.2.1 ps' T' ∧ MustsRep r.2.2.1 w A ps' ms ∧
      (∀ s, r.1 = .Ok s → r.2.2.2 = wanted ∧
        KSet r.2.2.1 s (formSet w (mustSet w A) Φ (.project e lab ds ty))) ∧
      (∀ y, r.1 = .Err y →
        GetErrAt nodes w r.2.2.1 ps' T' ms (FinishedCanon r.2.1) (MustNeeds w ⟨Φ, .project e lab ds ty⟩) y ∧
        ∃ extra, r.2.2.2.val = wanted.val ++ extra ∧
          extra.length ≤ nd w ⟨Φ, .project e lab ds ty⟩ ∧ ∀ z ∈ extra,
          GetErrAt nodes w r.2.2.1 ps' T' ms (FinishedCanon r.2.1) (MustNeeds w ⟨Φ, .project e lab ds ty⟩) z) ⦄ := by
  unfold eval.query.machine.Musts.project_set
  refine spec_bind (get_runL (q := { frame := frame, expr := eu })
    hwe hens hcan cache (MustStepL.refl hM) hms ⟨hΦ, he⟩
    (fun T' h1 h2 => hAsk T' h1 h2 _ .operand)) ?_
  rintro ⟨r1, W1, heap1⟩ ⟨operand,ps1, T1, hst1, -, hms1, hok1, herr1⟩
  dsimp only at hst1 hms1 hok1 herr1
  cases r1 with
  | Err y =>
    show (Std.bind (core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Err y : core.result.Result eval.query.machine.KeySet eval.outcome.Place)) _) ⦃ _ ⦄
    rw [branch_err', bind_ok]
    show (Std.bind (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      eval.query.machine.KeySet (core.convert.FromSame eval.outcome.Place) (.Err y)) _) ⦃ _ ⦄
    rw [from_residual_err', bind_ok, spec_ok]
    refine ⟨fun _ => ⟨_,_,_,operand,rfl,rfl,rfl,rfl⟩,ps1, T1, hst1, hms1, (fun s h => by cases h), fun y' hy => ?_⟩
    cases hy
    refine ⟨getErr_imp (fun σ h => by rw [h]; exact .operand) (herr1 y rfl), [], by simp, by simp,
      fun z hz => nomatch hz⟩
  | Ok val =>
    have hval := hok1 val rfl
    show (Std.bind (core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok val : core.result.Result eval.query.machine.KeySet eval.outcome.Place)) _) ⦃ _ ⦄
    rw [branch_ok', bind_ok]
    refine spec_bind (with_call (record_allocationsL (p := { frame := frame, expr := eu }) (π := ⟨Φ, e⟩) hwe
      (hens _) hst1.stateL ⟨frameRep_mono (nodesMono_refl nodes) hst1.ext hΦ, he⟩
      (hAsk T1 hst1.tpre hst1.state.run _ .operand))) ?_
    rintro ⟨orec, W2, heap2⟩ ⟨record,ps2, T2, a, id, ensured, -, hrr, hrep, -⟩
    have hst2 := MustStepL.mk ensured.toMStepL ensured.trail
    dsimp only at hst2 hrr hrep
    have hst12 := hst1.trans hst2
    have hms2 := mustsRep_mono hst2.ext hst2.pre hms1
    refine spec_bind (with_call (insts_of_spec hrr.1)) ?_
    rintro js ⟨gather,hjs⟩
    have limit := (rep_insts_le hrr.1).trans
      (cells_budget hst2.stateL.ok.plan (world_counts hst2.stateL).1)
    have gathered := gatheredAt gather (hjs.length_eq.le.trans limit)
    have hn : a.rep.parts.insts.length ≤ S Λ.P Λ.A Λ.N := by
      have h1 := rep_insts_le hrr.1
      have h2 := hst2.stateL.small_le
      omega
    have hI : ∀ j, MayOut w ⟨Φ, e⟩ (.val (.inst j)) ↔ j ∈ a.rep.parts.insts := hrep.insts
    have hnd : nd w ⟨Φ, .project e lab ds ty⟩ = a.rep.parts.insts.length :=
      nd_project (repRep_insts_nodup hst2.state.wf hrr.1) hI
    unfold eval.query.machine.Musts.project_set_loop0
    refine spec_bind (lacks_loop_specL hwe hc hens hl hjs
      (fun T' h1 h2 σ hσ => hAsk T' (hst12.tpre.trans h1) h2 σ (memIn_needs hI hσ))
      (fun σ hσ => by
        obtain ⟨J, hJ, hσJ⟩ := hσ
        rw [List.take_length] at hJ
        exact (hU J ((hI J).mpr hJ) σ hσJ).imp fun _ => Lists.frameMono hst12.ext) limit
      (W2, heap2, alloc.vec.Vec.new eval.outcome.Place, 0#usize)
      ⟨ps2, T2, by simp, MustStepL.refl hst2.stateL, hms2, by simp, by simp,
        fun _ σ hσ => by obtain ⟨J, hJ, -⟩ := hσ; simp at hJ⟩) ?_
    rintro x ⟨scan,W3, heap3, missing, ps3, T3, rfl, hst3, hms3, hml, herr3, hall3⟩
    have space := GlobalBytes.wideRoomOf (hml.trans limit) (show placeBytes ≤ 96 by decide)
    have hst13 := hst12.trans hst3
    have hcells3 := hst3.stateL.small_le
    show (do
      let b ← alloc.vec.Vec.is_empty missing
      if b then do
        let x ← eval.query.machine.Musts.project_set_loop1 ms W3 heap3 lu js
          eval.query.machine.KeySet.All 0#usize
        match x with
        | (p1, a1, t1, r3, k1, i4, i5, pt1, v7, v8, v9, v10, v11, v12, i6, i7, kt3, kt4, r4, dt1,
            kt5, v13, heap4, all) => do
          let ks ← eval.query.machine.KeySet.union val all
          ok (core.result.Result.Ok ks,
            { ctx := { program := p1, annotations := a1, tables := t1, request := r3 }, kind := k1,
              rows_limit := i4, depth_limit := i5, table := pt1, canon := v7, swaps := v8,
              finished := v9, waiting := v10, asked := v11, wanted := v12, runs := i6, gives := i7,
              classes := kt3, reached := kt4, renamer := r4, depths := dt1, globals := kt5,
              global_sets := v13 }, heap4, wanted)
      else do
        let wanted1 ← eval.query.machine.Musts.project_set_loop2 wanted missing 1#usize
        let p1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.outcome.Place)
          missing 0#usize
        ok (core.result.Result.Err p1, W3, heap3, wanted1)) ⦃ _ ⦄
    rw [show alloc.vec.Vec.is_empty missing = ok (decide (missing.length = 0)) from rfl, bind_ok]
    by_cases hem : missing.val = []
    · have hb : decide (missing.length = 0) = true := by
        simp [alloc.vec.Vec.length, hem]
      rw [hb]
      simp only [↓reduceIte]
      have hH := hall3 hem
      unfold eval.query.machine.Musts.project_set_loop1
      refine spec_bind (sets_loop_specL (W0 := W3) hwe hc hens hcan cache hl
        (hjs.imp fun _ _ h => heapExtends_instance hst3.ext h)
        (fun T' h1 h2 σ hσ => hAsk T' (hst13.tpre.trans h1) h2 σ (memIn_needs hI hσ))
        (fun σ hσ => by
        obtain ⟨J, hJ, hσJ⟩ := hσ
        rw [List.take_length] at hJ
        exact (hU J ((hI J).mpr hJ) σ hσJ).imp fun _ => Lists.frameMono hst13.ext) hH
        (W3, heap3, eval.query.machine.KeySet.All, 0#usize)
        ⟨ps3, T3, by simp, MustStepL.refl hst3.stateL, hms3,
          by show KSet heap3 .All (interM w A lab a.rep.parts.insts 0); rw [interM_zero]; rfl⟩) ?_
      rintro x ⟨members,W4, heap4, all, ps4, T4, rfl, hst4, hms4, hall4⟩
      show (do
        let ks ← eval.query.machine.KeySet.union val all
        ok (core.result.Result.Ok ks, W4, heap4, wanted)) ⦃ _ ⦄
      have hcells4 := hst4.stateL.small_le
      have hext14 := (hst2.trans (hst3.trans hst4)).ext
      refine spec_bind (with_call (ks_union_spec (kSet_mono hext14 hval) hall4 (by omega))) ?_
      rintro ks ⟨join,hks⟩
      rw [spec_ok]
      refine ⟨fun _ => ⟨_,_,_,operand,orec,W2,heap2,js,W3,heap3,missing,record,gathered,
        scan,space,hem,rfl,all,members,join,
        unionKeys hst4.stateL.ok.h64 join (keySetRoom hks (mustHeap hst4.stateL))⟩,ps4, T4, hst13.trans hst4, hms4, fun s' hs' => ?_, fun y hy => by cases hy⟩
      cases hs'
      refine ⟨rfl, ?_⟩
      simp only [formSet]
      rw [← projSet_eq hI]
      exact hks
    · have hb : decide (missing.length = 0) = false := by
        simp [alloc.vec.Vec.length, hem]
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨p1, rest, hpr⟩ := List.exists_cons_of_ne_nil hem
      refine spec_bind (with_call (wanted_loop_spec missing wanted (by omega))) ?_
      rintro wanted1 ⟨copy,hw1⟩
      have hp1 : missing.val[0]? = some p1 := by rw [hpr]; rfl
      rw [vec_index_ok hp1, bind_ok, spec_ok]
      refine ⟨?_,ps3, T3, hst13, hms3, (fun s' hs' => by cases hs'), fun y hy => ?_⟩
      · intro empty
        have tail : wanted1.val = rest := by simp [hw1,empty,hpr]
        have count : wanted1.val.length ≤ missing.val.length := by simp [tail,hpr]
        have room := GlobalBytes.wideRoomOf (count.trans (hml.trans limit)) (show placeBytes ≤ 96 by decide)
        exact ⟨_,_,_,operand,orec,W2,heap2,js,W3,heap3,missing,record,gathered,scan,space,
          rfl,rfl,by rw [tail,hpr],room,wantedPath copy room⟩
      cases hy
      refine ⟨getErr_imp (fun σ h => memIn_needs hI h) (herr3 p1 (by rw [hpr]; simp)),
        missing.val.drop 1, hw1, by rw [List.length_drop, hnd]; omega, fun z hz => ?_⟩
      exact getErr_imp (fun σ h => memIn_needs hI h) (herr3 z (List.mem_of_mem_drop hz))

end Lemma.Link.QueryMust
