module
public import Proofs.Query.RustMustProject

/-! Part C10b of goal 5, run 2: **`Musts::project_set`** (`machine.rs`): `operand` and `member` of
a projection. The set of the operand, then its record (`World::record`, C10a's `record_specC`)
and its instances (`insts_of`, exactly those it may be: `ARec.Rep.insts`), then the two loops over
them (RustMustProject.lean). Its set is `formSet` of the projection (`projSet_eq`); when some member
place has no set, the canonical place of the first is the error and those of the others go to
`wanted`, each needed by the projection (`MustNeeds.member`). The bound: `projB`, two steps and two
per instance, the instances at most the cells after the record. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Link.QueryClose Lemma.Ir.Record

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {G : List Key → Prop}

/-- **The bound of `project_set`** on the measure of the world. -/
noncomputable def projB (gE g : Nat → Nat) (D : Finset Place) (x : Nat) : Nat :=
  (mF gE g D)^[2 * (mF gE g D)^[2] x + 2] x

theorem grows_projB {gE g : Nat → Nat} (hgE : Monotone gE) (hg : Grows g) (D : Finset Place) :
    Grows (projB gE g D) := by
  have hF := grows_mF hgE hg D
  refine ⟨fun a b hab => ?_, fun n => ?_⟩
  · unfold projB
    have h1 : (mF gE g D)^[2] a ≤ (mF gE g D)^[2] b := iterate_mono hF 2 hab
    exact (iterate_mono hF _ hab).trans (iterate_le_iterate hF (by omega) _)
  · exact le_iterate hF _ n

theorem projB_steps {F : Nat → Nat} (hF : Grows F) {x0 w2 n : Nat} (h2 : w2 ≤ F^[2] x0)
    (hn : n ≤ F^[2] x0) :
    F^[n] w2 ≤ F^[2 * F^[2] x0 + 2] x0 ∧
      ∀ w3, w3 ≤ F^[n] w2 → F^[n] w3 ≤ F^[2 * F^[2] x0 + 2] x0 := by
  have h3 : F^[n] w2 ≤ F^[n + 2] x0 := by
    rw [Function.iterate_add_apply]
    exact iterate_mono hF n h2
  refine ⟨h3.trans (iterate_le_iterate hF (by omega) _), fun w3 hw3 => ?_⟩
  have h4 : F^[n] w3 ≤ F^[n + (n + 2)] x0 := by
    rw [Function.iterate_add_apply]
    exact iterate_mono hF n (hw3.trans h3)
  exact h4.trans (iterate_le_iterate hF (by omega) _)

/-- The member place of an instance: of its member declaration. -/
theorem memberPlace_some {lab : Nat} {J : Instance} {σ : Place}
    (h : memberPlace? w lab J = some σ) : ∃ D m, w.ctx.prog.definitions[J.definition]? = some D ∧
      D.member lab = some m ∧ σ = ⟨J.frame lab, m.expr⟩ := by
  unfold memberPlace? memberOf? at h
  cases hD : w.ctx.prog.definitions[J.definition]? with
  | none => simp [hD] at h
  | some D =>
    cases hm : D.member lab with
    | none => simp [hD, hm] at h
    | some m =>
      simp only [hD, hm, Option.bind_some, Option.map_some, Option.some.injEq] at h
      exact ⟨D, m, rfl, hm, h.symm⟩

/-- **The meet of the member sets is that of `formSet`** over the instances the operand may be. -/
theorem projSet_eq {lab : Nat} {Js : List Instance} {op : Place}
    (hI : ∀ j, MayOut w op (.val (.inst j)) ↔ j ∈ Js) :
    interM w A lab Js Js.length = {k | ∀ j, MayOut w op (.val (.inst j)) → ∀ D m,
      w.ctx.prog.definitions[j.definition]? = some D → D.member lab = some m →
        k ∈ mustSet w A ⟨j.frame lab, m.expr⟩} := by
  ext key
  simp only [interM, List.take_length, Set.mem_ofPred_eq]
  constructor
  · intro h j hj D m hD hm
    have h1 := h j ((hI j).mp hj)
    have hp : memberPlace? w lab j = some ⟨j.frame lab, m.expr⟩ := by
      simp [memberPlace?, memberOf?, hD, hm]
    unfold memberSet at h1
    rw [hp] at h1
    exact h1
  · intro h J hJ
    unfold memberSet
    cases hp : memberPlace? w lab J with
    | none => exact Set.mem_univ _
    | some σ =>
      obtain ⟨D, m, hD, hm, rfl⟩ := memberPlace_some hp
      exact h J ((hI J).mpr hJ) D m hD hm

/-- A member place of an instance the operand may be is needed by the projection. -/
theorem memIn_needs {lab : Nat} {Js : List Instance} {Φ : Frame} {e : Expr} {ds : Finset Nat}
    {ty : Ty} (hI : ∀ j, MayOut w ⟨Φ, e⟩ (.val (.inst j)) ↔ j ∈ Js) {σ : Place}
    (h : MemIn w lab Js Js.length σ) : MustNeeds w ⟨Φ, .project e lab ds ty⟩ σ := by
  obtain ⟨J, hJ, hσ⟩ := h
  rw [List.take_length] at hJ
  obtain ⟨D, m, hD, hm, rfl⟩ := memberPlace_some hσ
  exact .member ((hI J).mpr hJ) hD hm

/-- **`Musts::project_set`**: `formSet` of the projection, or the canonical place (not computed) of
a place it needs, and those of the other member places with no set after `wanted`. -/
theorem project_set_spec {gE g : Nat → Nat} {Ask : List Key → Place → Prop} {D : Finset Place}
    (hwe : WfExprs nodes) (hgE : Monotone gE) (hg : Grows g) (hc : WCtx nodes ctx w)
    (hR : RecallFSpec nodes w false g)
    (hens : ∀ σ, EnsureAt nodes ctx w A false gE G Ask D σ)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    {ms : eval.query.machine.Musts} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {T : List Key} (hM : MWorld nodes ctx w false G W heap ps T)
    (hms : MustsRep heap w A ps ms) {frame eu lu : Usize} {Φ : Frame} {e : Expr} {lab : Nat}
    {ds : Finset Nat} {ty : Ty} (hΦ : FrameRep nodes heap frame.val Φ)
    (he : ExprRep nodes eu.val e) (hl : NatRep lu lab)
    (hAsk : ∀ T', T <+: T' → G T' → ∀ σ, MustNeeds w ⟨Φ, .project e lab ds ty⟩ σ → Ask T' σ)
    {wanted : alloc.vec.Vec eval.outcome.Place}
    (hroom : wanted.val.length + 2 * projB gE g D (wl W heap ps T) + 2 ≤ Usize.max) :
    eval.query.machine.Musts.project_set ms W heap frame eu lu wanted ⦃ r => ∃ ps' T',
      MStep nodes ctx w false G W heap ps T r.2.1 r.2.2.1 ps' T' ∧ MustsRep r.2.2.1 w A ps' ms ∧
      wl r.2.1 r.2.2.1 ps' T' ≤ projB gE g D (wl W heap ps T) ∧
      (∀ s, r.1 = .Ok s → r.2.2.2 = wanted ∧
        KSet r.2.2.1 s (formSet w (mustSet w A) Φ (.project e lab ds ty))) ∧
      (∀ y, r.1 = .Err y →
        GetErr nodes w r.2.1 r.2.2.1 ps' T' ms (MustNeeds w ⟨Φ, .project e lab ds ty⟩) y ∧
        ∃ extra, r.2.2.2.val = wanted.val ++ extra ∧
          extra.length ≤ projB gE g D (wl W heap ps T) ∧ ∀ z ∈ extra,
          GetErr nodes w r.2.1 r.2.2.1 ps' T' ms (MustNeeds w ⟨Φ, .project e lab ds ty⟩) z) ⦄ := by
  have hF := grows_mF hgE hg D
  have hPB := grows_projB hgE hg D
  have h2B : (mF gE g D)^[2] (wl W heap ps T) ≤ projB gE g D (wl W heap ps T) :=
    iterate_le_iterate hF (by omega) _
  have h1B : (mF gE g D)^[0 + 1] (wl W heap ps T) ≤ projB gE g D (wl W heap ps T) :=
    (iterate_le_iterate hF (by omega) _).trans h2B
  unfold eval.query.machine.Musts.project_set
  refine spec_bind (get_runF (F := mF gE g D) (j := 0) (q := { frame := frame, expr := eu })
    hwe hF (canF_le_mF hgE D) hens hcan (MStep.refl hM) hms (by simp) (by omega) ⟨hΦ, he⟩
    (fun T' h1 h2 => hAsk T' h1 h2 _ .operand)) ?_
  rintro ⟨r1, W1, heap1⟩ ⟨ps1, T1, hst1, -, hms1, hwl1, hok1, herr1⟩
  dsimp only at hst1 hms1 hwl1 hok1 herr1
  cases r1 with
  | Err y =>
    show (Std.bind (core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Err y : core.result.Result eval.query.machine.KeySet eval.outcome.Place)) _) ⦃ _ ⦄
    rw [branch_err', bind_ok]
    show (Std.bind (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      eval.query.machine.KeySet (core.convert.FromSame eval.outcome.Place) (.Err y)) _) ⦃ _ ⦄
    rw [from_residual_err', bind_ok, spec_ok]
    refine ⟨ps1, T1, hst1, hms1, hwl1.trans h1B, (fun s h => by cases h), fun y' hy => ?_⟩
    cases hy
    refine ⟨getErr_imp (fun σ h => by rw [h]; exact .operand) (herr1 y rfl), [], by simp, by simp,
      fun z hz => nomatch hz⟩
  | Ok val =>
    have hval := hok1 val rfl
    show (Std.bind (core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok val : core.result.Result eval.query.machine.KeySet eval.outcome.Place)) _) ⦃ _ ⦄
    rw [branch_ok', bind_ok]
    have hwl1' : wl W1 heap1 ps1 T1 ≤ mF gE g D (wl W heap ps T) := by simpa using hwl1
    have hrec1 := rec_le_mF (g := g) hgE hg D (wl W1 heap1 ps1 T1)
    have hm2 : mF gE g D (wl W1 heap1 ps1 T1) ≤ (mF gE g D)^[2] (wl W heap ps T) := by
      rw [Function.iterate_succ_apply']
      exact hF.1 hwl1'
    have hcF1 := canF_le_mF (g := g) hgE D (wl W1 heap1 ps1 T1)
    refine spec_bind (record_specC (p := { frame := frame, expr := eu }) (π := ⟨Φ, e⟩) hg hR
      (hens _) hst1.state ⟨frameRep_mono (nodesMono_refl nodes) hst1.ext hΦ, he⟩
      (hAsk T1 hst1.tpre hst1.state.run _ .operand) (by omega) (by omega)) ?_
    rintro ⟨orec, W2, heap2⟩ ⟨ps2, T2, a, hst2, -, hrr, hrep, hwl2⟩
    dsimp only at hst2 hrr hrep hwl2
    have hst12 := hst1.trans hst2
    have hms2 := mustsRep_mono hst2.ext hst2.pre hms1
    have hwl2' : wl W2 heap2 ps2 T2 ≤ (mF gE g D)^[2] (wl W heap ps T) := by omega
    refine spec_bind (insts_of_spec hrr.1) ?_
    intro js hjs
    have hn : a.rep.parts.insts.length ≤ (mF gE g D)^[2] (wl W heap ps T) := by
      have h1 := rep_insts_le hrr.1
      have h2 := cells_le_wl W2 heap2 ps2 T2
      omega
    have hI : ∀ j, MayOut w ⟨Φ, e⟩ (.val (.inst j)) ↔ j ∈ a.rep.parts.insts := hrep.insts
    obtain ⟨hb3, hb4⟩ := projB_steps hF hwl2' hn
    change _ ≤ projB gE g D (wl W heap ps T) at hb3
    unfold eval.query.machine.Musts.project_set_loop0
    refine spec_bind (lacks_loop_spec (B := wl W2 heap2 ps2 T2) hwe hgE hg hc hens hl hjs
      (fun T' h1 h2 σ hσ => hAsk T' (hst12.tpre.trans h1) h2 σ (memIn_needs hI hσ))
      (by omega) (W2, heap2, alloc.vec.Vec.new eval.outcome.Place, 0#usize)
      ⟨ps2, T2, by simp, MStep.refl hst2.state, hms2, by simp, by simp, by simp,
        fun _ σ hσ => by obtain ⟨J, hJ, -⟩ := hσ; simp at hJ⟩) ?_
    rintro x ⟨W3, heap3, missing, ps3, T3, rfl, hst3, hms3, hwl3, hml, herr3, hall3⟩
    have hst13 := hst12.trans hst3
    have hcells3 : heap3.cells.val.length + ps3.length + 2 ≤ wl W3 heap3 ps3 T3 :=
      cells_le_wl W3 heap3 ps3 T3
    have hb3' : wl W3 heap3 ps3 T3 ≤ projB gE g D (wl W heap ps T) := hwl3.trans hb3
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
      refine spec_bind (sets_loop_spec (W0 := W3) (B := wl W3 heap3 ps3 T3) hwe hgE hg hc hens hcan hl
        (hjs.imp fun _ _ h => heapExtends_instance hst3.ext h)
        (fun T' h1 h2 σ hσ => hAsk T' (hst13.tpre.trans h1) h2 σ (memIn_needs hI hσ)) hH
        (by have := hb4 _ hwl3; change _ ≤ projB gE g D (wl W heap ps T) at this; omega) (W3, heap3, eval.query.machine.KeySet.All, 0#usize)
        ⟨ps3, T3, by simp, MStep.refl hst3.state, hms3, by simp,
          by show KSet heap3 .All (interM w A lab a.rep.parts.insts 0); rw [interM_zero]; rfl⟩) ?_
      rintro x ⟨W4, heap4, all, ps4, T4, rfl, hst4, hms4, hwl4, hall4⟩
      show (do
        let ks ← eval.query.machine.KeySet.union val all
        ok (core.result.Result.Ok ks, W4, heap4, wanted)) ⦃ _ ⦄
      have hb4' : wl W4 heap4 ps4 T4 ≤ projB gE g D (wl W heap ps T) := hwl4.trans (hb4 _ hwl3)
      have hcells4 : heap4.cells.val.length + ps4.length + 2 ≤ wl W4 heap4 ps4 T4 :=
        cells_le_wl W4 heap4 ps4 T4
      have hext14 := (hst2.trans (hst3.trans hst4)).ext
      refine spec_bind (ks_union_spec (kSet_mono hext14 hval) hall4 (by omega)) ?_
      intro ks hks
      rw [spec_ok]
      refine ⟨ps4, T4, hst13.trans hst4, hms4, hb4', fun s' hs' => ?_, fun y hy => by cases hy⟩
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
      refine spec_bind (wanted_loop_spec missing wanted (by omega)) ?_
      intro wanted1 hw1
      have hp1 : missing.val[0]? = some p1 := by rw [hpr]; rfl
      rw [vec_index_ok hp1, bind_ok, spec_ok]
      refine ⟨ps3, T3, hst13, hms3, hb3', (fun s' hs' => by cases hs'), fun y hy => ?_⟩
      cases hy
      refine ⟨getErr_imp (fun σ h => memIn_needs hI h) (herr3 p1 (by rw [hpr]; simp)),
        missing.val.drop 1, hw1, by rw [List.length_drop]; omega, fun z hz => ?_⟩
      exact getErr_imp (fun σ h => memIn_needs hI h) (herr3 z (List.mem_of_mem_drop hz))

end Lemma.Link.QueryMust
