module
public import Proofs.Query.RustMustInter

/-! Part C10b of goal 5, run 1: **`Musts::branch_set`** and **`Musts::choose_set`** (`machine.rs`):
`MustChoose` over the branches as read, the last first (`chooseSet_reverse`), or the canonical
place, not computed, of the first place whose set is not computed (`GetErr`). `get_run` is one `get`
in a run of steps from a world `W0`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {G : List Key → Prop}

theorem getErr_imp {status : Usize → Prop} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} {ms : eval.query.machine.Musts} {P P' : Place → Prop}
    {x : eval.outcome.Place} (hP : ∀ σ, P σ → P' σ) (h : GetErrAt nodes w heap ps T ms status P x) :
    GetErrAt nodes w heap ps T ms status P' x := by
  obtain ⟨c, σ, π', hσ, rest⟩ := h
  exact ⟨c, σ, π', hP σ hσ, rest⟩

/-- **One `get` in a run from `W0`**: the `j`-th measure bound becomes the `j + 1`-th. -/
theorem get_run {gE : Nat → Nat} {Ask : List Key → Place → Prop} {D : Finset Place}
    (hwe : WfExprs nodes) (hgE : Monotone gE)
    (hens : ∀ σ, EnsureAt nodes ctx w A false gE G Ask D σ)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    {ms : eval.query.machine.Musts} {W0 W1 : eval.query.world.World}
    {heap0 heap1 : eval.heap.Heap} {ps0 ps1 : List Place} {T0 T1 : List Key} {j : Nat}
    {q : eval.outcome.Place} {π : Place}
    (hst : MStep nodes ctx w false G W0 heap0 ps0 T0 W1 heap1 ps1 T1) (hms : MustsRep heap1 w A ps1 ms)
    (hwl : wl W1 heap1 ps1 T1 ≤ (canF gE D)^[j] (wl W0 heap0 ps0 T0))
    (hroom : (canF gE D)^[j + 1] (wl W0 heap0 ps0 T0) + 2 ≤ Usize.max)
    (hp : PlaceRep nodes heap1 q π) (hAsk : ∀ T', T0 <+: T' → G T' → Ask T' π) :
    eval.query.machine.Musts.get ms W1 heap1 q ⦃ r => ∃ ps' T',
      MStep nodes ctx w false G W0 heap0 ps0 T0 r.2.1 r.2.2 ps' T' ∧
      MStep nodes ctx w false G W1 heap1 ps1 T1 r.2.1 r.2.2 ps' T' ∧ MustsRep r.2.2 w A ps' ms ∧
      wl r.2.1 r.2.2 ps' T' ≤ (canF gE D)^[j + 1] (wl W0 heap0 ps0 T0) ∧
      (∀ s, r.1 = .Ok s → KSet r.2.2 s (mustSet w A π)) ∧
      (∀ x, r.1 = .Err x → GetErr nodes w r.2.1 r.2.2 ps' T' ms (· = π) x) ⦄ := by
  have hc1 : canF gE D (wl W1 heap1 ps1 T1) ≤ (canF gE D)^[j + 1] (wl W0 heap0 ps0 T0) := by
    rw [Function.iterate_succ_apply']
    exact (grows_canF hgE D).1 hwl
  refine spec_mono (musts_get_spec hwe (hens π) hst.state hms hp
    (hAsk T1 hst.tpre hst.state.run) (by omega)) ?_
  rintro ⟨r1, W2, heap2⟩ ⟨ps2, T2, π', hst2, hdone, hms2, hwl2, hok, herr⟩
  have hst12 := hst.trans hst2
  refine ⟨ps2, T2, hst12, hst2, hms2, hwl2.trans hc1, fun s hs => ?_, fun x hx => ?_⟩
  · rw [hcan T2 π π' hst12.state.run (hAsk T2 hst12.tpre hst12.state.run) hdone]
    exact hok s hs
  · obtain ⟨c, hpr, hc, hk, hcc⟩ := herr x hx
    exact ⟨c, π, π', rfl, hdone, hpr, hc, hk, hcc⟩

/-- **`Musts::branch_set`**: the set of the condition, joined with the meet of the set of the value
and the set `R` of the rest. -/
theorem branch_set_spec {gE : Nat → Nat} {Ask : List Key → Place → Prop} {D : Finset Place}
    (hwe : WfExprs nodes) (hgE : Monotone gE)
    (hens : ∀ σ, EnsureAt nodes ctx w A false gE G Ask D σ)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    {ms : eval.query.machine.Musts} {W0 W1 : eval.query.world.World}
    {heap0 heap1 : eval.heap.Heap} {ps0 ps1 : List Place} {T0 T1 : List Key} {j : Nat}
    {frame : Usize} {Φ : Frame} {b : ir.program.Branch} {c v : Expr}
    {rest : eval.query.machine.KeySet} {R : Set Key}
    (hst : MStep nodes ctx w false G W0 heap0 ps0 T0 W1 heap1 ps1 T1) (hms : MustsRep heap1 w A ps1 ms)
    (hwl : wl W1 heap1 ps1 T1 ≤ (canF gE D)^[j] (wl W0 heap0 ps0 T0))
    (hroom : 2 * (canF gE D)^[j + 2] (wl W0 heap0 ps0 T0) + 2 ≤ Usize.max)
    (hΦ : FrameRep nodes heap0 frame.val Φ) (hc : ExprRep nodes b.condition.val c)
    (hv : ExprRep nodes b.value.val v) (hrest : KSet heap1 rest R)
    (hAskc : ∀ T', T0 <+: T' → G T' → Ask T' ⟨Φ, c⟩)
    (hAskv : ∀ T', T0 <+: T' → G T' → Ask T' ⟨Φ, v⟩) :
    eval.query.machine.Musts.branch_set ms W1 heap1 frame b rest ⦃ r => ∃ ps' T',
      MStep nodes ctx w false G W0 heap0 ps0 T0 r.2.1 r.2.2 ps' T' ∧ MustsRep r.2.2 w A ps' ms ∧
      wl r.2.1 r.2.2 ps' T' ≤ (canF gE D)^[j + 2] (wl W0 heap0 ps0 T0) ∧
      (∀ s, r.1 = .Ok s → KSet r.2.2 s (mustSet w A ⟨Φ, c⟩ ∪ (mustSet w A ⟨Φ, v⟩ ∩ R))) ∧
      (∀ x, r.1 = .Err x →
        GetErr nodes w r.2.1 r.2.2 ps' T' ms (fun σ => σ = ⟨Φ, c⟩ ∨ σ = ⟨Φ, v⟩) x) ⦄ := by
  have hF := grows_canF hgE D
  have hj12 : (canF gE D)^[j + 1] (wl W0 heap0 ps0 T0) ≤ (canF gE D)^[j + 2] (wl W0 heap0 ps0 T0) :=
    iterate_le_iterate hF (by omega) _
  unfold eval.query.machine.Musts.branch_set
  refine spec_bind (get_run (q := { frame := frame, expr := b.condition }) hwe hgE hens hcan hst hms
    hwl (by omega) ⟨frameRep_mono (nodesMono_refl nodes) hst.ext hΦ, hc⟩ hAskc) ?_
  rintro ⟨r1, W2, heap2⟩ ⟨ps2, T2, hst2, hst12, hms2, hwl2, hok2, herr2⟩
  dsimp only at hst2 hst12 hms2 hwl2 hok2 herr2
  cases r1 with
  | Err y =>
    show (Std.bind (core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Err y : core.result.Result eval.query.machine.KeySet eval.outcome.Place)) _) ⦃ _ ⦄
    rw [branch_err', bind_ok]
    show (Std.bind (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      eval.query.machine.KeySet (core.convert.FromSame eval.outcome.Place) (.Err y)) _) ⦃ _ ⦄
    rw [from_residual_err', bind_ok, spec_ok]
    refine ⟨ps2, T2, hst2, hms2, hwl2.trans hj12, (fun s h => nomatch h), fun x hx => ?_⟩
    cases hx
    exact getErr_imp (fun σ h => Or.inl h) (herr2 y rfl)
  | Ok sc =>
    have hsc := hok2 sc rfl
    show (Std.bind (core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok sc : core.result.Result eval.query.machine.KeySet eval.outcome.Place)) _) ⦃ _ ⦄
    rw [branch_ok', bind_ok]
    refine spec_bind (get_run (q := { frame := frame, expr := b.value }) hwe hgE hens hcan hst2 hms2
      hwl2 (by show (canF gE D)^[j + 2] (wl W0 heap0 ps0 T0) + 2 ≤ Usize.max; omega)
      ⟨frameRep_mono (nodesMono_refl nodes) hst2.ext hΦ, hv⟩ hAskv) ?_
    rintro ⟨r2, W3, heap3⟩ ⟨ps3, T3, hst3, hst23, hms3, hwl3, hok3, herr3⟩
    dsimp only at hst3 hst23 hms3 hwl3 hok3 herr3
    change wl W3 heap3 ps3 T3 ≤ (canF gE D)^[j + 2] (wl W0 heap0 ps0 T0) at hwl3
    have hcells : heap3.cells.val.length + ps3.length + 2 ≤ wl W3 heap3 ps3 T3 :=
      cells_le_wl W3 heap3 ps3 T3
    cases r2 with
    | Err y =>
      show (Std.bind (core.result.Result.Insts.CoreOpsTry.branch
        (core.result.Result.Err y : core.result.Result eval.query.machine.KeySet eval.outcome.Place)) _) ⦃ _ ⦄
      rw [branch_err', bind_ok]
      show (Std.bind (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        eval.query.machine.KeySet (core.convert.FromSame eval.outcome.Place) (.Err y)) _) ⦃ _ ⦄
      rw [from_residual_err', bind_ok, spec_ok]
      refine ⟨ps3, T3, hst3, hms3, hwl3, (fun s h => nomatch h), fun x hx => ?_⟩
      cases hx
      exact getErr_imp (fun σ h => Or.inr h) (herr3 y rfl)
    | Ok sv =>
      show (Std.bind (core.result.Result.Insts.CoreOpsTry.branch
        (core.result.Result.Ok sv : core.result.Result eval.query.machine.KeySet eval.outcome.Place)) _) ⦃ _ ⦄
      rw [branch_ok', bind_ok]
      have hR3 : KSet heap3 rest R := kSet_mono hst23.ext (kSet_mono hst12.ext hrest)
      refine spec_bind (ks_inter_spec hst3.state.wf (hok3 sv rfl) hR3 (by omega)) ?_
      intro ks hks
      refine spec_bind (ks_union_spec (kSet_mono hst23.ext hsc) hks (by omega)) ?_
      intro ks1 hks1
      rw [spec_ok]
      exact ⟨ps3, T3, hst3, hms3, hwl3, fun s h => by cases h; exact hks1,
        fun x h => nomatch h⟩

/-- The branches of a `choose` at a position. -/
theorem branchesRep_get : ∀ {bs : List ir.program.Branch} {bl : List (Expr × Expr)},
    BranchesRep nodes bs bl → ∀ {i : Nat}, i < bs.length →
      ∃ b cv, bs[i]? = some b ∧ bl[i]? = some cv ∧ ExprRep nodes b.condition.val cv.1 ∧
        ExprRep nodes b.value.val cv.2
  | [], _, _, i, hi => by simp at hi
  | _ :: bs, _, h, i, hi => by
    cases h with
    | cons hc hv hr =>
      cases i with
      | zero => exact ⟨_, _, rfl, rfl, hc, hv⟩
      | succ i =>
        obtain ⟨b, cv, h1, h2, h3, h4⟩ := branchesRep_get hr (i := i) (by simpa using hi)
        exact ⟨b, cv, by simpa using h1, by simpa using h2, h3, h4⟩

theorem branchesRep_length : ∀ {bs : List ir.program.Branch} {bl : List (Expr × Expr)},
    BranchesRep nodes bs bl → bs.length = bl.length
  | [], _, h => by cases h; rfl
  | _ :: bs, _, h => by
    cases h with
    | cons _ _ hr => simp [branchesRep_length hr]

/-- The fold of `choose_set` over the first `i` branches. -/
noncomputable def chooseUpTo (S : Place → Set Key) (Φ : Frame) (d : Expr) (bl : List (Expr × Expr))
    (i : Nat) : Set Key :=
  (bl.take i).foldl (fun v b => S ⟨Φ, b.1⟩ ∪ (S ⟨Φ, b.2⟩ ∩ v)) (S ⟨Φ, d⟩)

theorem chooseUpTo_succ (S : Place → Set Key) (Φ : Frame) (d : Expr) {bl : List (Expr × Expr)}
    {i : Nat} {cv : Expr × Expr} (h : bl[i]? = some cv) :
    chooseUpTo S Φ d bl (i + 1) = S ⟨Φ, cv.1⟩ ∪ (S ⟨Φ, cv.2⟩ ∩ chooseUpTo S Φ d bl i) := by
  unfold chooseUpTo
  rw [List.take_add_one, h]
  simp

/-- The places `choose_set` reads. -/
def ChooseP (Φ : Frame) (d : Expr) (bl : List (Expr × Expr)) (σ : Place) : Prop :=
  σ = ⟨Φ, d⟩ ∨ ∃ cv ∈ bl, σ = ⟨Φ, cv.1⟩ ∨ σ = ⟨Φ, cv.2⟩

/-- The invariant of the loop of `choose_set`. -/
def CInv (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World) (A : Annotations)
    (G : List Key → Prop) (gE : Nat → Nat) (D : Finset Place) (ms : eval.query.machine.Musts)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key)
    (Φ : Frame) (d : Expr) (bl : List (Expr × Expr))
    (x : eval.query.world.World × eval.heap.Heap × eval.query.machine.KeySet ×
      Option eval.outcome.Place × Usize) : Prop :=
  ∃ (ps : List Place) (T : List Key), x.2.2.2.2.val ≤ bl.length ∧
    MStep nodes ctx w false G W0 heap0 ps0 T0 x.1 x.2.1 ps T ∧ MustsRep x.2.1 w A ps ms ∧
    wl x.1 x.2.1 ps T ≤ (canF gE D)^[1 + 2 * x.2.2.2.2.val] (wl W0 heap0 ps0 T0) ∧
    (x.2.2.2.1 = none → KSet x.2.1 x.2.2.1 (chooseUpTo (mustSet w A) Φ d bl x.2.2.2.2.val)) ∧
    (∀ y, x.2.2.2.1 = some y → GetErr nodes w x.1 x.2.1 ps T ms (ChooseP Φ d bl) y)

/-- What the loop of `choose_set` gives. -/
def CPost (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World) (A : Annotations)
    (G : List Key → Prop) (gE : Nat → Nat) (D : Finset Place) (ms : eval.query.machine.Musts)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key)
    (Φ : Frame) (d : Expr) (bl : List (Expr × Expr))
    (x : WTup (eval.heap.Heap × eval.query.machine.KeySet × Option eval.outcome.Place)) : Prop :=
  ∃ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (v : eval.query.machine.KeySet) (need : Option eval.outcome.Place),
    x = tup W (heap, v, need) ∧
    MStep nodes ctx w false G W0 heap0 ps0 T0 W heap ps T ∧ MustsRep heap w A ps ms ∧
    wl W heap ps T ≤ (canF gE D)^[1 + 2 * bl.length] (wl W0 heap0 ps0 T0) ∧
    (need = none → KSet heap v (chooseUpTo (mustSet w A) Φ d bl bl.length)) ∧
    (∀ y, need = some y → GetErr nodes w W heap ps T ms (ChooseP Φ d bl) y)

/-- **The loop of `choose_set`.** -/
theorem choose_set_loop_spec {gE : Nat → Nat} {Ask : List Key → Place → Prop} {D : Finset Place}
    (hwe : WfExprs nodes) (hgE : Monotone gE)
    (hens : ∀ σ, EnsureAt nodes ctx w A false gE G Ask D σ)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    {ms : eval.query.machine.Musts} {W0 : eval.query.world.World} {heap0 : eval.heap.Heap}
    {ps0 : List Place} {T0 : List Key} {frame : Usize} {Φ : Frame} {d : Expr}
    {bs : Slice ir.program.Branch} {bl : List (Expr × Expr)}
    (hΦ : FrameRep nodes heap0 frame.val Φ) (hb : BranchesRep nodes bs.val bl)
    (hAsk : ∀ T, T0 <+: T → G T → ∀ σ, ChooseP Φ d bl σ → Ask T σ)
    (hroom : 2 * (canF gE D)^[1 + 2 * bl.length] (wl W0 heap0 ps0 T0) + 2 ≤ Usize.max)
    (x : eval.query.world.World × eval.heap.Heap × eval.query.machine.KeySet ×
      Option eval.outcome.Place × Usize)
    (hx : CInv nodes ctx w A G gE D ms W0 heap0 ps0 T0 Φ d bl x) :
    loop (fun (world1, heap1, v1, need1, i1) =>
      eval.query.machine.Musts.choose_set_loop.body ms frame bs world1 heap1 v1 need1 i1) x
      ⦃ CPost nodes ctx w A G gE D ms W0 heap0 ps0 T0 Φ d bl ⦄ := by
  have hF := grows_canF hgE D
  have hbl : bs.val.length = bl.length := branchesRep_length hb
  apply loop.spec_decr_nat
    (measure := fun q => 2 * (bl.length - q.2.2.2.2.val) + q.2.2.2.1.elim 1 (fun _ => 0))
    (inv := CInv nodes ctx w A G gE D ms W0 heap0 ps0 T0 Φ d bl)
  · rintro ⟨W1, heap1, v, need, j⟩ ⟨ps1, T1, hj, hst, hms, hwl, hv, herr⟩
    dsimp only at hj hst hms hwl hv herr ⊢
    unfold eval.query.machine.Musts.choose_set_loop.body
    have hjB : (canF gE D)^[1 + 2 * j.val] (wl W0 heap0 ps0 T0) ≤
        (canF gE D)^[1 + 2 * bl.length] (wl W0 heap0 ps0 T0) :=
      iterate_le_iterate hF (by omega) _
    cases need with
    | some y =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      refine ⟨W1, heap1, ps1, T1, v, some y, rfl, hst, hms, hwl.trans hjB, ?_, herr⟩
      intro h
      simp at h
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      by_cases hlt : j < Slice.len bs
      · simp only [hlt, ↓reduceIte]
        have hlt' : j.val < bs.val.length := by scalar_tac
        obtain ⟨b, cv, hbj, hcv, hc, hvv⟩ := branchesRep_get hb hlt'
        rw [slice_index_ok hbj, bind_ok]
        have hj2B : (canF gE D)^[1 + 2 * j.val + 2] (wl W0 heap0 ps0 T0) ≤
            (canF gE D)^[1 + 2 * bl.length] (wl W0 heap0 ps0 T0) :=
          iterate_le_iterate hF (by omega) _
        have hmem : cv ∈ bl := List.mem_of_getElem? hcv
        refine spec_bind (branch_set_spec (j := 1 + 2 * j.val) hwe hgE hens hcan hst hms hwl
          (by omega) hΦ hc hvv (hv rfl)
          (fun T' h1 h2 => hAsk T' h1 h2 _ (Or.inr ⟨cv, hmem, Or.inl rfl⟩))
          (fun T' h1 h2 => hAsk T' h1 h2 _ (Or.inr ⟨cv, hmem, Or.inr rfl⟩))) ?_
        rintro ⟨r, W2, heap2⟩ ⟨ps2, T2, hst2, hms2, hwl2, hok, herr2⟩
        dsimp only at hst2 hms2 hwl2 hok herr2
        obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
        have hj1' : j1.val = j.val + 1 := by simpa using hj1v
        have hwl2' : wl W2 heap2 ps2 T2 ≤ (canF gE D)^[1 + 2 * j1.val] (wl W0 heap0 ps0 T0) := by
          rw [hj1']
          exact hwl2
        cases r with
        | Ok s =>
          show (Std.bind (ok (s, (none : Option eval.outcome.Place)))
            (fun q => Std.bind (j + 1#usize) (fun i2 => ok (cont (W2, heap2, q.1, q.2, i2)))))
            ⦃ _ ⦄
          rw [bind_ok, hj1, bind_ok, spec_ok]
          refine ⟨⟨ps2, T2, by dsimp only; omega, hst2, hms2, hwl2', fun _ => ?_,
            fun _ h => nomatch h⟩, ?_⟩
          · dsimp only
            rw [hj1', chooseUpTo_succ _ _ _ hcv]
            exact hok s rfl
          · dsimp only [Option.elim]
            omega
        | Err y =>
          show (Std.bind (ok (v, some y))
            (fun q => Std.bind (j + 1#usize) (fun i2 => ok (cont (W2, heap2, q.1, q.2, i2)))))
            ⦃ _ ⦄
          rw [bind_ok, hj1, bind_ok, spec_ok]
          refine ⟨⟨ps2, T2, by dsimp only; omega, hst2, hms2, hwl2', (fun h => nomatch h),
            fun y' hy => ?_⟩, ?_⟩
          · cases hy
            refine getErr_imp (fun σ h => ?_) (herr2 y rfl)
            rcases h with h | h
            · exact Or.inr ⟨cv, hmem, Or.inl h⟩
            · exact Or.inr ⟨cv, hmem, Or.inr h⟩
          · dsimp only [Option.elim]
            omega
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hje : j.val = bl.length := by rw [← hbl]; scalar_tac
        refine ⟨W1, heap1, ps1, T1, v, none, rfl, hst, hms, hwl.trans hjB, fun _ => ?_,
          fun _ h => nomatch h⟩
        rw [← hje]
        exact hv rfl
  · exact hx

/-- **`Musts::choose_set`**: `chooseSet` over the branches reversed (`chooseSet_reverse`), or the
canonical place (not computed) of the first place read whose set is not computed. -/
theorem choose_set_spec {gE : Nat → Nat} {Ask : List Key → Place → Prop} {D : Finset Place}
    (hwe : WfExprs nodes) (hgE : Monotone gE)
    (hens : ∀ σ, EnsureAt nodes ctx w A false gE G Ask D σ)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    {ms : eval.query.machine.Musts} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {T : List Key} (hM : MWorld nodes ctx w false G W heap ps T)
    (hms : MustsRep heap w A ps ms) {frame : Usize} {Φ : Frame} {dd : Usize} {d : Expr}
    {bs : Slice ir.program.Branch} {bl : List (Expr × Expr)}
    (hΦ : FrameRep nodes heap frame.val Φ) (hd : ExprRep nodes dd.val d)
    (hb : BranchesRep nodes bs.val bl)
    (hAsk : ∀ T', T <+: T' → G T' → ∀ σ, ChooseP Φ d bl σ → Ask T' σ)
    (hroom : 2 * (canF gE D)^[1 + 2 * bl.length] (wl W heap ps T) + 2 ≤ Usize.max) :
    eval.query.machine.Musts.choose_set ms W heap frame dd bs ⦃ r => ∃ ps' T',
      MStep nodes ctx w false G W heap ps T r.2.1 r.2.2 ps' T' ∧ MustsRep r.2.2 w A ps' ms ∧
      wl r.2.1 r.2.2 ps' T' ≤ (canF gE D)^[1 + 2 * bl.length] (wl W heap ps T) ∧
      (∀ s, r.1 = .Ok s → KSet r.2.2 s (chooseSet (mustSet w A) Φ bl.reverse d)) ∧
      (∀ y, r.1 = .Err y → GetErr nodes w r.2.1 r.2.2 ps' T' ms (ChooseP Φ d bl) y) ⦄ := by
  have hF := grows_canF hgE D
  have h1B : (canF gE D)^[0 + 1] (wl W heap ps T) ≤
      (canF gE D)^[1 + 2 * bl.length] (wl W heap ps T) :=
    iterate_le_iterate hF (by omega) _
  unfold eval.query.machine.Musts.choose_set
  refine spec_bind (get_run (j := 0) (q := { frame := frame, expr := dd }) hwe hgE hens hcan
    (MStep.refl hM) hms (by simp) (by omega) ⟨hΦ, hd⟩
    (fun T' h1 h2 => hAsk T' h1 h2 _ (Or.inl rfl))) ?_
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
    refine ⟨ps1, T1, hst1, hms1, hwl1.trans h1B, (fun s h => nomatch h), fun x hx => ?_⟩
    cases hx
    exact getErr_imp (fun σ h => Or.inl h) (herr1 y rfl)
  | Ok s0 =>
    show (Std.bind (core.result.Result.Insts.CoreOpsTry.branch
      (core.result.Result.Ok s0 : core.result.Result eval.query.machine.KeySet eval.outcome.Place)) _) ⦃ _ ⦄
    rw [branch_ok', bind_ok]
    unfold eval.query.machine.Musts.choose_set_loop
    refine spec_bind (choose_set_loop_spec hwe hgE hens hcan hΦ hb hAsk hroom
      (W1, heap1, s0, none, 0#usize)
      ⟨ps1, T1, by simp, hst1, hms1, by simpa using hwl1, fun _ => ?_, fun _ h => nomatch h⟩) ?_
    · show KSet heap1 s0 (chooseUpTo (mustSet w A) Φ d bl 0)
      simpa [chooseUpTo] using hok1 s0 rfl
    rintro x ⟨W', heap', ps', T', v', need', rfl, hst, hms', hwl, hv', herr'⟩
    cases need' with
    | none =>
      show (ok (core.result.Result.Ok v', W', heap') : Result _) ⦃ _ ⦄
      rw [spec_ok]
      refine ⟨ps', T', hst, hms', hwl, (fun s h => ?_), (fun y h => by cases h)⟩
      cases h
      rw [chooseSet_reverse]
      have := hv' rfl
      rwa [chooseUpTo, List.take_length] at this
    | some y =>
      show (ok (core.result.Result.Err y, W', heap') : Result _) ⦃ _ ⦄
      rw [spec_ok]
      exact ⟨ps', T', hst, hms', hwl, (fun s h => by cases h),
        fun y' h => by cases h; exact herr' y rfl⟩

end Lemma.Link.QueryMust
