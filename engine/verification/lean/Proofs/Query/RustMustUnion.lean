module
public import Proofs.Query.RustMustRun
public import Proofs.Steps.ListsMemo

/-! Part C10b of goal 5, run 1: **`Musts::union_of`** (`machine.rs`): the union of the sets of the
places of some expressions in a frame (`unionUpTo` of all of them), or the canonical place, not
computed, of the first place whose set is not computed (`GetErr`). Each `get` is a step of the world
whose measure grows by at most `canF` (`grows_canF`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {G : List Key → Prop}

theorem grows_canF {gE : Nat → Nat} (hgE : Monotone gE) (D : Finset Place) : Grows (canF gE D) := by
  have h := grows_iterate (grows_ensH hgE) (ensN D.card)
  refine ⟨fun a b hab => ?_, fun n => ?_⟩
  · unfold canF
    have := h.1 hab
    omega
  · unfold canF
    have := h.2 n
    omega

/-- The union of the sets `S` of the places of the first `j` expressions of `E` in the frame `Φ`. -/
def unionUpTo (S : Place → Set Key) (Φ : Frame) (E : List Expr) (j : Nat) : Set Key :=
  {k | ∃ i < j, ∃ e, E[i]? = some e ∧ k ∈ S ⟨Φ, e⟩}

theorem unionUpTo_zero (S : Place → Set Key) (Φ : Frame) (E : List Expr) :
    unionUpTo S Φ E 0 = ∅ := by
  ext k
  simp [unionUpTo]

theorem unionUpTo_succ (S : Place → Set Key) (Φ : Frame) {E : List Expr} {j : Nat} {e : Expr}
    (he : E[j]? = some e) : unionUpTo S Φ E (j + 1) = unionUpTo S Φ E j ∪ S ⟨Φ, e⟩ := by
  ext k
  simp only [unionUpTo, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi, e', he', hk⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact Or.inl ⟨i, hi, e', he', hk⟩
    · rw [he] at he'
      cases he'
      exact Or.inr hk
  · rintro (⟨i, hi, e', he', hk⟩ | hk)
    · exact ⟨i, by omega, e', he', hk⟩
    · exact ⟨j, by omega, e, he, hk⟩

/-- What `get` stops with: the canonical place `π'` (by its id `c`, decided as its own, with no set
yet) of a place `σ` of `P`. -/
def GetErrAt (nodes : List ir.program.Node) (w : World) (heap : eval.heap.Heap)
    (ps : List Place) (T : List Key) (ms : eval.query.machine.Musts)
    (status : Usize → Prop) (P : Place → Prop) (x : eval.outcome.Place) : Prop :=
  ∃ (c : Usize) (σ π' : Place), P σ ∧ Done w T σ π' ∧ PlaceRep nodes heap x π' ∧
    ps[c.val]? = some π' ∧ keyGet ms.index c.val 0 0 = none ∧ status c

abbrev GetErr (nodes : List ir.program.Node) (w : World) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (T : List Key) (ms : eval.query.machine.Musts) :=
  GetErrAt nodes w heap ps T ms (fun c => W.canon.val[c.val]? = some (some c))

theorem getErrAt_mono {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} {T T' : List Key} {ms : eval.query.machine.Musts} {P : Place → Prop}
    {status status' : Usize → Prop} {x : eval.outcome.Place}
    (hst : MStep nodes ctx w false G W heap ps T W' heap' ps' T')
    (hs : ∀ c, status c → status' c) (h : GetErrAt nodes w heap ps T ms status P x) :
    GetErrAt nodes w heap' ps' T' ms status' P x := by
  obtain ⟨c, σ, π', hP, hd, hx, hc, hk, hcc⟩ := h
  exact ⟨c, σ, π', hP, done_prefix hst.tpre hd, placeRep_mono (nodesMono_refl nodes) hst.ext hx,
    getElem?_of_prefix hst.pre hc, hk, hs c hcc⟩

theorem getErr_mono {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} {T T' : List Key} {ms : eval.query.machine.Musts} {P : Place → Prop}
    {x : eval.outcome.Place} (hst : MStep nodes ctx w false G W heap ps T W' heap' ps' T')
    (h : GetErr nodes w W heap ps T ms P x) : GetErr nodes w W' heap' ps' T' ms P x :=
  getErrAt_mono hst (fun _ hc => hst.keeps.2.1 _ _ hc) h

/-- The invariant of the loop of `union_of` over the expressions `E` in the frame `Φ`. -/
def UInv (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World) (A : Annotations)
    (G : List Key → Prop) (gE : Nat → Nat) (D : Finset Place) (ms : eval.query.machine.Musts)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key)
    (Φ : Frame) (E : List Expr)
    (x : WTup (eval.heap.Heap × eval.query.machine.KeySet × Option eval.outcome.Place × Usize)) :
    Prop :=
  ∃ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (acc : eval.query.machine.KeySet) (need : Option eval.outcome.Place) (j : Usize),
    x = tup W (heap, acc, need, j) ∧ j.val ≤ E.length ∧
    MStep nodes ctx w false G W0 heap0 ps0 T0 W heap ps T ∧ MustsRep heap w A ps ms ∧
    wl W heap ps T ≤ (canF gE D)^[j.val] (wl W0 heap0 ps0 T0) ∧
    (need = none → KSet heap acc (unionUpTo (mustSet w A) Φ E j.val)) ∧
    (∀ y, need = some y → GetErr nodes w W heap ps T ms (fun σ => ∃ e ∈ E, σ = ⟨Φ, e⟩) y)

/-- What the loop of `union_of` gives. -/
def UPost (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World) (A : Annotations)
    (G : List Key → Prop) (gE : Nat → Nat) (D : Finset Place) (ms : eval.query.machine.Musts)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key)
    (Φ : Frame) (E : List Expr)
    (x : WTup (eval.heap.Heap × eval.query.machine.KeySet × Option eval.outcome.Place)) : Prop :=
  ∃ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (acc : eval.query.machine.KeySet) (need : Option eval.outcome.Place),
    x = tup W (heap, acc, need) ∧
    MStep nodes ctx w false G W0 heap0 ps0 T0 W heap ps T ∧ MustsRep heap w A ps ms ∧
    wl W heap ps T ≤ (canF gE D)^[E.length] (wl W0 heap0 ps0 T0) ∧
    (need = none → KSet heap acc (unionUpTo (mustSet w A) Φ E E.length)) ∧
    (∀ y, need = some y → GetErr nodes w W heap ps T ms (fun σ => ∃ e ∈ E, σ = ⟨Φ, e⟩) y)

/-- **The loop of `union_of`.** -/
theorem union_of_loop_spec {gE : Nat → Nat} {Ask : List Key → Place → Prop} {D : Finset Place}
    (hwe : WfExprs nodes) (hgE : Monotone gE)
    (hens : ∀ σ, EnsureAt nodes ctx w A false gE G Ask D σ)
    {ms : eval.query.machine.Musts} {W0 : eval.query.world.World} {heap0 : eval.heap.Heap}
    {ps0 : List Place} {T0 : List Key} {frame : Usize} {Φ : Frame} {es : Slice Usize}
    {E : List Expr} (hΦ : FrameRep nodes heap0 frame.val Φ)
    (hE : List.Forall₂ (ExprRep nodes) (es.val.map (·.val)) E)
    (hAsk : ∀ T, T0 <+: T → G T → ∀ e ∈ E, Ask T ⟨Φ, e⟩)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    (hroom : 2 * (canF gE D)^[E.length] (wl W0 heap0 ps0 T0) + 2 ≤ Usize.max)
    (x : WTup (eval.heap.Heap × eval.query.machine.KeySet × Option eval.outcome.Place × Usize))
    (hx : UInv nodes ctx w A G gE D ms W0 heap0 ps0 T0 Φ E x) :
    loop (fun (p1, a1, t1, r2, k1, i5, i6, pt1, v7, v8, v9, v10, v11, v12, i7, i8,
      kt3, kt4, r3, dt1, kt5, v13, heap1, acc1, need1, i9) =>
      eval.query.machine.Musts.union_of_loop.body ms frame es p1 a1 t1 r2 k1
      i5 i6 pt1 v7 v8 v9 v10 v11 v12 i7 i8 kt3 kt4 r3 dt1 kt5 v13 heap1 acc1
      need1 i9) x ⦃ UPost nodes ctx w A G gE D ms W0 heap0 ps0 T0 Φ E ⦄ := by
  have hF := grows_canF hgE D
  have hEl : E.length = es.val.length := by have := hE.length_eq; simpa using this.symm
  apply loop.spec_decr_nat
    (measure := fun q => 2 * (E.length - (wx q).2.2.2.val) + (wx q).2.2.1.elim 1 (fun _ => 0))
    (inv := UInv nodes ctx w A G gE D ms W0 heap0 ps0 T0 Φ E)
  · rintro x ⟨W1, heap1, ps1, T1, acc, need, j, rfl, hj, hst, hms, hwl, hacc, herr⟩
    dsimp only [tup]
    unfold eval.query.machine.Musts.union_of_loop.body
    have hjB : (canF gE D)^[j.val] (wl W0 heap0 ps0 T0) ≤ (canF gE D)^[E.length] (wl W0 heap0 ps0 T0) := iterate_le_iterate hF hj _
    cases need with
    | some y =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨W1, heap1, ps1, T1, acc, some y, rfl, hst, hms, hwl.trans hjB, ?_, herr⟩
      intro h
      simp at h
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      by_cases hlt : j < Slice.len es
      · simp only [hlt, ↓reduceIte]
        have hlt' : j.val < E.length := by rw [hEl]; scalar_tac
        obtain ⟨u, hu⟩ : ∃ u, es.val[j.val]? = some u :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨eE, heE, huE⟩ : ∃ eE, E[j.val]? = some eE ∧ ExprRep nodes u.val eE := by
          obtain ⟨a, b, ha, hb, hab⟩ := forall₂_getElem?_both hE (i := j.val)
            (by rw [List.length_map]; omega)
          simp only [List.getElem?_map, hu, Option.map_some, Option.some.injEq] at ha
          subst ha
          exact ⟨b, hb, hab⟩
        rw [slice_index_ok hu, bind_ok]
        have hj1B : (canF gE D)^[j.val + 1] (wl W0 heap0 ps0 T0) ≤ (canF gE D)^[E.length] (wl W0 heap0 ps0 T0) :=
          iterate_le_iterate hF (show j.val + 1 ≤ E.length by omega) _
        have hc1 : canF gE D (wl W1 heap1 ps1 T1) ≤ (canF gE D)^[j.val + 1] (wl W0 heap0 ps0 T0) := by
          rw [Function.iterate_succ_apply']
          exact hF.1 hwl
        have hmem : eE ∈ E := List.mem_of_getElem? heE
        have hAsk1 := hAsk T1 hst.tpre hst.state.run eE hmem
        refine spec_bind (musts_get_spec (W := W1) (π := ⟨Φ, eE⟩) hwe (hens _) hst.state hms
          (q := { frame := frame, expr := u })
          ⟨frameRep_mono (nodesMono_refl nodes) hst.ext hΦ, huE⟩ hAsk1
          (by have := hc1.trans hj1B; omega)) ?_
        rintro ⟨r2, W2, heap2⟩ ⟨ps2, T2, π', hst2, hdone, hms2, hwl2, hok, herr2⟩
        dsimp only at hst2 hdone hms2 hwl2 hok herr2
        have hst12 := hst.trans hst2
        have hwl2' : wl W2 heap2 ps2 T2 ≤ (canF gE D)^[j.val + 1] (wl W0 heap0 ps0 T0) :=
          hwl2.trans hc1
        have hcells : heap2.cells.val.length + ps2.length + 2 ≤ wl W2 heap2 ps2 T2 :=
          cells_le_wl W2 heap2 ps2 T2
        obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
        have hj1' : j1.val = j.val + 1 := by simpa using hj1v
        cases r2 with
        | Ok s =>
          have hs : KSet heap2 s (mustSet w A ⟨Φ, eE⟩) := by
            rw [hcan T2 ⟨Φ, eE⟩ π' hst12.state.run (hAsk T2 hst12.tpre hst12.state.run eE hmem)
              hdone]
            exact hok s rfl
          show (Std.bind (Std.bind (eval.query.machine.KeySet.union acc s)
              (fun acc2 => ok (acc2, (none : Option eval.outcome.Place))))
            (fun q => Std.bind (j + 1#usize) (fun i7 => ok (cont (tup W2 (heap2, q.1, q.2, i7))))))
            ⦃ _ ⦄
          refine spec_bind (Pₘ := fun q => q.2 = none ∧
            KSet heap2 q.1 (unionUpTo (mustSet w A) Φ E j.val ∪ mustSet w A ⟨Φ, eE⟩)) ?_ ?_
          · refine spec_bind (ks_union_spec (kSet_mono hst2.ext (hacc rfl)) hs (by omega)) ?_
            intro acc2 hacc2
            rw [spec_ok]
            exact ⟨rfl, hacc2⟩
          rintro ⟨acc2, need2⟩ ⟨hn2, hacc2⟩
          dsimp only at hn2 hacc2 ⊢
          subst hn2
          rw [hj1, bind_ok, spec_ok]
          refine ⟨⟨W2, heap2, ps2, T2, acc2, none, j1, rfl, by omega, hst12, hms2,
            by rw [hj1']; exact hwl2', fun _ => ?_, fun _ h => nomatch h⟩, ?_⟩
          · rw [hj1', unionUpTo_succ _ _ heE]
            exact hacc2
          · simp only [wx, tup, Option.elim]
            omega
        | Err y =>
          show (Std.bind (ok (acc, some y))
            (fun q => Std.bind (j + 1#usize) (fun i7 => ok (cont (tup W2 (heap2, q.1, q.2, i7))))))
            ⦃ _ ⦄
          rw [bind_ok, hj1, bind_ok, spec_ok]
          refine ⟨⟨W2, heap2, ps2, T2, acc, some y, j1, rfl, by omega, hst12, hms2,
            by rw [hj1']; exact hwl2', (fun h => nomatch h), fun y' hy => ?_⟩, ?_⟩
          · cases hy
            obtain ⟨c, hpr, hc, hk, hcc⟩ := herr2 y rfl
            exact ⟨c, ⟨Φ, eE⟩, π', ⟨eE, hmem, rfl⟩, hdone, hpr, hc, hk, hcc⟩
          · simp only [wx, tup, Option.elim]
            omega
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hje : j.val = E.length := by rw [hEl]; scalar_tac
        refine ⟨W1, heap1, ps1, T1, acc, none, rfl, hst, hms, hwl.trans hjB, fun _ => ?_,
          fun _ h => nomatch h⟩
        rw [← hje]
        exact hacc rfl
  · exact hx

/-- **`Musts::union_of`**: the union of the sets of the places of `E` in `Φ`, or the canonical place
(not computed) of the first place of `E` whose set is not computed. -/
theorem union_of_spec {gE : Nat → Nat} {Ask : List Key → Place → Prop} {D : Finset Place}
    (hwe : WfExprs nodes) (hgE : Monotone gE)
    (hens : ∀ σ, EnsureAt nodes ctx w A false gE G Ask D σ)
    {ms : eval.query.machine.Musts} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {T : List Key} (hM : MWorld nodes ctx w false G W heap ps T)
    (hms : MustsRep heap w A ps ms) {frame : Usize} {Φ : Frame} {es : Slice Usize}
    {E : List Expr} (hΦ : FrameRep nodes heap frame.val Φ)
    (hE : List.Forall₂ (ExprRep nodes) (es.val.map (·.val)) E)
    (hAsk : ∀ T', T <+: T' → G T' → ∀ e ∈ E, Ask T' ⟨Φ, e⟩)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    (hroom : 2 * (canF gE D)^[E.length] (wl W heap ps T) + 2 ≤ Usize.max) :
    eval.query.machine.Musts.union_of ms W heap frame es ⦃ r => ∃ ps' T',
      MStep nodes ctx w false G W heap ps T r.2.1 r.2.2 ps' T' ∧ MustsRep r.2.2 w A ps' ms ∧
      wl r.2.1 r.2.2 ps' T' ≤ (canF gE D)^[E.length] (wl W heap ps T) ∧
      (∀ s, r.1 = .Ok s → KSet r.2.2 s (unionUpTo (mustSet w A) Φ E E.length)) ∧
      (∀ y, r.1 = .Err y →
        GetErr nodes w r.2.1 r.2.2 ps' T' ms (fun σ => ∃ e ∈ E, σ = ⟨Φ, e⟩) y) ⦄ := by
  unfold eval.query.machine.Musts.union_of
  refine spec_bind (ks_none_spec heap) ?_
  intro acc hacc
  unfold eval.query.machine.Musts.union_of_loop
  refine spec_bind (union_of_loop_spec hwe hgE hens hΦ hE hAsk hcan hroom
    (tup W (heap, acc, none, 0#usize))
    ⟨W, heap, ps, T, acc, none, 0#usize, rfl, by simp, MStep.refl hM, hms, by simp,
      fun _ => by show KSet heap acc (unionUpTo (mustSet w A) Φ E 0); rw [unionUpTo_zero]; exact hacc, fun _ h => nomatch h⟩) ?_
  rintro x ⟨W', heap', ps', T', acc', need', rfl, hst, hms', hwl, hacc', herr'⟩
  dsimp only [tup]
  cases need' with
  | none =>
    show (ok (core.result.Result.Ok acc', W', heap') : Result _) ⦃ _ ⦄
    rw [spec_ok]
    exact ⟨ps', T', hst, hms', hwl, (fun s h => by cases h; exact hacc' rfl),
      fun y h => by cases h⟩
  | some y =>
    show (ok (core.result.Result.Err y, W', heap') : Result _) ⦃ _ ⦄
    rw [spec_ok]
    exact ⟨ps', T', hst, hms', hwl, (fun s h => by cases h), fun y' h => by cases h; exact herr' y rfl⟩

end Lemma.Link.QueryMust
