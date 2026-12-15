module
public import Proofs.Machine.BytesMustSets
public import Proofs.Query.RustMustUnion

/-! Route B, layer 6 (rd-run-19): **`Musts::union_of` in the ledger** (`union_of_specL`): the
union of the sets of the places of some expressions in a frame, or the canonical place, not
computed, of the first place whose set is not computed (`GetErr`). No room premise: the ledger
bounds the world (`MWorldL.small_le`). -/

@[expose] public section

open Classical Lemma.Machine

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Link.RoomLedger

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {A : Annotations} {G : List Key → Prop}

/-- The invariant of the loop of `union_of` over the expressions `E` in the frame `Φ`. -/
def UInvL (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World)
    (A : Annotations) (G : List Key → Prop) (ms : eval.query.machine.Musts)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key)
    (Φ : Frame) (E : List Expr)
    (x : WTup (eval.heap.Heap × eval.query.machine.KeySet × Option eval.outcome.Place × Usize)) :
    Prop :=
  ∃ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (acc : eval.query.machine.KeySet) (need : Option eval.outcome.Place) (j : Usize),
    x = tup W (heap, acc, need, j) ∧ j.val ≤ E.length ∧
    MustStepL nodes Λ ctx w false G W0 heap0 ps0 T0 W heap ps T ∧ MustsRep heap w A ps ms ∧
    (need = none → KSet heap acc (unionUpTo (mustSet w A) Φ E j.val)) ∧
    (∀ y, need = some y → GetErrAt nodes w heap ps T ms (FinishedCanon W) (fun σ => ∃ e ∈ E, σ = ⟨Φ, e⟩) y)

/-- What the loop of `union_of` gives. -/
def UPostL (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World)
    (A : Annotations) (G : List Key → Prop) (ms : eval.query.machine.Musts)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key)
    (Φ : Frame) (E : List Expr)
    (x : WTup (eval.heap.Heap × eval.query.machine.KeySet × Option eval.outcome.Place)) : Prop :=
  ∃ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (acc : eval.query.machine.KeySet) (need : Option eval.outcome.Place),
    x = tup W (heap, acc, need) ∧
    MustStepL nodes Λ ctx w false G W0 heap0 ps0 T0 W heap ps T ∧ MustsRep heap w A ps ms ∧
    (need = none → KSet heap acc (unionUpTo (mustSet w A) Φ E E.length)) ∧
    (∀ y, need = some y → GetErrAt nodes w heap ps T ms (FinishedCanon W) (fun σ => ∃ e ∈ E, σ = ⟨Φ, e⟩) y)

def unionBody (ms : eval.query.machine.Musts) (frame : Usize) (es : Slice Usize) :
    FoldInput → Result (ControlFlow FoldInput FoldOutput) :=
  (fun (p1, a1, t1, r2, k1, i5, i6, pt1, v7, v8, v9, v10, v11, v12, i7, i8,
      kt3, kt4, r3, dt1, kt5, v13, heap1, acc1, need1, i9) =>
      eval.query.machine.Musts.union_of_loop.body ms frame es p1 a1 t1 r2 k1
      i5 i6 pt1 v7 v8 v9 v10 v11 v12 i7 i8 kt3 kt4 r3 dt1 kt5 v13 heap1 acc1
      need1 i9)

def UnionPath (ms : eval.query.machine.Musts) (frame : Usize) (es : Slice Usize)
    (W : eval.query.world.World) (h : eval.heap.Heap) :=
  FoldPath (unionBody ms frame es) (FoldWork ms frame es eval.query.machine.KeySet.union)
    W h (fun s => eval.query.machine.KeySet.none = ok s)

/-- **The loop of `union_of`.** -/
theorem union_of_loop_specL {Ask : List Key → Place → Prop}
    (hwe : WfExprs nodes)
    (hens : ∀ σ, EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A false Λ.SD G Ask σ)
    {ms : eval.query.machine.Musts} (cache : CacheKeys ms.sets) {W0 : eval.query.world.World} {heap0 : eval.heap.Heap}
    {ps0 : List Place} {T0 : List Key} {frame : Usize} {Φ : Frame} {es : Slice Usize}
    {E : List Expr} (hΦ : FrameRep nodes heap0 frame.val Φ)
    (hE : List.Forall₂ (ExprRep nodes) (es.val.map (·.val)) E)
    (hAsk : ∀ T, T0 <+: T → G T → ∀ e ∈ E, Ask T ⟨Φ, e⟩)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    (x : WTup (eval.heap.Heap × eval.query.machine.KeySet × Option eval.outcome.Place × Usize))
    (hx : UInvL nodes Λ ctx w A G ms W0 heap0 ps0 T0 Φ E x) :
    loop (unionBody ms frame es) x ⦃ z =>
      History (unionBody ms frame es) (FoldWork ms frame es eval.query.machine.KeySet.union) x z ∧
      UPostL nodes Λ ctx w A G ms W0 heap0 ps0 T0 Φ E z ⦄ := by
  have hEl : E.length = es.val.length := by have := hE.length_eq; simpa using this.symm
  apply history
    (measure := fun q => 2 * (E.length - (wx q).2.2.2.val) + (wx q).2.2.1.elim 1 (fun _ => 0))
    (inv := UInvL nodes Λ ctx w A G ms W0 heap0 ps0 T0 Φ E)
  · rintro x ⟨W1, heap1, ps1, T1, acc, need, j, rfl, hj, hst, hms, hacc, herr⟩
    dsimp only [tup, unionBody]
    unfold eval.query.machine.Musts.union_of_loop.body
    cases need with
    | some y =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨trivial, W1, heap1, ps1, T1, acc, some y, rfl, hst, hms, ?_, herr⟩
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
        have hmem : eE ∈ E := List.mem_of_getElem? heE
        have hAsk1 := hAsk T1 hst.tpre hst.state.run eE hmem
        refine spec_bind (with_call (musts_get_specL (W := W1) (π := ⟨Φ, eE⟩) hwe (hens _) hst.stateL hms
          (q := { frame := frame, expr := u })
          ⟨frameRep_mono (nodesMono_refl nodes) hst.ext hΦ, huE⟩ hAsk1)) ?_
        rintro ⟨r2, W2, heap2⟩ ⟨get, ps2, T2, π', hst2, -, hdone, hms2, hok, herr2⟩
        dsimp only at hst2 hdone hms2 hok herr2
        have hst12 := hst.trans hst2
        have hcells := hst2.stateL.small_le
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
            eval.query.machine.KeySet.union acc s = ok q.1 ∧
            KSet heap2 q.1 (unionUpTo (mustSet w A) Φ E j.val ∪ mustSet w A ⟨Φ, eE⟩)) ?_ ?_
          · refine spec_bind (with_call (ks_union_spec (kSet_mono hst2.ext (hacc rfl)) hs (by omega))) ?_
            rintro acc2 ⟨built,hacc2⟩
            rw [spec_ok]
            exact ⟨rfl, built, hacc2⟩
          rintro ⟨acc2, need2⟩ ⟨hn2, built, hacc2⟩
          dsimp only at hn2 hacc2 ⊢
          subst hn2
          rw [hj1, bind_ok, spec_ok]
          refine ⟨⟨W1,heap1,acc,j,u,W2,heap2,j1,_,rfl,hu,lookupAt cache get,acc2,built,
              unionKeys hst2.stateL.ok.h64 built (keySetRoom hacc2 (mustHeap hst2.stateL)),rfl⟩,
            ⟨W2, heap2, ps2, T2, acc2, none, j1, rfl, by omega, hst12, hms2,
            fun _ => ?_, fun _ h => nomatch h⟩, ?_⟩
          · rw [hj1', unionUpTo_succ _ _ heE]
            exact hacc2
          · simp only [wx, tup, Option.elim]
            omega
        | Err y =>
          show (Std.bind (ok (acc, some y))
            (fun q => Std.bind (j + 1#usize) (fun i7 => ok (cont (tup W2 (heap2, q.1, q.2, i7))))))
            ⦃ _ ⦄
          rw [bind_ok, hj1, bind_ok, spec_ok]
          refine ⟨⟨W1,heap1,acc,j,u,W2,heap2,j1,_,rfl,hu,lookupAt cache get,rfl⟩,
            ⟨W2, heap2, ps2, T2, acc, some y, j1, rfl, by omega, hst12, hms2,
            (fun h => nomatch h), fun y' hy => ?_⟩, ?_⟩
          · cases hy
            obtain ⟨c, hpr, hc, hk, hcc⟩ := herr2 y rfl
            exact ⟨c, ⟨Φ, eE⟩, π', ⟨eE, hmem, rfl⟩, hdone, hpr, hc, hk, hcc⟩
          · simp only [wx, tup, Option.elim]
            omega
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hje : j.val = E.length := by rw [hEl]; scalar_tac
        refine ⟨trivial, W1, heap1, ps1, T1, acc, none, rfl, hst, hms, fun _ => ?_,
          fun _ h => nomatch h⟩
        rw [← hje]
        exact hacc rfl
  · exact hx

/-- **`Musts::union_of`**: the union of the sets of the places of `E` in `Φ`, or the canonical place
(not computed) of the first place of `E` whose set is not computed. -/
theorem union_of_specL {Ask : List Key → Place → Prop}
    (hwe : WfExprs nodes)
    (hens : ∀ σ, EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A false Λ.SD G Ask σ)
    {ms : eval.query.machine.Musts} (cache : CacheKeys ms.sets) {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {T : List Key} (hM : MWorldL nodes Λ ctx w false G W heap ps T)
    (hms : MustsRep heap w A ps ms) {frame : Usize} {Φ : Frame} {es : Slice Usize}
    {E : List Expr} (hΦ : FrameRep nodes heap frame.val Φ)
    (hE : List.Forall₂ (ExprRep nodes) (es.val.map (·.val)) E)
    (hAsk : ∀ T', T <+: T' → G T' → ∀ e ∈ E, Ask T' ⟨Φ, e⟩)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π') :
    eval.query.machine.Musts.union_of ms W heap frame es ⦃ r =>
      UnionPath ms frame es W heap r.1 r.2.1 r.2.2 ∧ ∃ ps' T',
      MustStepL nodes Λ ctx w false G W heap ps T r.2.1 r.2.2 ps' T' ∧ MustsRep r.2.2 w A ps' ms ∧
      (∀ s, r.1 = .Ok s → KSet r.2.2 s (unionUpTo (mustSet w A) Φ E E.length)) ∧
      (∀ y, r.1 = .Err y →
        GetErrAt nodes w r.2.2 ps' T' ms (FinishedCanon r.2.1) (fun σ => ∃ e ∈ E, σ = ⟨Φ, e⟩) y) ⦄ := by
  unfold eval.query.machine.Musts.union_of
  refine spec_bind (with_call (ks_none_spec heap)) ?_
  rintro acc ⟨new,hacc⟩
  unfold eval.query.machine.Musts.union_of_loop
  refine spec_bind (union_of_loop_specL hwe hens cache hΦ hE hAsk hcan
    (tup W (heap, acc, none, 0#usize))
    ⟨W, heap, ps, T, acc, none, 0#usize, rfl, by simp, MustStepL.refl hM, hms,
      fun _ => by show KSet heap acc (unionUpTo (mustSet w A) Φ E 0); rw [unionUpTo_zero]; exact hacc, fun _ h => nomatch h⟩) ?_
  rintro x ⟨path,W', heap', ps', T', acc', need', rfl, hst, hms', hacc', herr'⟩
  dsimp only [tup]
  cases need' with
  | none =>
    show (ok (core.result.Result.Ok acc', W', heap') : Result _) ⦃ _ ⦄
    rw [spec_ok]
    exact ⟨⟨acc,acc',none,new,emptyKeys hM new hacc,path,rfl⟩,
      ps', T', hst, hms', (fun s h => by cases h; exact hacc' rfl),
      fun y h => by cases h⟩
  | some y =>
    show (ok (core.result.Result.Err y, W', heap') : Result _) ⦃ _ ⦄
    rw [spec_ok]
    exact ⟨⟨acc,acc',some y,new,emptyKeys hM new hacc,path,rfl⟩,
      ps', T', hst, hms', (fun s h => by cases h), fun y' h => by cases h; exact herr' y rfl⟩

end Lemma.Link.QueryMust
