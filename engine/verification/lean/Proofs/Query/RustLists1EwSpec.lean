module

public import Proofs.Query.BodyDirect
public import Proofs.Query.RustLists1Ew
public import Proofs.Query.RustLists1Join

/-! **`elementwise_spec`**, the whole `elementwise` of
`astep/lists.rs` (`filter`, `sort`, `sum`, `product`) over the one list `v` of a list place pinned
to it.

The element places (`element_places_spec`); `need_in_order` over them: they are read in order up
to and with the first one given with an empty set (`readPrefix`); its error is the first of those
not given, read by a step of the operator after outcomes of the world (`ew_errRead`), and the
others of those not given go to `more`; a place given with an empty set gives nothing. When all are
given and none is empty, the flags of their reps (`ew_loop0_spec`): a `Top` one gives `Top` with no
parts (`ew_top_exact`); otherwise the final violation when one may be one (`ew_fin_exact`) and,
when each may be a value, the search in the mode `values` with the fixed entry of the list
(`ew_searchAt`, `SearchAt.ok`, `witOutF_ew`). The list and the element places are read exactly when
the operator has an outcome (`ew_exact`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family

variable {w : Late.World} {A : Annotations} {«at» : eval.query.astep.lists.At} {heap : eval.heap.Heap}
  {gv : List Place} {R : Place → ARec} {Φ : Ir.Frame} {x l e : Expr} {vI : Usize} {v : Value}
  {ts : List Thunk}

theorem readPrefix_sublist (qs : List Place) (R : Place → ARec) (πs : List Place) :
    (readPrefix qs R πs).Sublist πs := by
  induction πs with
  | nil => simp [readPrefix]
  | cons π πs ih =>
    simp only [readPrefix]
    split
    · exact (List.nil_sublist πs).cons_cons π
    · exact ih.cons_cons π

theorem ewX_bodyOp (hX : EwX x l e) : x.bodyOp? = some (l, e) := by
  rcases hX with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> rfl

/-- **The search of `elementwise`**: the mode `values`, with the list fixed at the list place, over
element places that are not `Top`. -/
theorem ew_searchAt (P : ListAt w A «at» heap gv R Φ x l vI v ts) (hX : EwX x l e)
    (hnt : ∀ ρ ∈ elementPlaces x Φ ts e, ∀ q, (R ρ).rep ≠ .top q) :
    SearchAt w A «at».look heap gv R «at».place ⟨Φ, x⟩ .Values
      [{ place := «at».rho, outcome := .Val vI }] (ewF ⟨Φ, l⟩ v) where
  toRepsAt := P.reps
  toPlaceAt := P.place
  fam := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨l, e, hX⟩)))))
  step := searchStep_values
  keyed := fun _ h => by
    rcases hX with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> rcases h with h | h <;> cases h
  fix := by
    refine ⟨by simp [ewF], ?_, ?_, ?_⟩ <;> intro e' he' <;> obtain rfl := List.mem_singleton.mp he'
    · exact P.reps.recs _ P.list
    · exact P.reps.goods _ P.list
    · exact P.wit
  fixRep := .cons ⟨P.rho, .val P.val⟩ .nil
  fixLen := by
    have : 4294967295 ≤ Usize.max := by scalar_tac
    simp only [ewF, List.length_cons, List.length_nil]
    omega
  known := by
    intro l' fb rv h
    rcases hX with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases h
  values := by
    intro _ M rs o hF hs ρ hρ hn _ q
    obtain ⟨rfl, -⟩ := (ew_step hX P.elems (extOf_ewF.mp hF) rs o).mp hs
    rcases List.mem_cons.mp hρ with rfl | h
    · rw [ofEntries_ewF] at hn
      simp at hn
    · exact hnt ρ h q

open Classical in
/-- The reads that a rule over a list adds when it has an outcome: the list place and the element
places. -/
theorem ew_reads_spec {nodes : List ir.program.Node} (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {rho : eval.outcome.Place} {ρl : Place} (hl : PlaceRep nodes heap rho ρl)
    {pv : alloc.vec.Vec eval.outcome.Place} {πs : List Place}
    (hpv : List.Forall₂ (PlaceRep nodes heap) pv.val πs) {g : eval.query.astep.Gathered} {C : ARep}
    {rs : List Place} {any : Bool} (hg : GatheredRep nodes heap g C rs any)
    (hroom : rs.length + πs.length + 3 ≤ Usize.max) {β : Type}
    (k : eval.query.astep.Gathered → Result β) {Q : β → Prop}
    (hk : ∀ g', GatheredRep nodes heap g' C (readsAdd rs (ρl :: πs)) any → k g' ⦃ Q ⦄) :
    (do
      let g2 ← Lemma.Link.QueryLists.directRead g rho
      let g3 ← Lemma.Link.QueryLists.directReadPlaces g2 (alloc.vec.Vec.deref pv)
      k g3) ⦃ Q ⦄ := by
  refine spec_bind (gathered_read_spec hn hw hg hl (by omega)) ?_
  rintro g2 ⟨hg2, -⟩
  refine spec_bind (elementwise_reads_spec hn hw hg2 hpv ?_) ?_
  · have : (if ρl ∈ rs then rs else rs ++ [ρl]).length ≤ rs.length + 1 := by
      split <;> simp
    have := length_readsAdd (if ρl ∈ rs then rs else rs ++ [ρl]) πs
    omega
  rintro g3 ⟨hg3, -⟩
  exact hk g3 hg3

open Classical in
theorem ew_search_after (P : ListAt w A «at» heap gv R Φ x l vI v ts) (hX : EwX x l e)
    (hnt : ∀ ρ ∈ elementPlaces x Φ ts e, ∀ q, (R ρ).rep ≠ .top q)
    {heap1 : eval.heap.Heap} (hk1 : Kept «at».look.ctx.program.exprs.nodes.val heap heap1) :
    SearchAt w A «at».look heap1 gv R «at».place ⟨Φ, x⟩ .Values
      [{ place := «at».rho, outcome := .Val vI }] (ewF ⟨Φ, l⟩ v) := by
  have hx1 := hk1.1
  have hrho1 := placeRep_mono (nodesMono_refl _) hx1 P.rho
  have S0 := ew_searchAt P hX hnt
  exact
    { toRepsAt := S0.toRepsAt.mono hk1
      toPlaceAt := S0.toPlaceAt.mono hx1
      fam := S0.fam
      step := S0.step
      keyed := S0.keyed
      fix := S0.fix
      fixRep := .cons ⟨hrho1, .val (heapExtends_value hx1 P.val)⟩ .nil
      fixLen := S0.fixLen
      known := S0.known.mono hx1 (fun _ _ h => h)
      values := S0.values }

/-- **`elementwise`** of `astep/lists.rs` over the one list `v` (at `vI`) of its list place, for an
operator `x` of `EwX` with the body `e` (at `eI`). -/
theorem elementwise_after (P : ListAt w A «at» heap gv R Φ x l vI v ts) {eI : Usize}
    (hX : EwX x l e) (he : ExprRep «at».look.ctx.program.exprs.nodes.val eI.val e)
    {g : eval.query.astep.Gathered} {Ag : ARep} {rs : List Place} {any : Bool}
    {T : Outcome → Prop} (hg : GatheredRep «at».look.ctx.program.exprs.nodes.val heap g Ag rs any)
    (hAg : Exact (Clo T) Ag)
    {more : alloc.vec.Vec eval.outcome.Place} (hmore : more.val.length + ts.length ≤ Usize.max)
    (hroomR : rs.length + ts.length + 3 ≤ Usize.max)
    (run : BodySearch)
    (valid : ∀ tv pv h1, directElements heap «at».place vI eI = ok ((tv,pv),h1) →
      (∀ ρ ∈ elementPlaces x Φ ts e, ∀ q, (R ρ).rep ≠ .top q) →
      ∀ S : SearchAt w A «at».look h1 gv R «at».place ⟨Φ, x⟩ .Values
        [{ place := «at».rho, outcome := .Val vI }] (ewF ⟨Φ, l⟩ v),
      ∀ fixed : Slice eval.outcome.Entry, fixed.val = [{ place := «at».rho, outcome := .Val vI }] →
        run h1 fixed ⦃ SearchPost S.loop (alloc.vec.Vec.new eval.outcome.Place) ⦄) :
    bodyAfter heap «at» vI eI g more run ⦃ r =>
      OverPost «at».look.ctx.program.exprs.nodes.val w A heap gv ⟨Φ, x⟩ rs T more r ⦄ := by
  classical
  set nodes := «at».look.ctx.program.exprs.nodes.val with hnodes
  have hn : WfExprs nodes := P.reps.env.wf.1.1
  have hw : WfHeap nodes heap := P.reps.env.wf.2.2.1
  have F := P.reps.env.fam
  have hgπ := P.place.good
  have hEx := P.reps.recs
  have hpin := P.pin
  have hv := P.elems
  have hbig : 4294967295 ≤ Usize.max := by scalar_tac
  have hn30 : ts.length ≤ stepRoom := P.room.asList_len P.val hv
  have hr40 : heap.cells.val.length ≤ heapRoom := P.room.1
  have hπl : (elementPlaces x Φ ts e).length = ts.length := elementPlaces_length _ _
  have hρn : (⟨Φ, l⟩ : Place) ∉ elementPlaces x Φ ts e := Decide.not_mem_elementPlaces _ _ _ _ _
  have hel : ¬ (⟨Φ, x⟩ : Place).IsElement := ewX_notElement hX
  have hrig := fun u => ew_result F hX hgπ u
  obtain ⟨hO, hRd⟩ := ew_exact (w := w) (Φ := Φ) hX hpin hv P.fix
  have hstep : ∀ M rs o, M ⟨Φ, l⟩ = some (.val v) →
      (Step w.ctx M ⟨Φ, x⟩ rs o ↔ rs = ⟨Φ, l⟩ :: elementPlaces x Φ ts e ∧
        ∃ os, Gets M (elementPlaces x Φ ts e) os ∧ strict os (ewVal w.ctx Φ ts x) = some o) :=
    fun M rs o hM => ew_step hX hv hM rs o
  have hSt := strictLike_strict (elementPlaces x Φ ts e) (ewVal w.ctx Φ ts x)
  have hfp := ewVal_notPresent w.ctx Φ ts hX
  have hReads : ∀ ρ, (∃ M rs o, Late.AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs) ↔
      (∃ o, StepOut w ⟨Φ, x⟩ o) ∧ (ρ = ⟨Φ, l⟩ ∨ ρ ∈ elementPlaces x Φ ts e) := by
    intro ρ
    rw [hRd ρ]
    exact and_congr_left fun _ => exists_congr fun o => (hO o).symm
  unfold bodyAfter
  obtain ⟨⟨⟨tv, pv⟩, heap1⟩, hep, hG1, -, hpv⟩ := spec_imp_exists
    (element_places_spec hw hn P.room «at».place vI eI P.val hv P.place.rep.1 P.place.rep.2 he)
  rw [hep, bind_ok]
  dsimp only at hG1 hpv
  obtain ⟨hx1, hw1, hl1, hcs1f⟩ := hG1
  have hcs1 := hcs1f P.room.2
  have hk1 : Kept nodes heap heap1 := ⟨hx1, hw1, hcs1⟩
  have hrr1 := readRepsRep_mono hx1 P.reps.reps
  have hg1 := gatheredRep_mono hx1 hg
  have hpv' : List.Forall₂ (PlaceRep nodes heap1) (alloc.vec.Vec.deref pv).val
      (elementPlaces x Φ ts e) := by
    rw [Lemma.Proofs.deref_val]
    exact hpv
  obtain ⟨⟨r1, more1⟩, hne, miss, hmiss, herr, hstop, herrk, hok1, hok0, hmore1⟩ := spec_imp_exists
    (need_in_order_spec hn hw1 hrr1 hpv' more (by omega))
  simp only [uncurry,hne,bind_ok]
  dsimp only at herr hstop herrk hok1 hok0 hmore1
  cases r1 with
  | Err h =>
    simp only [spec_ok]
    refine ⟨hk1, fun h' hh' => ?_, fun u hu => by cases hu⟩
    cases hh'
    cases h with
    | Stop s => exact absurd rfl (hstop s)
    | Need q =>
      have hhd := (herr q).mp rfl
      obtain ⟨tl, rfl⟩ : ∃ tl, miss = q :: tl := by
        cases miss with
        | nil => cases hhd
        | cons a t => simp only [List.head?_cons, Option.some.injEq] at hhd; exact ⟨t, by rw [hhd]⟩
      obtain ⟨σ, σs, hq, hσs, hfl⟩ := List.forall₂_cons_left_iff.mp hmiss
      refine ⟨σ, σs, tl, hq, by simpa using hmore1, hσs, ?_, fun ρ hρ => ?_⟩
      · rw [← hfl]
        exact ((readPrefix_sublist _ _ _).nodup (Lemma.Link.Lists.lb_elementPlaces_nodup x Φ ts e)).filter _
      · rw [← hfl, List.mem_filter] at hρ
        exact ⟨of_decide_eq_true hρ.2, wanted_element F hgπ (ewX_bodyOp hX) (fun h => P.fix h)
          ((hpin _).mpr rfl) hv ((readPrefix_sublist _ _ _).subset hρ.1)⟩
  | Ok b =>
    have hmnil : miss = [] := by
      cases hm : miss with
      | nil => rfl
      | cons q _ =>
        have := (herr q).mpr (by simp [hm])
        cases this
    subst hmnil
    have hmoreE : more1.val = more.val := by simpa using hmore1
    -- no outcome: what was gathered stays
    have hnoOut : ∀ (heap2 : eval.heap.Heap) (g1 : eval.query.astep.Gathered) (C : ARep),
        Kept nodes heap heap2 → GatheredRep nodes heap2 g1 C rs g1.any →
        Exact (Clo (Union T (StepOut w ⟨Φ, x⟩))) C → (∀ o, ¬ StepOut w ⟨Φ, x⟩ o) →
        OverPost nodes w A heap gv ⟨Φ, x⟩ rs T more (.Ok (), heap2, g1, more1) := by
      intro heap2 g1 C hk2 hgC hC hnone
      refine ⟨hk2, fun h hh => (by cases hh), fun u hu => ⟨hmoreE, C, rs, hgC, hC, id, fun ρ => ?_⟩⟩
      rw [hReads]
      simp [hnone]
    have hsame : (∀ o, ¬ StepOut w ⟨Φ, x⟩ o) → Exact (Clo (Union T (StepOut w ⟨Φ, x⟩))) Ag :=
      fun hnone => exact_congr (clo_congr fun o => by simp [RecordJoin.Union, hnone o]) hAg
    -- an outcome: the list and the element places are read
    have hsomeOut : ∀ (heap2 : eval.heap.Heap) (g3 : eval.query.astep.Gathered) (C : ARep)
        (any2 : Bool), Kept nodes heap heap2 →
        GatheredRep nodes heap2 g3 C (readsAdd rs (⟨Φ, l⟩ :: elementPlaces x Φ ts e)) any2 →
        Exact (Clo (Union T (StepOut w ⟨Φ, x⟩))) C → (∃ o, StepOut w ⟨Φ, x⟩ o) →
        OverPost nodes w A heap gv ⟨Φ, x⟩ rs T more (.Ok (), heap2, g3, more1) := by
      intro heap2 g3 C any2 hk2 hgC hC hsome
      refine ⟨hk2, fun h hh => (by cases hh), fun u hu => ⟨hmoreE, C, _,
        ⟨hgC.1, hgC.2.1, rfl⟩, hC, fun hnd => nodup_readsAdd hnd _, fun ρ => ?_⟩⟩
      rw [hReads]
      simp [hsome, mem_readsAdd]
    cases b with
    | false =>
      simp only [spec_ok]
      obtain ⟨ρ, hρ, hs⟩ := hok0 rfl
      have hnone : ∀ o, ¬ StepOut w ⟨Φ, x⟩ o := fun o ho =>
        fold_empty hρ (fun y hy => (Decide.rep_isEmpty (hEx ρ hs.1)).mp hs.2 ⟨y, hy⟩) o
          ((hO o).mp ho)
      exact hnoOut heap1 g Ag hk1 ⟨hg1.1, hg1.2.1, rfl⟩ (hsame hnone) hnone
    | true =>
      have hall' := hok1 rfl
      have hall : ∀ ρ ∈ elementPlaces x Φ ts e, ρ ∈ gv := fun ρ h => (hall' ρ h).1
      have hA' : ∀ ρ ∈ elementPlaces x Φ ts e, Late.ARec.Rep w ρ (R ρ) := fun ρ h => hEx ρ (hall ρ h)
      refine spec_bind (ew_loop0_spec hn hw1 _ _ _ _ hrr1 hpv hall) ?_
      rintro ⟨e0, t0, f0, v0⟩ hfl
      simp only [foldFlags, Prod.mk.injEq] at hfl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hfl
      simp only [Std.uncurry_apply_pair]
      have hrho1 : PlaceRep nodes heap1 «at».rho ⟨Φ, l⟩ :=
        placeRep_mono (nodesMono_refl _) hx1 P.rho
      have hszAg : Ag.size ≤ 3 * heap1.cells.val.length := repRep_size hg1.1
      cases hemp : ((elementPlaces x Φ ts e).map fun ρ => (R ρ).rep).any ARep.isEmptyB with
      | true =>
        simp only [↓reduceIte, spec_ok]
        have hnone := ew_empty_none hO hA' hemp
        exact hnoOut heap1 g Ag hk1 ⟨hg1.1, hg1.2.1, rfl⟩ (hsame hnone) hnone
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases htop : ((elementPlaces x Φ ts e).map fun ρ => (R ρ).rep).any ARep.isTop with
        | true =>
          simp only [↓reduceIte]
          refine spec_bind (top_rep_spec nodes heap1) ?_
          intro r1 hr1
          obtain ⟨hxT, hsomeT⟩ := ew_top_exact hO hA' hSt hrig hemp htop
          have h0 : topR.size = 0 := rfl
          refine spec_bind (gathered_join_rep_spec hw1 hg1 hr1 (by omega) hAg hxT) ?_
          rintro g2 ⟨C, hgC, hC, -⟩
          refine ew_reads_spec hn hw1 hrho1 hpv hgC (by omega)
            (fun g3 => ok (core.result.Result.Ok (), heap1, g3, more1)) fun g3 hg3 => ?_
          exact (spec_ok _).mpr (hsomeOut heap1 g3 C _ hk1 hg3 hC hsomeT)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          set fin := ((elementPlaces x Φ ts e).map fun ρ => (R ρ).rep).any ARep.isFin with hfin
          refine spec_bind (Pₘ := fun g2 => ∃ C any2, GatheredRep nodes heap1 g2 C rs any2 ∧
              Exact (Clo (Union T (FinOut w ⟨Φ, x⟩ fin))) C) ?_ ?_
          · have hfx := ew_fin_exact hO hA' hSt hfp hemp htop
            rw [← hfin] at hfx
            cases hf : fin
            · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
              exact ⟨Ag, any, hg1, exact_congr (clo_congr fun o => by
                simp [RecordJoin.Union, FinOut]) hAg⟩
            · simp only [↓reduceIte]
              rw [hf] at hfx
              simp only [↓reduceIte] at hfx
              refine spec_bind (final_rep_spec nodes heap1) ?_
              intro r1 hr1
              have h0 : (ARep.plain true AParts.empty).size = 0 := rfl
              refine spec_mono (gathered_join_rep_spec hw1 hg1 hr1 (by omega) hAg hfx) ?_
              rintro g2 ⟨C, hgC, hC, -⟩
              exact ⟨C, true, hgC, hC⟩
          rintro g2 ⟨C2, any2, hgC2, hC2⟩
          have hU := ew_union hO hA' hSt htop
          rw [← hfin] at hU
          have hiff := ew_any_iff hO hA' hSt hemp htop
          rw [← hfin] at hiff
          cases hvv : ((elementPlaces x Φ ts e).map fun ρ => (R ρ).rep).all ARep.foldValues with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hnov := fold_noValues (f := ewVal w.ctx Φ ts x) hA' htop hvv
            have hC2' : Exact (Clo (Union T (StepOut w ⟨Φ, x⟩))) C2 := by
              refine exact_congr (clo_congr fun o => ?_) hC2
              simp only [RecordJoin.Union, hU o]
              exact ⟨fun h => h.imp_right Or.inl, fun h => h.imp_right fun h' =>
                h'.elim id fun h'' => (hnov o h'').elim⟩
            cases hf : fin with
            | true =>
              simp only [↓reduceIte]
              refine ew_reads_spec hn hw1 hrho1 hpv hgC2 (by omega)
                (fun g3 => ok (core.result.Result.Ok (), heap1, g3, more1)) fun g3 hg3 => ?_
              exact (spec_ok _).mpr (hsomeOut heap1 g3 C2 _ hk1 hg3 hC2' (hiff.mpr (Or.inl hf)))
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
              refine hnoOut heap1 g2 C2 hk1 ⟨hgC2.1, hgC2.2.1, rfl⟩ hC2' fun o ho => ?_
              rcases hiff.mp ⟨o, ho⟩ with h | ⟨o', h⟩
              · rw [hf] at h; cases h
              · exact hnov o' h
          | true =>
            simp only [↓reduceIte, lift, bind_ok]
            have hnt : ∀ ρ ∈ elementPlaces x Φ ts e, ∀ q, (R ρ).rep ≠ .top q := by
              intro ρ hρ q hq
              have := fold_notTop htop ρ hρ
              rw [hq] at this
              cases this
            have S1 := ew_search_after P hX hnt hk1
            have hreads : ∀ M rs o, ExtOf (ewF ⟨Φ, l⟩ v) M → Step w.ctx M ⟨Φ, x⟩ rs o →
                ∀ ρ ∈ rs, Memo.ofEntries (ewF ⟨Φ, l⟩ v) ρ = none → ρ ∈ gv := by
              intro M rs o hF hs ρ hρ hn0
              obtain ⟨rfl, -⟩ := (hstep M rs o (extOf_ewF.mp hF)).mp hs
              rcases List.mem_cons.mp hρ with rfl | h
              · rw [ofEntries_ewF] at hn0
                simp at hn0
              · exact hall ρ h
            refine spec_bind (valid tv pv heap1 hep hnt S1 _ rfl) ?_
            rintro ⟨res, heap3, more3⟩ hpost
            simp only [Std.uncurry_apply_pair]
            cases res with
            | Err h =>
              cases h with
              | Stop s =>
                rw [spec_ok]
                obtain ⟨hk3, hs⟩ := hpost
                refine ⟨hk1.trans hk3, fun h hh => ?_, fun u hu => by cases hu⟩
                cases hh
                exact hs
              | Need q =>
                exfalso
                obtain ⟨-, π', ms, tl, -, -, hmiss', -⟩ := hpost
                obtain ⟨gs, ⟨hr, -⟩, hk⟩ := (hmiss' π').mp List.mem_cons_self
                exact no_missF S1.total hreads gs π' hr hk
            | Ok values =>
              obtain ⟨hk3, -, ⟨hfit, a, rs3, hg3, hex, -, hsa⟩, -⟩ := S1.ok hpost
              have hWV := witOutF_ew (w := w) (R := R) hρn hel hstep hSt hA' htop
              have hg2' := gatheredRep_mono hk3.1 hgC2
              have hk13 := hk1.trans hk3
              have hrho3 : PlaceRep nodes heap3 «at».rho ⟨Φ, l⟩ :=
                placeRep_mono (nodesMono_refl _) hk3.1 hrho1
              have hpv3 : List.Forall₂ (PlaceRep nodes heap3) pv.val (elementPlaces x Φ ts e) :=
                hpv.imp fun _ _ hp => placeRep_mono (nodesMono_refl _) hk3.1 hp
              have hcells : heap3.cells.val.length ≤ heapRoom + 5 := hfit
              cases hva : values.any with
              | false =>
                simp only [hva, Bool.false_eq_true, ↓reduceIte, bind_ok, Std.uncurry_apply_pair]
                have hnoW : ∀ o, ¬ ValOut w (elementPlaces x Φ ts e) (ewVal w.ctx Φ ts x) o :=
                  fun o h => by
                    have := hsa.mpr ⟨o, (hWV o).mpr h⟩
                    rw [hva] at this
                    cases this
                have hC2' : Exact (Clo (Union T (StepOut w ⟨Φ, x⟩))) C2 := by
                  refine exact_congr (clo_congr fun o => ?_) hC2
                  simp only [RecordJoin.Union, hU o]
                  exact ⟨fun h => h.imp_right Or.inl, fun h => h.imp_right fun h' =>
                    h'.elim id fun h'' => (hnoW o h'').elim⟩
                cases hf : fin with
                | true =>
                  simp only [↓reduceIte]
                  refine ew_reads_spec hn hk3.2.1 hrho3 hpv3 hg2' (by omega)
                    (fun g3 => ok (core.result.Result.Ok (), heap3, g3, more1)) fun g3 hg3 => ?_
                  exact (spec_ok _).mpr
                    (hsomeOut heap3 g3 C2 _ hk13 hg3 hC2' (hiff.mpr (Or.inl hf)))
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
                  refine hnoOut heap3 g2 C2 hk13 ⟨hg2'.1, hg2'.2.1, rfl⟩ hC2' fun o ho => ?_
                  rcases hiff.mp ⟨o, ho⟩ with h | ⟨o', h⟩
                  · rw [hf] at h; cases h
                  · exact hnoW o' h
              | true =>
                have hs1 := repRep_size hg2'.1
                have hs2 := repRep_size hg3.1
                obtain ⟨g4, hj4, C, hgC, hC, -⟩ := spec_imp_exists
                  (gathered_join_rep_spec hk3.2.1 hg2' hg3.1 (by omega) hC2 hex)
                simp only [hva, ↓reduceIte, hj4, bind_ok, Std.uncurry_apply_pair]
                obtain ⟨o3, ho3⟩ := hsa.mp hva
                refine ew_reads_spec hn hk3.2.1 hrho3 hpv3 hgC (by omega)
                  (fun g3 => ok (core.result.Result.Ok (), heap3, g3, more1)) fun g3 hg3' => ?_
                refine (spec_ok _).mpr (hsomeOut heap3 g3 C _ hk13 hg3'
                  (exact_congr (clo_congr fun o => ?_) hC)
                  ⟨o3, (hU o3).mpr (Or.inr ((hWV o3).mp ho3))⟩)
                simp only [RecordJoin.Union, hU o, or_assoc]
                exact or_congr_right (or_congr_right (hWV o))

theorem elementwise_spec (P : ListAt w A «at» heap gv R Φ x l vI v ts) {eI : Usize}
    (hX : EwX x l e) (he : ExprRep «at».look.ctx.program.exprs.nodes.val eI.val e)
    {g : eval.query.astep.Gathered} {Ag : ARep} {rs : List Place} {any : Bool}
    {T : Outcome → Prop} (hg : GatheredRep «at».look.ctx.program.exprs.nodes.val heap g Ag rs any)
    (hAg : Exact (Clo T) Ag)
    {more : alloc.vec.Vec eval.outcome.Place} (hmore : more.val.length + ts.length ≤ Usize.max)
    (hroomR : rs.length + ts.length + 3 ≤ Usize.max) :
    Lemma.Size.directEw heap «at» vI eI g more ⦃ r =>
      OverPost «at».look.ctx.program.exprs.nodes.val w A heap gv ⟨Φ, x⟩ rs T more r ⦄ := by
  rw [body_direct]
  exact elementwise_after P hX he hg hAg hmore hroomR _
    (fun _ _ _ _ _ S fixed eq => S.search fixed eq _ (by simp))

end Lemma.Link.QueryLists
