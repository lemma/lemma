module

public import Proofs.Query.RustLists2ErrRead
public import Proofs.Query.RustLists2LookCopy
public import Proofs.Query.RustAStepKeyed

/-! **`lookup`** of `astep/lists.rs`, the post
`LookupPost` (RustAStepKeyed.lean) of `abstract_step` at a `lookup`; the `Top`
table too.

The table place or a key place not given is the error (no place added to `more`). Then:
- a place read with no outcome (`any_empty`) and a `Top` key: the empty result
  (`lookup_empty_sets`);
- a `Top` key, the table not `Top` (`any_top`): `topR` joined with the instances of the rows that
  `lookup_row` keeps (`lookup_tables_loop_spec`), the reads the table and the distinct keys
  (`lookup_keyTop_sets`);
- a `Top` table: `topR` (no table walked), the reads the table and the distinct keys, the case
  `TopLookup` of `AStepSets` (`lookup_tableTop_sets`);
- neither `Top`: the search in the mode `Pass` (`search_spec`, `searchTotal_witnesses` with
  `lookup` in `SearchFam`, `lookup_search_sets`); its error is that of the search.

Premises left: at a table place without a `present` source, the pinned premise (`hpu`,
`pinned_unique`), its values tables of distinct rows (`hTab`) and the room of its rows (`hroomR`);
those of the search (`MapPrem`); the rooms. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Link.QueryAStep
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Lemma.Link.QueryWorld (branch_ok' branch_err' from_residual_err' repRep_mono)

theorem lookup_loop5_eq : eval.query.astep.lists.lookup_loop5 =
    eval.query.astep.lists.lookup_loop3 := rfl

theorem lookup_loop4_eq' : eval.query.astep.lists.lookup_loop4 =
    eval.query.astep.lists.lookup_loop2 := rfl

/-- The two branches of `lookup` that give `topR` are the same code. -/
theorem ite_ite_same {α : Type} (a c : Bool) (x y : α) :
    (if a = true then x else if c = true then x else y) = if (a || c) = true then x else y := by
  cases a <;> cases c <;> rfl

theorem topR_size : topR.size = 0 := by
  simp [topR, ARep.size, ARep.parts, AParts.size, AParts.empty]

/-- A set given that is not empty holds an outcome of the place. -/
theorem out_of_nonEmpty {w : World} {ρ : Place} {a : ARec} (hA : ARec.Rep w ρ a)
    (hb : a.rep.isEmptyB = false) : ∃ x, MayOut w ρ x := by
  by_contra hn
  have := (Decide.rep_isEmpty hA).mpr hn
  rw [hb] at this
  cases this

/-- When `lookup` searches (`!table.is_top() && !any_top` after `reps_in_order`): the table place
given and not `Top`, and the distinct key places up to the first one with no outcome (or all of
them) given and not `Top`. The search then opens frames only at those places. -/
def LookGate (w : World) (gv : List Place) (R : Place → ARec) (Φ : Ir.Frame) (t : Expr)
    (ks : List Expr) : Prop :=
  (⟨Φ, t⟩ : Place) ∈ gv ∧ (R ⟨Φ, t⟩).rep.isTop = false ∧ ∃ m,
    (∀ σ ∈ ((lookupKeys ks).1.map fun e => (⟨Φ, e⟩ : Place)).take m,
      σ ∈ gv ∧ (R σ).rep.isTop = false) ∧
    (m = (lookupKeys ks).1.length ∨
      ∃ σ ∈ ((lookupKeys ks).1.map fun e => (⟨Φ, e⟩ : Place)).take m, ∀ x, ¬ MayOut w σ x)

/-- Determinism: **what `lookup` looked up when it ends `Ok`**: the table place given and,
when it may have an outcome, the distinct key places as `reps_in_order` looks them up. The search of
`lookup` misses no place (`lookup_no_miss`, `lookup_no_miss_all`). -/
def LookupDone (gv : List Place) (R : Place → ARec) (Φ : Ir.Frame) (t : Expr) (ks : List Expr) :
    Prop :=
  (⟨Φ, t⟩ : Place) ∈ gv ∧ ((R ⟨Φ, t⟩).rep.isEmptyB = false →
    RIODone gv R ((lookupKeys ks).1.map fun e => (⟨Φ, e⟩ : Place)))

/-- **`lookup`** of `astep/lists.rs` at the place `⟨Φ, .lookup t ks⟩`: the post of `abstract_step`,
and its error, with `more` unchanged, is read by a step of `lookup` after places given with
outcomes of the world (`AStepErrRead`, part EP). -/
theorem lookup_read_spec (Lm : LoopEnv) (Lim : Nat) {w : World} {A : Annotations} {LL : Limits}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {gv : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {more : alloc.vec.Vec eval.outcome.Place} {Φ : Ir.Frame} {t : Expr}
    {ks : List Expr} {Hb Sz : Nat}
    (hn : WfExprs ctx.program.exprs.nodes.val) (hw : WfHeap ctx.program.exprs.nodes.val heap)
    (hcs : CellsSmall heap) (hD : DepthRep ctx.program.exprs.nodes.val heap depths)
    (hrr : ReadRepsRep ctx.program.exprs.nodes.val heap rr gv R)
    (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ)) (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val place.expr.val (.lookup t ks))
    (hlim : limit.val = w.depthLimit)
    (hpu : ¬ MayBePresent w ⟨Φ, t⟩ → (⟨Φ, t⟩ : Place) ∈ gv →
      ∀ o o', MayOut w ⟨Φ, t⟩ o → MayOut w ⟨Φ, t⟩ o' → o = o')
    (hTab : ¬ MayBePresent w ⟨Φ, t⟩ → (⟨Φ, t⟩ : Place) ∈ gv → ∀ v, MayOut w ⟨Φ, t⟩ (.val v) →
      ∃ rows, v = .keyed rows ∧ Distinct rows)
    (hroomR : ¬ MayBePresent w ⟨Φ, t⟩ → ∀ rows, MayOut w ⟨Φ, t⟩ (.val (.keyed rows)) →
      heap.cells.val.length + rows.length + 8 ≤ Usize.max)
    (hroomH : heap.cells.val.length + 8 ≤ Usize.max) (hks : ks.length + 4 ≤ Usize.max)
    (hMap : LookGate w gv R Φ t ks → MapPrem Lm Lim { ctx, reps := rr, limit } place w A LL
      ctx.program.exprs.nodes.val heap gv R ⟨Φ, .lookup t ks⟩ more Hb Sz) :
    eval.query.astep.lists.lookup ctx heap depths { ctx, reps := rr, limit } place more ⦃ r =>
      AStepPost ctx.program.exprs.nodes.val w gv ⟨Φ, .lookup t ks⟩ heap more r ∧
      (∀ q, r.1 = .Err q → r.2.2.2 = more ∧ ∃ σ, PlaceRep ctx.program.exprs.nodes.val r.2.1 q σ ∧
        AStepErrRead w gv ⟨Φ, .lookup t ks⟩ σ) ∧
      (∀ G, (LookGate w gv R Φ t ks → Hb ≤ G) →
        r.2.1.cells.val.length ≤ heap.cells.val.length + G) ∧
      (∀ q, r.1 = .Err q → ¬ LookupDone gv R Φ t ks) ∧
      (∀ res, r.1 = .Ok res → LookupDone gv R Φ t ks) ⦄ := by
  classical
  set nodes := ctx.program.exprs.nodes.val with hnodes
  have hπs := lookup_reads_mem (Φ := Φ) (tb := t) (ks := ks)
  cases hop with
  | lookup hnode htI hes =>
  rename_i tI ksV
  unfold eval.query.astep.lists.lookup
  rw [vec_index_ok _ _ _ hnode, bind_ok]
  simp only
  obtain ⟨ks1, hks1e, hks1⟩ := spec_imp_exists (to_vec_usize_spec (alloc.vec.Vec.deref ksV))
  rw [hks1e, bind_ok]
  have htp : PlaceRep nodes heap { place with expr := tI } ⟨Φ, t⟩ := ⟨hΦ, htI⟩
  obtain ⟨r0, hr0, herr0, hok0⟩ := spec_imp_exists
    (rep_copy_lists_spec (look := { ctx, reps := rr, limit }) hn hw hrr hsz htp)
  rw [hr0, bind_ok]
  cases r0 with
  | Err q =>
    obtain ⟨rfl, hq⟩ := (herr0 q).mp rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    refine ⟨⟨heapExtends_refl heap, hw, hcs, hD, fun q' hq' => by
      cases hq'
      exact ⟨_, [], [], htp, hq, by simp, .nil, by simp⟩, fun res hres => by cases hres⟩,
      fun q' hq' => ?_, fun G _ => Nat.le_add_right _ _, fun _ _ hd => hq hd.1,
      fun res hres => (by cases hres)⟩
    cases hq'
    exact ⟨trivial, _, htp, lookup_errRead (k := 0) (by simp) (by simp) (by simp)⟩
  | Ok val =>
    obtain ⟨hρt, hval⟩ := hok0 val rfl
    have hAt := hEx _ hρt
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨b0, hb0e, hb0⟩ := spec_imp_exists (rep_is_empty_spec hval)
    rw [hb0e, bind_ok, isEmptyB_of hb0]
    cases hte : (R ⟨Φ, t⟩).rep.isEmptyB with
    | true =>
      simp only [↓reduceIte]
      obtain ⟨g0, hg0e, hg0⟩ := spec_imp_exists (gathered_new_spec nodes heap)
      rw [hg0e, bind_ok]
      refine spec_bind (gathered_into_result_spec g0) ?_
      rintro res ⟨hr1, hr2⟩
      rw [spec_ok]
      refine ⟨⟨heapExtends_refl heap, hw, hcs, hD, fun q hq => (by cases hq), fun res' hres' => ?_⟩,
        (fun q hq => by cases hq), fun G _ => Nat.le_add_right _ _, fun q hq => (by cases hq),
        fun _ _ => ⟨hρt, fun h => by rw [hte] at h; cases h⟩⟩
      simp only [core.result.Result.Ok.injEq] at hres'
      subst hres'
      exact ⟨rfl, ARep.empty, [], by rw [hr1]; exact hg0.1, by rw [hr2]; exact hg0.2.1.1,
        List.nodup_nil, lookup_empty_sets
          ⟨_, List.mem_cons_self, fun x hx => (Decide.rep_isEmpty hAt).mp hte ⟨x, hx⟩⟩⟩
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have htbo : ∃ x, MayOut w ⟨Φ, t⟩ x := out_of_nonEmpty hAt hte
    have hks' : List.Forall₂ (fun (x : Usize) e => ExprRep nodes x.val e) ks1.val ks := by
      rw [hks1]
      simpa [alloc.vec.Vec.deref, ids, List.forall₂_map_left_iff] using hes
    obtain ⟨⟨distinct, keys⟩, hdk, hd, hk⟩ := spec_imp_exists (lookup_keys_spec hn hΦ hks')
    simp only [hdk, bind_ok, Std.uncurry_apply_pair]
    set DK := (lookupKeys ks).1 with hDK
    set πs : List Place := DK.map fun e => (⟨Φ, e⟩ : Place) with hπsd
    obtain ⟨r1, hr1, herr1, hok1⟩ := spec_imp_exists
      (reps_in_order_spec (look := { ctx, reps := rr, limit }) hn hw hrr hsz
        (v := alloc.vec.Vec.deref distinct) (by simpa [alloc.vec.Vec.deref] using hd))
    rw [hr1, bind_ok]
    cases r1 with
    | Err q =>
      obtain ⟨d, σ, hσd, hqσ, hσn, hpre⟩ := herr1 q rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
      obtain ⟨e, hde, rfl⟩ : ∃ e, DK[d]? = some e ∧ σ = ⟨Φ, e⟩ := by
        rw [hπsd, List.getElem?_map] at hσd
        obtain ⟨e, he, h⟩ := Option.map_eq_some_iff.mp hσd
        exact ⟨e, he, h.symm⟩
      refine ⟨⟨heapExtends_refl heap, hw, hcs, hD, fun q' hq' => by
        cases hq'
        exact ⟨_, [], [], hqσ, hσn, by simp, .nil, by simp⟩, fun res hres => by cases hres⟩,
        fun q' hq' => ?_, fun G _ => Nat.le_add_right _ _,
        fun _ _ hd => rioDone_not_err (hd.2 hte) hσd hσn hpre, fun res hres => (by cases hres)⟩
      cases hq'
      exact ⟨trivial, _, hqσ, lookup_keyErr_read hde hσn hρt htbo fun σ' h' =>
        ⟨(hpre σ' h').1, out_of_nonEmpty (hEx _ (hpre σ' h').1) (hpre σ' h').2⟩⟩
    | Ok val1 =>
      obtain ⟨m, hmle, hin, hreps, hneb, hlast⟩ := hok1 val1 rfl
      have hdone : LookupDone gv R Φ t ks := ⟨hρt, fun _ => ⟨m, hmle, hin, hneb, hlast⟩⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      obtain ⟨fl, hfle, hfl⟩ := spec_imp_exists (lookup_flags_spec hreps false)
      subst hfl
      simp only [hfle, bind_ok, Std.uncurry_apply_pair, Bool.false_or]
      obtain ⟨bt, hbte, hbt⟩ := spec_imp_exists (rep_is_top_spec hval)
      rw [hbte, bind_ok, isTop_of hbt]
      rw [lookup_loop4_eq', lookup_loop5_eq, ite_ite_same]
      -- a key place read whose set is empty: the step has no run
      have hempty : ((πs.take m).map fun σ => (R σ).rep).any ARep.isEmptyB = true →
          ∃ σ ∈ πs.take m, ∀ x, ¬ MayOut w σ x := by
        intro hae
        obtain ⟨a, ha, hae'⟩ := List.any_eq_true.mp hae
        obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp ha
        exact ⟨σ, hσ, fun x hx => (Decide.rep_isEmpty (hEx _ (hin _ hσ))).mp hae' ⟨x, hx⟩⟩
      have hempty' : ((πs.take m).map fun σ => (R σ).rep).any ARep.isEmptyB = true →
          ∃ ρ ∈ lookupPs Φ t ks, ∀ x, ¬ MayOut w ρ x := by
        intro hae
        obtain ⟨σ, hσm, hσe⟩ := hempty hae
        exact ⟨σ, (hπs σ).mp (Or.inr (List.mem_of_mem_take hσm)), hσe⟩
      -- no key place read whose set is empty: every key place is read
      have hfull : ((πs.take m).map fun σ => (R σ).rep).any ARep.isEmptyB = false →
          m = πs.length := by
        intro hae
        rcases hlast with h | ⟨σ, hσ, hm0, hσe⟩
        · exact h
        · exfalso
          have hσm : σ ∈ πs.take m := List.mem_iff_getElem?.mpr ⟨m - 1, by
            rw [List.getElem?_take, ite_eq_left (by omega)]; exact hσ⟩
          have := List.any_eq_false.mp hae _ (List.mem_map_of_mem hσm)
          rw [hσe] at this
          exact this rfl
      cases hgo : ((R ⟨Φ, t⟩).rep.isTop ||
          ((πs.take m).map fun σ => (R σ).rep).any ARep.isTop) with
      | true =>
        simp only [↓reduceIte]
        obtain ⟨g0, hg0e, hg0⟩ := spec_imp_exists (gathered_new_spec nodes heap)
        rw [hg0e, bind_ok]
        cases hae : ((πs.take m).map fun σ => (R σ).rep).any ARep.isEmptyB with
        | true =>
          simp only [↓reduceIte]
          refine spec_bind (gathered_into_result_spec g0) ?_
          rintro res ⟨hr1, hr2⟩
          rw [spec_ok]
          refine ⟨⟨heapExtends_refl heap, hw, hcs, hD, fun q hq => (by cases hq),
            fun res' hres' => ?_⟩, (fun q hq => by cases hq), fun G _ => Nat.le_add_right _ _,
            fun q hq => (by cases hq), fun _ _ => hdone⟩
          simp only [core.result.Result.Ok.injEq] at hres'
          subst hres'
          exact ⟨rfl, ARep.empty, [], by rw [hr1]; exact hg0.1, by rw [hr2]; exact hg0.2.1.1,
            List.nodup_nil, lookup_empty_sets (hempty' hae)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hmlen := hfull hae
          subst hmlen
          simp only [List.take_length] at hin hreps hae hgo
          set As := πs.map fun σ => (R σ).rep with hAs
          have hall : ∀ ρ ∈ lookupPs Φ t ks, ∃ x, MayOut w ρ x := by
            intro ρ hρ
            rcases (hπs ρ).mpr hρ with rfl | hρ'
            · exact htbo
            · have hb : (R ρ).rep.isEmptyB = false := by
                have := List.any_eq_false.mp hae _ (List.mem_map_of_mem hρ')
                simpa using this
              exact out_of_nonEmpty (hEx _ (hin _ hρ')) hb
          have hm : ∃ ρ ∈ lookupPs Φ t ks, MayBePresent w ρ := by
            rcases Bool.or_eq_true_iff.mp hgo with h | hat
            · exact ⟨_, List.mem_cons_self, (rep_isTop hAt).mp h⟩
            obtain ⟨a, ha, hat'⟩ := List.any_eq_true.mp hat
            obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp ha
            exact ⟨σ, (hπs σ).mp (Or.inr hσ), (rep_isTop (hEx _ (hin _ hσ))).mp hat'⟩
          have hAk : ∀ e ∈ DK, ARec.Rep w ⟨Φ, e⟩ (R ⟨Φ, e⟩) := fun e he =>
            hEx _ (hin _ (List.mem_map_of_mem he))
          have hDKl : DK.length ≤ ks.length := by
            have := (foldl_lookupStep_len ks ([], [])).2
            simpa [hDK, lookupKeys] using this
          have hπl : πs.length = DK.length := by simp [hπsd]
          obtain ⟨g1, hg1e, hg1, -⟩ := spec_imp_exists
            (gathered_read_spec hn hw hg0 htp (by simp only [List.length_nil]; scalar_tac))
          rw [hg1e, bind_ok]
          simp only [List.not_mem_nil, ↓reduceIte, List.nil_append] at hg1
          obtain ⟨g2, hg2e, hg2, -⟩ := spec_imp_exists
            (reads_loop_spec hn hw hd hg1 (by simp; omega))
          simp only at hg2e
          simp only [lookup_loop2_eq, hg2e, bind_ok]
          obtain ⟨rep, hre, hrep⟩ := spec_imp_exists (top_rep_spec nodes heap)
          rw [hre, bind_ok]
          obtain ⟨tables, hte', htab⟩ := spec_imp_exists (lists_of_spec hval)
          rw [hte', bind_ok]
          set aps := DK.map fun e => (R ⟨Φ, e⟩).rep with haps
          have hkr : List.Forall₂ (RepRep nodes heap) val1.val aps := by
            simpa [hAs, hπsd, haps, List.map_map, Function.comp_def] using hreps
          obtain ⟨tabs, htabs, hinst, htop0, hroomT⟩ :
              ∃ tabs : List (List (Instance × List Value)),
              List.Forall₂ (fun (x : Usize) rl => ValueRep nodes heap x.val (.keyed rl))
                tables.val tabs ∧
              (¬ MayBePresent w ⟨Φ, t⟩ → ∀ i, StepOut w ⟨Φ, .lookup t ks⟩ (.val (.inst i)) ↔
                LTabs aps (lookupKeys ks).2 tabs w.depthLimit (.val (.inst i))) ∧
              (MayBePresent w ⟨Φ, t⟩ → tabs = []) ∧
              heap.cells.val.length + tabRows tabs + 8 ≤ Usize.max := by
            by_cases hmt : MayBePresent w ⟨Φ, t⟩
            · have h0 : repLists (R ⟨Φ, t⟩).rep = [] := by
                have ht := (rep_isTop hAt).mpr hmt
                cases h : (R ⟨Φ, t⟩).rep <;> simp_all [ARep.isTop, repLists]
              rw [h0] at htab
              exact ⟨[], by rw [List.forall₂_nil_right_iff.mp htab]; exact .nil,
                fun h => absurd hmt h, fun _ => rfl, by simp [tabRows]; omega⟩
            have hnt := hmt
            rcases pinned_lists hAt hnt (hpu hnt hρt) (repLists_nodup hw hval) with h0 |
                ⟨v, ts, h1, -, hpin, -⟩
            · rw [h0] at htab
              refine ⟨[], by rw [List.forall₂_nil_right_iff.mp htab]; exact .nil, fun _ i => ?_,
                fun h => absurd h hmt, by simp [tabRows]; omega⟩
              have hno : ∀ rows, ¬ MayOut w ⟨Φ, t⟩ (.val (.keyed rows)) := by
                intro rows hm'
                have := (mem_repLists hAt hnt _).mpr ⟨⟨_, rfl⟩, hm'⟩
                rw [h0] at this
                cases this
              exact ⟨fun h => (lookup_tabs_none hno i h).elim,
                fun ⟨rl, hrl, _⟩ => by cases hrl⟩
            · obtain ⟨rows, rfl, hDr⟩ := hTab hnt hρt v ((hpin _).mpr rfl)
              rw [h1] at htab
              obtain ⟨x, u, hx, hnil, htv⟩ := List.forall₂_cons_right_iff.mp htab
              rw [List.forall₂_nil_right_iff.mp hnil] at htv
              have hpin' : ∀ o, MayOut w ⟨Φ, t⟩ o ↔ o = .val (.keyed rows) := hpin
              refine ⟨[rows], by rw [htv]; exact .cons hx .nil,
                fun _ i => lookup_tabs_one hpin' hDr hAk i, fun h => absurd h hmt,
                by have := hroomR hnt rows ((hpin _).mpr rfl); simp [tabRows]; omega⟩
          have hK : keys.val.map (·.val) = (lookupKeys ks).2 := hk
          refine spec_bind (lookup_tables_loop_spec heap depths limit keys val1 hkr tables htabs hw
            hD rep hrep topR_exact (by rw [topR_size]; omega)) ?_
          rintro ⟨heap1, depths1, rep1⟩ ⟨-, hG, hD1, C, hC, hCx, hCs⟩
          dsimp only at hG hD1 hC hCx hCs ⊢
          rw [hK, hlim] at hCx
          rw [topR_size] at hCs
          have hg2' := gatheredRep_mono hG.1 hg2
          have hw1 := hG.2.1
          refine spec_bind (gathered_join_rep_spec hw1 hg2' hC
            (by rw [aRep_empty_size]; omega) exact_empty hCx) ?_
          rintro g3 ⟨C', hg3, hC'x, -⟩
          refine spec_bind (gathered_into_result_spec g3) ?_
          rintro res ⟨hr1, hr2⟩
          rw [spec_ok]
          refine ⟨⟨hG.1, hw1, hG.2.2.2 hcs, hD1, fun q hq => (by cases hq), fun res' hres' => ?_⟩,
            (fun q hq => by cases hq), fun G' _ => by
              have := hG.2.2.1; dsimp only; omega,
            fun q hq => (by cases hq), fun _ _ => hdone⟩
          simp only [core.result.Result.Ok.injEq] at hres'
          subst hres'
          have hrds : ∀ ρ, ρ ∈ readsAdd [⟨Φ, t⟩] πs ↔ ρ ∈ lookupPs Φ t ks := fun ρ => by
            rw [mem_readsAdd, List.mem_singleton]
            exact hπs ρ
          refine ⟨rfl, C', _, by rw [hr1]; exact hg3.1, by rw [hr2]; exact hg3.2.1.1,
            hg3.2.1.2.1, ?_⟩
          by_cases hmt : MayBePresent w ⟨Φ, t⟩
          · obtain rfl := htop0 hmt
            exact lookup_tableTop_sets hall hmt
              (exact_congr (clo_congr fun o => by simp [RecordJoin.Union, LTabs]) hC'x) hrds
          · exact lookup_keyTop_sets hall hm (fun o h => lTabs_inst o h) (hinst hmt)
              (exact_congr (clo_congr fun o => by simp [RecordJoin.Union]) hC'x) hrds
      | false =>
        obtain ⟨hbtf, hat⟩ := Bool.or_eq_false_iff.mp hgo
        have hnt : ¬ MayBePresent w ⟨Φ, t⟩ := fun h => by
          rw [(rep_isTop hAt).mpr h] at hbtf
          cases hbtf
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hgate : LookGate w gv R Φ t ks := by
          refine ⟨hρt, hbtf, m, fun σ hσ => ⟨hin σ hσ, ?_⟩, ?_⟩
          · have := List.any_eq_false.mp hat _ (List.mem_map_of_mem hσ)
            simpa using this
          · rcases hlast with h | ⟨σ, hσ, hm0, hσe⟩
            · left; rw [h, hπsd, List.length_map]
            · right
              have hσm : σ ∈ πs.take m := List.mem_iff_getElem?.mpr ⟨m - 1, by
                rw [List.getElem?_take, ite_eq_left (by omega)]; exact hσ⟩
              exact ⟨σ, hσm, fun x hx => (Decide.rep_isEmpty (hEx _ (hin _ hσm))).mp hσe ⟨x, hx⟩⟩
        obtain ⟨H, hLn, hLh, hLp, hLR, hOb, hfR0, hfx, hc, hS, hlimL, HW, hRF, hgs, hgπ, hmore, hHb,
          -⟩ := hMap hgate
        simp only [lift, bind_ok]
        clear_value nodes
        subst hLn hLh hLp hLR
        have hm : Lm.m = .pass := H.modeEq
        have hTot : SearchTotal Lm.c ⟨Φ, .lookup t ks⟩ Lm.K Lm.fixedL := by
          rw [loopKF_eq (L := Lm) hS, hc, hm, hfx]
          exact searchTotal_witnesses HW hRF hEx hgs hgπ lookup_notElement
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ks, rfl⟩)))) (fun h => by cases h)
            (fun _ _ h => by cases h)
        have hfx' : List.Forall₂ (EntryRep Lm.nodes Lm.heap0) Lm.fixedR Lm.fixedL := by
          rw [hfR0, hfx]; exact .nil
        have hnd : (Lm.fixedL.map (·.place)).Nodup := by rw [hfx]; exact List.nodup_nil
        have hK := loopKF_eq (L := Lm) hS
        obtain ⟨-, paid, hcharge, hpaid⟩ := hHb
        refine spec_bind (search_spec_charged H hcharge depths _ more (by rw [hfR0]; rfl) hw hcs hD hfx' hnd
          hmore) ?_
        rintro ⟨res, heap1, depths1, more1⟩ hpost
        cases res with
        | Err q =>
          obtain ⟨-, -, -, -, -, π', ms, tl, -, -, hiff, -, -⟩ := hpost
          have hmiss := (hiff π').mp List.mem_cons_self
          simp only [hK, hc, hm, hfx] at hmiss hTot
          exfalso
          cases hae : ((πs.take m).map fun σ => (Lm.R σ).rep).any ARep.isEmptyB with
          | true =>
            obtain ⟨σ, hσm, hσe⟩ := hempty hae
            exact lookup_no_miss hEx hTot hρt hin ⟨σ, hσm, hσe⟩ π' hmiss
          | false =>
            have hmlen := hfull hae
            subst hmlen
            simp only [List.take_length] at hin
            exact lookup_no_miss_all hTot (fun ρ hρ => by
              rcases (hπs ρ).mpr hρ with rfl | hρ'
              · exact hρt
              · exact hin _ hρ') π' hmiss
        | Ok g =>
          obtain ⟨hx1, hw1, hcs1, hD1, hc1, hmo, hnm, a, rs, any, hg, hex, hrd, -, -, -⟩ := hpost
          have hc1 := LoopEnv.grow_ob_nil hOb hc1
          simp only [Std.uncurry_apply_pair, branch_ok', bind_ok]
          simp only [hK, hc, hm, hfx, hlimL] at hnm hex hrd hTot
          have hnm' := no_miss_of_missed hnm
          have hW := fun o => leaves_witOutF hEx lookup_notElement hTot hnm' o
          have hexW : Exact (Clo (WitOut w Lm.R .pass ⟨Φ, .lookup t ks⟩)) a :=
            exact_congr (clo_congr fun o => by rw [hW o, witOutF_nil]) hex
          have hrdW : ∀ ρ, ρ ∈ rs ↔ WitRead w Lm.R .pass ⟨Φ, .lookup t ks⟩ ρ := fun ρ => by
            rw [hrd ρ, leaves_witReadF hEx lookup_notElement hTot hnm' ρ, witReadF_nil]
          refine spec_bind (gathered_into_result_spec g) ?_
          rintro res ⟨hr1, hr2⟩
          rw [spec_ok]
          refine ⟨⟨hx1, hw1, hcs1, hD1, fun q hq => (by cases hq), fun res' hres' => ?_⟩,
            (fun q hq => by cases hq), fun G' hHG => by
              have := hHG hgate; dsimp only; omega,
            fun q hq => (by cases hq), fun _ _ => hdone⟩
          simp only [core.result.Result.Ok.injEq] at hres'
          subst hres'
          refine ⟨by rw [hmo], a, rs, by rw [hr1]; exact hg.1, by rw [hr2]; exact hg.2.1.1,
            hg.2.1.2.1, ?_⟩
          cases hae : ((πs.take m).map fun σ => (Lm.R σ).rep).any ARep.isEmptyB with
          | true => exact lookup_search_empty_sets (hempty' hae) hexW hrdW
          | false =>
            have hmlen := hfull hae
            subst hmlen
            simp only [List.take_length] at hin hat
            have hntAll : ∀ ρ ∈ lookupPs Φ t ks, ¬ MayBePresent w ρ := by
              intro ρ hρ hmp
              rcases (hπs ρ).mpr hρ with rfl | hρ'
              · exact hnt hmp
              · have hb := (rep_isTop (hEx _ (hin _ hρ'))).mpr hmp
                have := List.any_eq_false.mp hat _ (List.mem_map_of_mem hρ')
                simp [hb] at this
            have hAll : ∀ ρ ∈ lookupPs Φ t ks, ARec.Rep w ρ (Lm.R ρ) := by
              intro ρ hρ
              rcases (hπs ρ).mpr hρ with rfl | hρ'
              · exact hAt
              · exact hEx _ (hin _ hρ')
            exact lookup_search_sets hAll hntAll hexW hrdW

/-- **`lookup`** of `astep/lists.rs` at the place `⟨Φ, .lookup t ks⟩`: the post of `abstract_step`
(`LookupPost`). -/
theorem lookupPost_holds (Lm : LoopEnv) (Lim : Nat) {w : World} {A : Annotations} {LL : Limits}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {gv : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {more : alloc.vec.Vec eval.outcome.Place} {Φ : Ir.Frame} {t : Expr}
    {ks : List Expr} {Hb Sz : Nat}
    (hn : WfExprs ctx.program.exprs.nodes.val) (hw : WfHeap ctx.program.exprs.nodes.val heap)
    (hcs : CellsSmall heap) (hD : DepthRep ctx.program.exprs.nodes.val heap depths)
    (hrr : ReadRepsRep ctx.program.exprs.nodes.val heap rr gv R)
    (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ)) (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val place.expr.val (.lookup t ks))
    (hlim : limit.val = w.depthLimit)
    (hpu : ¬ MayBePresent w ⟨Φ, t⟩ → (⟨Φ, t⟩ : Place) ∈ gv →
      ∀ o o', MayOut w ⟨Φ, t⟩ o → MayOut w ⟨Φ, t⟩ o' → o = o')
    (hTab : ¬ MayBePresent w ⟨Φ, t⟩ → (⟨Φ, t⟩ : Place) ∈ gv → ∀ v, MayOut w ⟨Φ, t⟩ (.val v) →
      ∃ rows, v = .keyed rows ∧ Distinct rows)
    (hroomR : ¬ MayBePresent w ⟨Φ, t⟩ → ∀ rows, MayOut w ⟨Φ, t⟩ (.val (.keyed rows)) →
      heap.cells.val.length + rows.length + 8 ≤ Usize.max)
    (hroomH : heap.cells.val.length + 8 ≤ Usize.max) (hks : ks.length + 4 ≤ Usize.max)
    (hMap : LookGate w gv R Φ t ks → MapPrem Lm Lim { ctx, reps := rr, limit } place w A LL
      ctx.program.exprs.nodes.val heap gv R ⟨Φ, .lookup t ks⟩ more Hb Sz) :
    LookupPost ctx heap depths limit rr place more w gv ⟨Φ, .lookup t ks⟩ :=
  spec_mono (lookup_read_spec Lm Lim hn hw hcs hD hrr hEx hsz hΦ hop hlim hpu hTab hroomR hroomH hks
    hMap) fun _ h => h.1

end Lemma.Link.QueryLists
