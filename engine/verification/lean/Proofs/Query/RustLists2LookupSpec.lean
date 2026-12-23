module
public import Proofs.Query.DirectOperators

public import Proofs.Query.RustLists2LookTop
public import Proofs.Query.RustLists2KeyedSpec
public import Proofs.Query.RustLists2LookCopy
public import Proofs.Steps.RigidStep
public import Proofs.Steps.StepLookupDistinct

/-! **`lookup_spec`**, the whole `lookup` of `astep/lists.rs`.

The table place or a key place not given is the error: both are read by a step of `lookup` after
places given that have outcomes of the world, so they are below the place. Then:

- a place read with no outcome (`any_empty`): the step has no run, so nothing;
- the table place may have a `present` source: `topR`, which is exact for the outcomes of the step
  that have one; the others are what a pick from the table gives (`lookup_top_pick`);
- a key place may have one, the table place not: `topR` joined with the instances of the rows that
  `lookup_row` keeps; the table place has at most one table (`pinned_lists`);
- neither: the search in the mode `Pass`.

In the last three the reads are the table and the distinct keys. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.TS Lemma.Ir.QueryDepthW.Family

variable {w : Late.World} {A : Annotations} {look : eval.query.astep.Look} {place : eval.outcome.Place}
  {heap : eval.heap.Heap} {gv : List Place} {R : Place → ARec}
  {more : alloc.vec.Vec eval.outcome.Place} {Φ : Ir.Frame} {t : Expr} {ks : List Expr}

/-- The two branches of `lookup` that give `topR` are the same code. -/
theorem ite_ite_same {α : Type} (a c : Bool) (x y : α) :
    (if a = true then x else if c = true then x else y) = if (a || c) = true then x else y := by
  cases a <;> cases c <;> rfl

theorem topR_size : topR.size = 0 := by
  simp [topR, ARep.size, ARep.parts, AParts.size, AParts.empty]

/-- A set given that is not empty holds an outcome of the place. -/
theorem out_of_nonEmpty {ρ : Place} {a : ARec} (hA : Late.ARec.Rep w ρ a)
    (hb : a.rep.isEmptyB = false) : ∃ x, Late.MayOut w ρ x := by
  by_contra hn
  have := (Decide.rep_isEmpty hA).mpr hn
  rw [hb] at this
  cases this

/-- **The value of the table place**, pinned, is a table of distinct rows. -/
theorem lookupTab_of (F : FamWorld w A) (hg : Late.GoodP w A ⟨Φ, .lookup t ks⟩)
    (hgt : Late.GoodP w A ⟨Φ, t⟩) (hnp : ¬ Late.MayBePresent w ⟨Φ, t⟩) {v : Value}
    (hm : Late.MayOut w ⟨Φ, t⟩ (.val v)) : ∃ rows, v = .keyed rows ∧ Distinct rows := by
  obtain ⟨d, Γ, a, hP⟩ := good_placeTyW hg
  obtain ⟨T, hT⟩ := infra.occTyped w.ctx A d Γ _ a F.hyp.setup hP.1 (by simp [Expr.IsSizeOf])
  obtain ⟨s, ps, hts⟩ := Lists.typed_lookup_table hT t ks rfl
  obtain ⟨pa, hpa⟩ := occ_part F.hyp hP.1 (p := t) rfl (by simp [Expr.IsGiven])
    (by simp [Expr.parts])
  have hv := pinned_typed F _ hgt v hm hnp d Γ pa ⟨hpa, hP.2⟩ _ hts
  cases hv with
  | keyed hd _ _ _ => exact ⟨_, rfl, hd⟩

/-- **A table place that may have a `present` source**: every outcome of the step is one of a pick
from the table. -/
theorem lookup_top_pick (hch : w.cut → w.Changes ⟨Φ, t⟩)
    (hm : Late.MayBePresent w ⟨Φ, t⟩) {o : Outcome}
    (h : StepOut w ⟨Φ, .lookup t ks⟩ o) : RecordJoin.PickOut w ⟨Φ, .lookup t ks⟩ o := by
  refine ⟨t, rfl, hm, ?_⟩
  cases o with
  | violation s hs => exact Or.inl fun v hv => by cases hv
  | val u =>
    have hc : ¬ w.cut := fun hc => lookup_val_cut ⟨hc, hch hc⟩ h
    obtain ⟨rows, i, h1, rfl, h2⟩ := lookup_val_row h
    exact Or.inr ⟨.ready (.inst i), Late.ElemFrom.list h1 rfl h2 (fun h => absurd h hc), .ready⟩

/-- The errors of the search of `lookup` are places that a step reads after outcomes of the
world. -/
theorem lookup_wit_errRead {ps : List Place} {m : Mode} (hA : ∀ ρ ∈ ps, Late.ARec.Rep w ρ (R ρ))
    {M : Memo} {rs : List Place} {o : Outcome} {k : Nat} {q : Place}
    (hs : Lemma.Ir.Step w.ctx M ⟨Φ, .lookup t ks⟩ rs o) (hk : rs[k]? = some q)
    (hpre : ∀ j < k, ∀ r, rs[j]? = some r → r ∈ ps ∧
      ∀ x, M r = some x → x ∈ witnesses w.ctx r (R r).rep m) :
    AStepErrRead w ps ⟨Φ, .lookup t ks⟩ q := by
  classical
  obtain ⟨rfl, os, hg, -⟩ := (lookup_step_iff M rs o).mp hs
  have hex : ∃ i, (lookupPs Φ t ks)[i]? = some q := ⟨k, hk⟩
  have hle : Nat.find hex ≤ k := Nat.find_min' hex hk
  refine lookup_errRead (Nat.find_spec hex) (fun h => ?_) fun r hr => ?_
  · obtain ⟨j, hj, he⟩ := Lemma.Ir.RankPrefix.mem_take_index h
    exact Nat.find_min hex hj he
  · obtain ⟨j, hj, he⟩ := Lemma.Ir.RankPrefix.mem_take_index hr
    obtain ⟨h1, h2⟩ := hpre j (by omega) r he
    obtain ⟨x, hx⟩ := gets_mem_left hg (List.mem_of_getElem? he)
    obtain ⟨x', hx', -⟩ := witness_real (hA r h1) w.ctx m (h2 x hx)
    exact ⟨h1, x', hx'⟩

/-- **The search of `lookup`**: the mode `Pass`, nothing fixed. -/
theorem lookup_searchAt (P : RepsAt w A look heap gv R)
    (Q : PlaceAt w A look.ctx.program.exprs.nodes.val heap place ⟨Φ, .lookup t ks⟩) :
    SearchAt w A look heap gv R place ⟨Φ, .lookup t ks⟩ .Pass [] [] where
  toRepsAt := P
  toPlaceAt := Q
  fam := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ks, rfl⟩))))
  step := searchStep_pass
  keyed := fun _ h => by rcases h with h | h <;> cases h
  fix := fixOk_nil _ _ _ _
  fixRep := .nil
  fixLen := Nat.zero_le _
  known := fun l' fb rv h => by cases h
  values := fun h => by cases h

/-- What `lookup` gives when no place is missing: the reads (each once) are those of the abstract
step; the rep is exact for the closure of its outcomes, or of those with a `present` source when the
table place may have one. -/
def LookupOk (nodes : List ir.program.Node) (w : Late.World) (π ρt : Place)
    (heap' : eval.heap.Heap) (res : eval.query.astep.AResult) : Prop :=
  ∃ sv rds, RepRep nodes heap' res.rep sv ∧ List.Forall₂ (PlaceRep nodes heap') res.reads.val rds ∧
    rds.Nodup ∧ (∀ ρ, ρ ∈ rds ↔ ∃ M rs o, Late.AStep w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs) ∧
    (¬ Late.MayBePresent w ρt → Exact (Clo (StepOut w π)) sv) ∧
    (Late.MayBePresent w ρt → Exact (Clo (fun o => StepOut w π o ∧ o.HasPresent)) sv)

/-- The post of `lookup`. -/
def LookupPost (nodes : List ir.program.Node) (w : Late.World) (A : Annotations) (heap : eval.heap.Heap)
    (gv : List Place) (π ρt : Place) (more : alloc.vec.Vec eval.outcome.Place)
    (r : core.result.Result eval.query.astep.AResult eval.query.table.Halt × eval.heap.Heap ×
      alloc.vec.Vec eval.outcome.Place) : Prop :=
  Kept nodes heap r.2.1 ∧ (∀ e, r.1 = .Err e → AskErr nodes w A gv π r.2.1 more r.2.2 e) ∧
  (∀ res, r.1 = .Ok res → r.2.2.val = more.val ∧ LookupOk nodes w π ρt r.2.1 res)

/-- A step with no run: the empty rep and no reads. -/
theorem lookupOk_empty {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {g : eval.query.astep.Gathered} {res : eval.query.astep.AResult}
    (hg : GatheredRep nodes heap g ARep.empty [] false) (hr1 : res.rep = g.rep)
    (hr2 : res.reads = g.reads) (he : ∃ ρ ∈ lookupPs Φ t ks, ∀ x, ¬ Late.MayOut w ρ x) :
    LookupOk nodes w ⟨Φ, .lookup t ks⟩ ⟨Φ, t⟩ heap res := by
  refine ⟨ARep.empty, [], by rw [hr1]; exact hg.1, by rw [hr2]; exact hg.2.1.1, List.nodup_nil,
    fun ρ => ⟨fun h => (by cases h), fun h => (lookup_reads_none he ρ h).elim⟩, fun _ => ?_,
    fun _ => lookup_none_exact he _⟩
  exact exact_congr (clo_congr fun o => by simp) (lookup_none_exact he fun _ => True)

abbrev LookupSearch := Slice eval.outcome.Entry →
    Result (core.result.Result eval.query.astep.Gathered eval.query.table.Halt ×
      eval.heap.Heap × alloc.vec.Vec eval.outcome.Place)

/-- Continue from the decision using the search result only for concrete keys. -/
def lookupAfter (look : eval.query.astep.Look) (place : eval.outcome.Place)
    (heap : eval.heap.Heap) (more : alloc.vec.Vec eval.outcome.Place) (run : LookupSearch) :
    Result (core.result.Result eval.query.astep.AResult eval.query.table.Halt ×
      eval.heap.Heap × alloc.vec.Vec eval.outcome.Place) := do
  let (r, _) ← eval.query.astep.lists.lookup_decision
    plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer
    (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place)
    (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.query.table.Rep)
    (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer U32) look.ctx heap look place ()
  match r with
  | .Err reason => ok (.Err reason,heap,more)
  | .Ok (some answer) => ok (.Ok answer,heap,more)
  | .Ok none =>
    let (r1,dst,ms) ← run (Array.to_slice (Std.Array.empty eval.outcome.Entry))
    match r1 with
    | .Err reason => ok (.Err reason,dst,ms)
    | .Ok g =>
      let a ← eval.query.astep.Gathered.into_result g
      ok (.Ok a,dst,ms)

/-- The scan of a missing key has no heap allocation. Only the concrete
search can grow the heap, extend the pending work or signal a room stop. -/
def LookupChange (run : LookupSearch)
    (heap : eval.heap.Heap) (more : alloc.vec.Vec eval.outcome.Place)
    (r : core.result.Result eval.query.astep.AResult eval.query.table.Halt × eval.heap.Heap ×
      alloc.vec.Vec eval.outcome.Place) : Prop :=
  (r.2.1 = heap ∧ r.2.2 = more ∧ ∀ reason, r.1 ≠ .Err (.Stop reason)) ∨
    ∃ (fixed : Slice eval.outcome.Entry), ∃ out, fixed.val = [] ∧
      run fixed =
        ok (out,r.2.1,r.2.2) ∧ ∀ reason, r.1 = .Err (.Stop reason) → out = .Err (.Stop reason)


abbrev LookupMotion (look : eval.query.astep.Look) (place : eval.outcome.Place)
    (heap : eval.heap.Heap) (more : alloc.vec.Vec eval.outcome.Place) :=
  LookupChange (fun fixed => Lemma.Link.QueryLists.directSearch heap look place .Pass fixed more) heap more

/-- **`lookup`** of `astep/lists.rs` at `place`. -/
theorem lookup_after (F0 : FamWorld w A) (P : RepsAt w A look heap gv R)
    (Q : PlaceAt w A look.ctx.program.exprs.nodes.val heap place ⟨Φ, .lookup t ks⟩)
    (hcap : heap.cells.val.length ≤ heapRoom)
    (run : LookupSearch)
    (searching : ∀ (src : Slice eval.outcome.Entry), src.val = [] → run src ⦃ SearchPost (lookup_searchAt P Q).loop more ⦄) :
    lookupAfter look place heap more run ⦃ r =>
      LookupChange run heap more r ∧
      LookupPost look.ctx.program.exprs.nodes.val w A heap gv ⟨Φ, .lookup t ks⟩ ⟨Φ, t⟩ more r ⦄ := by
  classical
  have hn : WfExprs look.ctx.program.exprs.nodes.val := P.env.wf.1.1
  have hw : WfHeap look.ctx.program.exprs.nodes.val heap := P.env.wf.2.2.1
  have hcs : CellsSmall heap := P.env.small
  have hbig : 4294967295 ≤ Usize.max := by scalar_tac
  have hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max := fun ρ h => by
    have := given_size P.reps ρ h; omega
  have hEx := P.recs
  have hΦ := Q.rep.1
  have hop := Q.rep.2
  have Sr := lookup_searchAt P Q
  have hrr := P.reps
  set nodes := look.ctx.program.exprs.nodes.val with hnodes
  have hπs := lookup_reads_mem (Φ := Φ) (tb := t) (ks := ks)
  cases hop with
  | lookup hnode htI hes =>
  rename_i tI ksV
  unfold lookupAfter eval.query.astep.lists.lookup_decision
  rw [HeapSpec.vec_index_ok hnode, bind_ok]
  simp only
  have htp : PlaceRep nodes heap { place with expr := tI } ⟨Φ, t⟩ := ⟨hΦ, htI⟩
  obtain ⟨r0, hr0, herr0, hok0⟩ := spec_imp_exists
    (rep_of_spec (look := look) hn hw hrr htp)
  rw [hr0, bind_ok]
  cases r0 with
  | Err q =>
    obtain ⟨rfl, hq⟩ := (herr0 q).mp rfl
    simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', uncurry, spec_ok]
    refine ⟨.inl ⟨rfl,rfl,fun _ e => by cases e⟩, Kept.refl hw hcs, fun e' he => ?_, fun res hres => by cases hres⟩
    cases he
    exact askErr_one htp ⟨hq, wanted_of_errRead F0 Q.good P.goods
      (lookup_errRead (gv := gv) (k := 0) (by simp) (by simp) (by simp))⟩
  | Ok val =>
    obtain ⟨hρt, hval⟩ := hok0 val rfl
    have hAt := hEx _ hρt
    simp only [QueryWorld.branch_ok', bind_ok]
    obtain ⟨b0, hb0e, hb0⟩ := spec_imp_exists (rep_is_empty_spec hval)
    rw [hb0e, bind_ok, isEmptyB_of hb0]
    cases hte : (R ⟨Φ, t⟩).rep.isEmptyB with
    | true =>
      simp only [↓reduceIte]
      obtain ⟨g0, hg0e, hg0⟩ := spec_imp_exists (gathered_new_spec nodes heap)
      simp only [direct_gather,hg0e,bind_ok,uncurry,eval.query.astep.lists.allocated,
        QueryWorld.branch_ok']
      rw [Std.bind_assoc]
      refine spec_bind (gathered_into_result_spec g0) ?_
      rintro res ⟨hr1, hr2⟩
      simp only [bind_ok,uncurry,spec_ok]
      refine ⟨.inl ⟨rfl,rfl,fun _ e => by cases e⟩, Kept.refl hw hcs, fun q hq => (by cases hq), fun res' hres' => ?_⟩
      simp only [core.result.Result.Ok.injEq] at hres'
      subst hres'
      exact ⟨rfl, lookupOk_empty hg0 hr1 hr2
        ⟨_, List.mem_cons_self, fun x hx => (Decide.rep_isEmpty hAt).mp hte ⟨x, hx⟩⟩⟩
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have htbo : ∃ x, Late.MayOut w ⟨Φ, t⟩ x := out_of_nonEmpty hAt hte
    have hks' : List.Forall₂ (fun (x : Usize) e => ExprRep nodes x.val e) (alloc.vec.Vec.deref ksV).val ks := by
      simpa [alloc.vec.Vec.deref, ids, List.forall₂_map_left_iff] using hes
    obtain ⟨result, hdk, distinct, keys, rfl, hd, hk⟩ := spec_imp_exists (lookup_keys_spec (ks := alloc.vec.Vec.deref ksV) hn hΦ hks')
    simp only [hdk, bind_ok, Std.uncurry_apply_pair, eval.query.astep.lists.allocated,
      QueryWorld.branch_ok']
    set DK := (lookupKeys ks).1 with hDK
    set πs : List Place := DK.map fun e => (⟨Φ, e⟩ : Place) with hπsd
    have hπnd : πs.Nodup := (lookupKeys_spec Φ ks).1
    obtain ⟨⟨r1,⟨⟩⟩, hr1, herr1, hok1⟩ := spec_imp_exists
      (reps_in_order_spec (look := look) hn hw hrr hsz
        (v := alloc.vec.Vec.deref distinct) (by simpa [alloc.vec.Vec.deref] using hd))
    simp only [hr1, bind_ok, uncurry]
    cases r1 with
    | Err e' =>
      obtain ⟨q, d, σ, rfl, hσd, hqσ, hσn, hpre⟩ := herr1 e' rfl
      simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', uncurry, spec_ok]
      obtain ⟨e, hde, rfl⟩ : ∃ e, DK[d]? = some e ∧ σ = ⟨Φ, e⟩ := by
        rw [hπsd, List.getElem?_map] at hσd
        obtain ⟨e, he, h⟩ := Option.map_eq_some_iff.mp hσd
        exact ⟨e, he, h.symm⟩
      refine ⟨.inl ⟨rfl,rfl,fun _ e => by cases e⟩, Kept.refl hw hcs, fun e'' he => ?_, fun res hres => by cases hres⟩
      cases he
      exact askErr_one hqσ ⟨hσn, wanted_of_errRead F0 Q.good P.goods
        (lookup_keyErr_read hde hσn hρt htbo fun σ' h' =>
          ⟨(hpre σ' h').1, out_of_nonEmpty (hEx _ (hpre σ' h').1) (hpre σ' h').2⟩)⟩
    | Ok val1 =>
      obtain ⟨m, hmle, hin, hreps, hneb, hlast⟩ := hok1 val1 rfl
      simp only [QueryWorld.branch_ok', bind_ok]
      obtain ⟨fl, hfle, hfl⟩ := spec_imp_exists (lookup_flags_spec (reps := alloc.vec.Vec.deref val1) (by rw [deref_val]; exact hreps) false)
      subst hfl
      simp only [eval.query.astep.lists.lookup_flags,hfle, bind_ok, Std.uncurry_apply_pair, Bool.false_or]
      obtain ⟨bt, hbte, hbt⟩ := spec_imp_exists (rep_is_top_spec hval)
      rw [hbte, bind_ok, isTop_of hbt]
      rw [ite_ite_same]
      -- a key place read whose set is empty: the step has no run
      have hempty : ((πs.take m).map fun σ => (R σ).rep).any ARep.isEmptyB = true →
          ∃ σ ∈ πs.take m, ∀ x, ¬ Late.MayOut w σ x := by
        intro hae
        obtain ⟨a, ha, hae'⟩ := List.any_eq_true.mp hae
        obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp ha
        exact ⟨σ, hσ, fun x hx => (Decide.rep_isEmpty (hEx _ (hin _ hσ))).mp hae' ⟨x, hx⟩⟩
      have hempty' : ((πs.take m).map fun σ => (R σ).rep).any ARep.isEmptyB = true →
          ∃ ρ ∈ lookupPs Φ t ks, ∀ x, ¬ Late.MayOut w ρ x := by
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
        simp only [direct_gather,hg0e,bind_ok,uncurry,
        QueryWorld.branch_ok']
        cases hae : ((πs.take m).map fun σ => (R σ).rep).any ARep.isEmptyB with
        | true =>
          simp only [↓reduceIte]
          rw [Std.bind_assoc]
          refine spec_bind (gathered_into_result_spec g0) ?_
          rintro res ⟨hr1, hr2⟩
          simp only [bind_ok,uncurry,spec_ok]
          refine ⟨.inl ⟨rfl,rfl,fun _ e => by cases e⟩, Kept.refl hw hcs, fun q hq => (by cases hq), fun res' hres' => ?_⟩
          simp only [core.result.Result.Ok.injEq] at hres'
          subst hres'
          exact ⟨rfl, lookupOk_empty hg0 hr1 hr2 (hempty' hae)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hmlen := hfull hae
          subst hmlen
          simp only [List.take_length] at hin hreps hae hgo
          set As := πs.map fun σ => (R σ).rep with hAs
          have hall : ∀ ρ ∈ lookupPs Φ t ks, ∃ x, Late.MayOut w ρ x := by
            intro ρ hρ
            rcases (hπs ρ).mpr hρ with rfl | hρ'
            · exact htbo
            · have hb : (R ρ).rep.isEmptyB = false := by
                have := List.any_eq_false.mp hae _ (List.mem_map_of_mem hρ')
                simpa using this
              exact out_of_nonEmpty (hEx _ (hin _ hρ')) hb
          have hm : ∃ ρ ∈ lookupPs Φ t ks, Late.MayBePresent w ρ := by
            rcases Bool.or_eq_true_iff.mp hgo with h | hat
            · exact ⟨_, List.mem_cons_self, (rep_isTop hAt).mp h⟩
            obtain ⟨a, ha, hat'⟩ := List.any_eq_true.mp hat
            obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp ha
            exact ⟨σ, (hπs σ).mp (Or.inr hσ), (rep_isTop (hEx _ (hin _ hσ))).mp hat'⟩
          have hAk : ∀ e ∈ DK, Late.ARec.Rep w ⟨Φ, e⟩ (R ⟨Φ, e⟩) := fun e he =>
            hEx _ (hin _ (List.mem_map_of_mem he))
          have hDKl : πs.length ≤ gv.length :=
            (hπnd.subperm fun σ hσ => hin σ hσ).length_le
          have hgvl := P.psLen
          have hπl : πs.length = DK.length := by simp [hπsd]
          obtain ⟨g1, hg1e, hg1, -⟩ := spec_imp_exists
            (gathered_read_spec hn hw hg0 htp (by simp only [List.length_nil]; scalar_tac))
          simp only [direct_read,hg1e,bind_ok,uncurry,
            QueryWorld.branch_ok']
          simp only [List.not_mem_nil, ↓reduceIte, List.nil_append] at hg1
          obtain ⟨_, hg2e, g2, rfl, hg2, -⟩ := spec_imp_exists
            (try_read_places_spec (v := alloc.vec.Vec.deref distinct) hn hw (by simpa using hd) hg1 (by simp; omega))
          simp only [hg2e,bind_ok,uncurry,
            QueryWorld.branch_ok']
          obtain ⟨tables, hte', htab⟩ := spec_imp_exists (lists_of_spec hval)
          change List.Forall₂ _ _ (repLists _) at htab
          rw [hte', bind_ok]
          set aps := DK.map fun e => (R ⟨Φ, e⟩).rep with haps
          have hkr : List.Forall₂ (RepRep nodes heap) val1.val aps := by
            simpa [hAs, hπsd, haps, List.map_map, Function.comp_def] using hreps
          obtain ⟨tabs, htabs, hinst, htop0, hroomT⟩ :
              ∃ tabs : List (List (Instance × List Value)),
              List.Forall₂ (fun (x : Usize) rl => ValueRep nodes heap x.val (.keyed rl))
                tables.val tabs ∧
              (¬ Late.MayBePresent w ⟨Φ, t⟩ → ∀ i, StepOut w ⟨Φ, .lookup t ks⟩ (.val (.inst i)) ↔
                LTabs aps (lookupKeys ks).2 tabs (.val (.inst i))) ∧
              (Late.MayBePresent w ⟨Φ, t⟩ → tabs = []) ∧ tabRows tabs ≤ stepRoom := by
            by_cases hmt : Late.MayBePresent w ⟨Φ, t⟩
            · rw [repLists_top hAt hmt] at htab
              exact ⟨[], by rw [List.forall₂_nil_right_iff.mp htab]; exact .nil,
                fun h => absurd hmt h, fun _ => rfl, by simp [tabRows]⟩
            have hnt := hmt
            have hgt := P.goods _ hρt
            rcases pinned_lists hAt hnt (fun _ _ => pinned F0 hgt hnt) (repLists_nodup hw hval) with
              h0 | ⟨v, ts, h1, hts, hpin, -⟩
            · rw [h0] at htab
              refine ⟨[], by rw [List.forall₂_nil_right_iff.mp htab]; exact .nil, fun _ i => ?_,
                fun h => absurd h hmt, by simp [tabRows]⟩
              have hno : ∀ rows, ¬ Late.MayOut w ⟨Φ, t⟩ (.val (.keyed rows)) := by
                intro rows hm'
                have := (mem_repLists hAt hnt _).mpr ⟨⟨_, rfl⟩, hm'⟩
                rw [h0] at this
                cases this
              exact ⟨fun h => (lookup_tabs_none hno i h).elim,
                fun ⟨rl, hrl, _⟩ => by cases hrl⟩
            · obtain ⟨rows, rfl, hDr⟩ := lookupTab_of F0 Q.good hgt hnt ((hpin _).mpr rfl)
              rw [h1] at htab
              obtain ⟨x, u, hx, hnil, htv⟩ := List.forall₂_cons_right_iff.mp htab
              rw [List.forall₂_nil_right_iff.mp hnil] at htv
              have hpin' : ∀ o, Late.MayOut w ⟨Φ, t⟩ o ↔ o = .val (.keyed rows) := hpin
              have hlt : ts.length ≤ stepRoom := asList_len_of_small hcs hx hts
              have hrl : rows.length = ts.length := by
                simp only [Value.asList?, Option.some.injEq] at hts
                rw [← hts, List.length_map]
              exact ⟨[rows], by rw [htv]; exact .cons hx .nil,
                fun _ i => lookup_tabs_one (fun h => hnt (F0.changes _ h.2)) hpin' hDr hAk i, fun h => absurd h hmt,
                by simp [tabRows]; omega⟩
          have hK : keys.val.map (·.val) = (lookupKeys ks).2 := hk
          have hrds : ∀ ρ, ρ ∈ readsAdd [⟨Φ, t⟩] πs ↔ ρ ∈ lookupPs Φ t ks := fun ρ => by
            rw [mem_readsAdd, List.mem_singleton]
            exact hπs ρ
          obtain ⟨⟨res,⟨⟩⟩,run,herr,hok⟩ := spec_imp_exists (lookup_tables_loop_spec heap
            (alloc.vec.Vec.deref keys) (alloc.vec.Vec.deref val1) (by simpa using hkr)
            tables htabs hw (by omega))
          simp only [Merge.SortHost.direct] at run
          rw [run,bind_ok]
          dsimp only at herr hok ⊢
          cases res with
          | Err reason =>
            exact False.elim (Nat.not_lt_of_ge hcap (herr _ rfl).2)
          | Ok answer =>
            simp only [uncurry,spec_ok,bind_ok,
              QueryWorld.branch_ok']
            refine ⟨.inl ⟨rfl,rfl,fun _ e => by cases e⟩, Kept.refl hw hcs, (fun e he => by cases he), fun res' hres' => ?_⟩
            cases hres'
            obtain ⟨C,hC,hCx⟩ := hok answer rfl
            simp only [deref_val,hK] at hCx
            refine ⟨rfl, C, _, hC, hg2.2.1.1, hg2.2.1.2.1,
              fun ρ => (hrds ρ).trans (lookup_reads_all hall hm ρ).symm, fun hmt => ?_, fun hmt => ?_⟩
            · exact lookup_keyTop_exact hall hm (fun o h => lTabs_inst o h) (hinst hmt) hCx
            · obtain rfl := htop0 hmt
              obtain ⟨M, o, h, hV, hp⟩ := lookup_present_run hall hm
              refine exact_congr (fun o' => ((clo_congr (fun o => ?_) o').trans
                (clo_present_rv (fun _ h => h.2) ⟨o, ⟨M, _, h, hV⟩, hp⟩ o').symm)) hCx
              simp [RecordJoin.Union, LTabs]
      | false =>
        obtain ⟨hbtf, hat⟩ := Bool.or_eq_false_iff.mp hgo
        have hnt : ¬ Late.MayBePresent w ⟨Φ, t⟩ := fun h => by
          rw [(rep_isTop hAt).mpr h] at hbtf
          cases hbtf
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok,uncurry]
        obtain ⟨⟨res,heap1,more1⟩,search,hpost⟩ := spec_imp_exists
          (searching (Array.to_slice (Std.Array.empty eval.outcome.Entry)) rfl)
        rw [search,bind_ok]
        cases res with
        | Err e' =>
          obtain ⟨hK, hask⟩ := Sr.askErr (fun hs hq hpre => lookup_wit_errRead
            (fun ρ h => hEx ρ (by simpa using h)) hs hq hpre) hpost
          simp only [Std.uncurry_apply_pair,
            spec_ok]
          refine ⟨.inr ⟨_,_,rfl,search,fun _ he => ?_⟩,hK, fun e'' he => by cases he; exact hask, fun res hres => by cases hres⟩
          cases he; rfl
        | Ok g =>
          obtain ⟨hK, rfl, ⟨-, a, rs, hg, hex, hrd, -⟩, -⟩ := Sr.ok hpost
          simp only [Std.uncurry_apply_pair]
          have hexW : Exact (Clo (WitOut w R .pass ⟨Φ, .lookup t ks⟩)) a :=
            exact_congr (clo_congr fun o => by
              rw [show modeOf' eval.query.astep.Mode.Pass = .pass from rfl, witOutF_nil]) hex
          have hrdW : ∀ ρ, ρ ∈ rs ↔ WitRead w R .pass ⟨Φ, .lookup t ks⟩ ρ := fun ρ => by
            rw [hrd ρ, show modeOf' eval.query.astep.Mode.Pass = .pass from rfl, witReadF_nil]
          refine spec_bind (gathered_into_result_spec g) ?_
          rintro res ⟨hr1, hr2⟩
          rw [spec_ok]
          refine ⟨.inr ⟨_,_,rfl,search,fun _ he => by cases he⟩,hK, fun e'' he => (by cases he), fun res' hres' => ?_⟩
          simp only [core.result.Result.Ok.injEq] at hres'
          subst hres'
          refine ⟨rfl, a, rs, by rw [hr1]; exact hg.1, by rw [hr2]; exact hg.2.1.1, hg.2.1.2.1, ?_⟩
          cases hae : ((πs.take m).map fun σ => (R σ).rep).any ARep.isEmptyB with
          | true =>
            -- no step over witnesses, as no step of the world
            have he := hempty' hae
            have hemp : Exact (Clo fun _ => False) a :=
              exact_congr (clo_congr fun o => ⟨fun ⟨_, M', rs', h1, h2, h3⟩ =>
                (lookup_wit_none he h1 h2 h3).elim, False.elim⟩) hexW
            have hcl : ∀ Pr : Outcome → Prop,
                Exact (Clo fun o => StepOut w ⟨Φ, .lookup t ks⟩ o ∧ Pr o) a := fun Pr =>
              exact_congr (clo_congr fun o => ⟨False.elim, fun ⟨⟨M, rs', h1, h2⟩, _⟩ =>
                lookup_none he M rs' o h1 h2⟩) hemp
            refine ⟨fun ρ => (hrdW ρ).trans ⟨fun ⟨_, M', rs', o, h1, h2, h3, _⟩ =>
                (lookup_wit_none he h1 h2 h3).elim, fun h => (lookup_reads_none he ρ h).elim⟩,
              fun _ => exact_congr (clo_congr fun o => by simp) (hcl fun _ => True),
              fun _ => hcl _⟩
          | false =>
            have hmlen := hfull hae
            subst hmlen
            simp only [List.take_length] at hin hat
            have hntAll : ∀ ρ ∈ lookupPs Φ t ks, ¬ Late.MayBePresent w ρ := by
              intro ρ hρ hmp
              rcases (hπs ρ).mpr hρ with rfl | hρ'
              · exact hnt hmp
              · have hb := (rep_isTop (hEx _ (hin _ hρ'))).mpr hmp
                have := List.any_eq_false.mp hat _ (List.mem_map_of_mem hρ')
                simp [hb] at this
            have hAll : ∀ ρ ∈ lookupPs Φ t ks, Late.ARec.Rep w ρ (R ρ) := by
              intro ρ hρ
              rcases (hπs ρ).mpr hρ with rfl | hρ'
              · exact hAt
              · exact hEx _ (hin _ hρ')
            refine ⟨fun ρ => (hrdW ρ).trans (lookup_wit_reads (fun h => hnt (F0.changes _ h.2)) hAll hntAll ρ), fun _ => ?_,
              fun h => absurd h hnt⟩
            have := lookup_wit_exact (T := fun _ => False)
              (fun h => hnt (F0.changes _ h.2)) hAll hntAll
              (exact_congr (clo_congr fun o => by simp [RecordJoin.Union]) hexW)
            exact exact_congr (clo_congr fun o => by simp [RecordJoin.Union]) this

theorem direct_lookup (look : eval.query.astep.Look) (place : eval.outcome.Place)
    (heap : eval.heap.Heap) (more : alloc.vec.Vec eval.outcome.Place) :
    Lemma.Link.QueryLists.directLookup look.ctx heap look place more =
    lookupAfter look place heap more (fun fixed =>
      Lemma.Link.QueryLists.directSearch heap look place .Pass fixed more) := by
  unfold Lemma.Link.QueryLists.directLookup eval.query.astep.lists.try_lookup lookupAfter
  simp only [Std.bind_assoc]
  congr 1
  funext input
  obtain ⟨r,⟨⟩⟩ := input
  rcases r with (_|answer) | reason
  · simp only [uncurry, QueryWorld.branch_ok', bind_ok, lift, Lemma.Link.QueryLists.directSearch, Std.bind_assoc]
    congr 1
    funext result
    obtain ⟨status,dst,ms,⟨⟩⟩ := result
    cases status <;> simp only [uncurry,QueryWorld.branch_ok',QueryWorld.branch_err',
      QueryWorld.from_residual_err',bind_ok,eval.query.astep.Gathered.into_result]
  · simp only [uncurry,QueryWorld.branch_ok',bind_ok]
  · simp only [uncurry,QueryWorld.branch_err',QueryWorld.from_residual_err',bind_ok]

/-- **`lookup`** of `astep/lists.rs` at `place`. -/
theorem lookup_motion (F0 : FamWorld w A) (P : RepsAt w A look heap gv R)
    (Q : PlaceAt w A look.ctx.program.exprs.nodes.val heap place ⟨Φ, .lookup t ks⟩)
    (hcap : heap.cells.val.length ≤ heapRoom) (hmore : more.val.length ≤ heapRoom) :
    Lemma.Link.QueryLists.directLookup look.ctx heap look place more ⦃ r =>
      LookupMotion look place heap more r ∧
      LookupPost look.ctx.program.exprs.nodes.val w A heap gv ⟨Φ, .lookup t ks⟩ ⟨Φ, t⟩ more r ⦄ := by
  rw [direct_lookup]
  exact lookup_after F0 P Q hcap _ (fun src empty => (lookup_searchAt P Q).search src empty more hmore)

/-- **`lookup`** of `astep/lists.rs` at `place`. -/
theorem lookup_spec (F0 : FamWorld w A) (P : RepsAt w A look heap gv R)
    (Q : PlaceAt w A look.ctx.program.exprs.nodes.val heap place ⟨Φ, .lookup t ks⟩)
    (hcap : heap.cells.val.length ≤ heapRoom) (hmore : more.val.length ≤ heapRoom) :
    Lemma.Link.QueryLists.directLookup look.ctx heap look place more ⦃ r =>
      LookupPost look.ctx.program.exprs.nodes.val w A heap gv ⟨Φ, .lookup t ks⟩ ⟨Φ, t⟩ more r ⦄ := by
  exact spec_mono (lookup_motion F0 P Q hcap hmore) (fun _ h => h.2)

end Lemma.Link.QueryLists
