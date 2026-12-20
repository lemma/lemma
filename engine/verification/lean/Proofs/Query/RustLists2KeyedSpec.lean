module

public import Proofs.Query.RustLists2KeyedAbs
public import Proofs.Query.RustSearchDistinct
public import Proofs.Query.RustSearchMiss
public import Proofs.Steps.WorldSideKeyed

/-! **`keyed_spec`**, the whole `keyed` of `astep/lists.rs` (`unique` and `index`).

The list place not given is the error. A place needed and not given while the keys are collected is
the list's element or a key place of an instance that an element may be, both below the place. Then
(`KRun`):

- an element that can not be keyed: no run, so nothing;
- the list place or a place collected may have a `present` source: every outcome is a violation, a
  boolean or a table, so the rep is `topR`; the reads are the list and the places collected;
- else each place collected has one outcome, and the step over these outcomes (`KeyedFix`) gives the
  classes and the reads of the abstract step. The search needs no place. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family

variable {w : Late.World} {A : Annotations} {look : eval.query.astep.Look} {place : eval.outcome.Place}
  {lI : Usize} {heap : eval.heap.Heap} {gv : List Place} {R : Place → ARec}
  {more : alloc.vec.Vec eval.outcome.Place} {Φ : Ir.Frame} {x l : Expr} {b : Bool}

/-! ## The entries fixed -/

theorem raiseEnv_of (P : RepsAt w A look heap gv R) : RaiseEnv look.ctx w.ctx :=
  ⟨P.env.ctxRep.1, P.env.wf.1, P.env.delta, P.env.wf.2.2.2.2⟩

theorem pureEnvR_of (P : RepsAt w A look heap gv R) : PureEnvR look.ctx heap w.ctx :=
  ⟨P.env.ctxRep.1, P.env.wf.1, P.env.wf.2.2.1, P.env.delta, P.env.small, P.env.wf.2.2.2.2⟩

/-- **`given`**: the rep of a place given, one of the reps given. -/
theorem given_mem_spec {nodes : List ir.program.Node} (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    (h : ReadRepsRep nodes heap look.reps gv R) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) (hin : π ∈ gv) :
    eval.query.astep.lists.given look p ⦃ r =>
      RepRep nodes heap r (R π).rep ∧ r ∈ look.reps.reps.val ⦄ := by
  unfold eval.query.astep.lists.given
  obtain ⟨o, ho, hon, hos⟩ := spec_imp_exists (readReps_rep_mem_spec hn hw h hp)
  rw [ho, bind_ok]
  cases o with
  | none => exact absurd hin (hon.1 rfl)
  | some r => simp only [spec_ok]; exact (hos r rfl).2

/-- **`first_outcomes`**: for each place, given and with an outcome, the first witness of its set. -/
theorem first_outcomes_spec (P : RepsAt w A look heap gv R) {v : Slice eval.outcome.Place}
    {πs : List Place}
    (hp : List.Forall₂ (PlaceRep look.ctx.program.exprs.nodes.val heap) v.val πs)
    (hin : ∀ π ∈ πs, π ∈ gv ∧ ∃ o, Late.MayOut w π o) (hlen : πs.length + 1 ≤ Usize.max) :
    eval.query.astep.lists.first_outcomes heap look v ⦃ r =>
      Kept look.ctx.program.exprs.nodes.val heap r.2 ∧
      (∀ e, r.1 = .Err e → e = .Stop .Index) ∧
      ∀ es, r.1 = .Ok es → ∃ F, List.Forall₂
        (EntryRep look.ctx.program.exprs.nodes.val r.2) es.val F ∧ F.map (·.place) = πs ∧
        ∀ e ∈ F, e.outcome ∈ witnesses w.ctx e.place (R e.place).rep .pass ⦄ := by
  set nodes := look.ctx.program.exprs.nodes.val with hnodes
  have hn : WfExprs nodes := P.env.wf.1.1
  have hlv : v.val.length = πs.length := hp.length_eq
  have hsl := Slice.len_val v
  unfold eval.query.astep.lists.first_outcomes eval.query.astep.lists.first_outcomes_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.heap.Heap × alloc.vec.Vec eval.outcome.Entry × Usize =>
      πs.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ πs.length ∧ Kept nodes heap q.1 ∧ ∃ F,
      List.Forall₂ (EntryRep nodes q.1) q.2.1.val F ∧ F.map (·.place) = πs.take q.2.2.val ∧
        ∀ e ∈ F, e.outcome ∈ witnesses w.ctx e.place (R e.place).rep .pass)
  · rintro ⟨h, es, k⟩ ⟨hk, hK, F, hF, hFp, hFw⟩
    dsimp only at hk hK hF hFp hFw ⊢
    unfold eval.query.astep.lists.first_outcomes_loop.body
    by_cases hlt : k < Slice.len v
    · have hlt' : k.val < πs.length := by scalar_tac
      obtain ⟨π, hπ⟩ : ∃ π, πs[k.val]? = some π := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨p, hpe, hpr⟩ := Lemma.Link.forall₂_getElem?' hp hπ
      have hat : eval.query.astep.Look.mk (eval.context.Ctx.mk look.ctx.program
          look.ctx.annotations look.ctx.tables look.ctx.request) look.reps = look := rfl
      have hat' : eval.context.Ctx.mk look.ctx.program
          look.ctx.annotations look.ctx.tables look.ctx.request = look.ctx := rfl
      simp only [hlt, ↓reduceIte]
      refine spec_bind (table_room_spec _) ?_
      intro r1 hr1
      cases r1 with
      | Err e =>
        subst hr1
        simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
        exact ⟨hK, fun e he => by cases he; rfl, fun es he => by cases he⟩
      | Ok u =>
        have hroom : h.cells.val.length ≤ heapRoom := by
          have h1 : (alloc.vec.Vec.len h.cells).val ≤ heapRoom := hr1
          rw [alloc.vec.Vec.len_val] at h1
          exact h1
        simp only [QueryWorld.branch_ok', bind_ok, Lemma.Link.typ_slice_index _ _ _ hpe]
        rw [hat, hat']
        have P' := P.mono hK
        have hpr' := placeRep_mono (nodesMono_refl _) hK.1 hpr
        obtain ⟨hπg, o0, ho0⟩ := hin π (List.mem_of_getElem? hπ)
        refine spec_bind (given_mem_spec hn hK.2.1 P'.reps hpr' hπg) ?_
        rintro r2 ⟨hr2, hmem⟩
        have hbig : 4294967295 ≤ Usize.max := by scalar_tac
        obtain ⟨ws, h1, hws, hx1, hw1, hcs1, -, hwf⟩ := witnesses_spec (raiseEnv_of P) hK.2.1
          hK.2.2 (show WitRoom h by unfold WitRoom; omega) (ρ := π) hpr'.1 hr2 .Pass
          (fun h => by cases h) ((P.repLen r2 hmem).trans (Nat.div_le_self _ _))
        rw [hws, bind_ok]
        simp only [Std.uncurry_apply_pair]
        obtain ⟨y, hy, -⟩ := witness_cover (P.recs π hπg) ho0 .pass (fun h => by cases h) w.ctx
        obtain ⟨y0, hy0⟩ : ∃ y0, (witnesses w.ctx π (R π).rep .pass)[0]? = some y0 :=
          ⟨_, List.getElem?_eq_getElem (List.length_pos_of_mem hy)⟩
        obtain ⟨oR, hoe, hor⟩ := Lemma.Link.forall₂_getElem?' hwf hy0
        have hesl : es.val.length = k.val := by
          have h1 := hF.length_eq
          have h2 := congrArg List.length hFp
          simp only [List.length_map, List.length_take] at h2
          omega
        obtain ⟨es1, hes1, hes1v⟩ := spec_imp_exists
          (alloc.vec.Vec.push_spec es (⟨p, oR⟩ : eval.outcome.Entry) (by omega))
        obtain ⟨k1, hke, hk1⟩ := Cursor.usize_succ (k := k) (by omega)
        rw [HeapSpec.vec_index_ok (by simpa using hoe), bind_ok, hes1, bind_ok, hke, bind_ok,
          spec_ok]
        have hK1 : Kept nodes heap h1 := hK.trans ⟨hx1, hw1, hcs1⟩
        refine ⟨⟨by dsimp only; omega, hK1, F ++ [⟨π, y0, []⟩], ?_, ?_, ?_⟩, by dsimp only; omega⟩
        · dsimp only
          rw [hes1v]
          exact List.rel_append (hF.imp fun _ _ he => entryRep_mono (nodesMono_refl _) hx1 he)
            (.cons ⟨placeRep_mono (nodesMono_refl _) hx1 hpr', hor⟩ .nil)
        · dsimp only
          rw [hk1, Lemma.Link.QueryGraph.take_succ_of hπ]
          simp [hFp]
        · intro e he
          rcases List.mem_append.mp he with he | he
          · exact hFw e he
          · cases List.mem_singleton.mp he
            exact List.mem_of_getElem? hy0
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : πs.length ≤ k.val := by scalar_tac
      rw [List.take_of_length_le hge] at hFp
      exact ⟨hK, fun e he => (by cases he), fun es' he => by cases he; exact ⟨F, hF, hFp, hFw⟩⟩
  · exact ⟨by simp, Kept.refl P.env.wf.2.2.1 P.env.small, [], by simp, by simp, by simp⟩

/-! ## The places that may be present -/

/-- **`top_reading`**: the rep of every violation, boolean and table, and the reads of the list and of
the places, each once. -/
theorem top_reading_spec {nodes : List ir.program.Node} (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {list : eval.outcome.Place} {ρl : Place} (hl : PlaceRep nodes heap list ρl)
    {v : Slice eval.outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes heap) v.val πs) (hroom : πs.length + 3 ≤ Usize.max) :
    eval.query.astep.lists.top_reading list v ⦃ res => ∃ C rds, RepRep nodes heap res.rep C ∧
      List.Forall₂ (PlaceRep nodes heap) res.reads.val rds ∧ rds.Nodup ∧
      Exact (Clo (Union (fun _ => False) RV)) C ∧ ∀ ρ, ρ ∈ rds ↔ ρ = ρl ∨ ρ ∈ πs ⦄ := by
  unfold eval.query.astep.lists.top_reading
  obtain ⟨g0, hg0e, hg0⟩ := spec_imp_exists (gathered_new_spec nodes heap)
  obtain ⟨r, hre, hr⟩ := spec_imp_exists (top_rep_spec nodes heap)
  rw [hg0e, bind_ok, hre, bind_ok]
  have h0 : topR.size = 0 := rfl
  refine spec_bind (gathered_join_rep_spec hw hg0 hr (by rw [aRep_empty_size0, h0]; omega)
    exact_empty topR_exact) ?_
  rintro g1 ⟨C, hg1, hC, -⟩
  refine spec_bind (gathered_read_spec hn hw hg1 hl (by simp; omega)) ?_
  rintro g2 ⟨hg2, -⟩
  simp only [List.not_mem_nil, ↓reduceIte, List.nil_append] at hg2
  refine spec_bind (top_reading_loop_spec hn hw hp hg2 (by simp; omega)) ?_
  rintro g3 ⟨hg3, -⟩
  refine spec_mono (gathered_into_result_spec g3) ?_
  rintro res ⟨hr1, hr2⟩
  refine ⟨C, _, by rw [hr1]; exact hg3.1, by rw [hr2]; exact hg3.2.1.1, hg3.2.1.2.1, hC, fun ρ => ?_⟩
  rw [mem_readsAdd, List.mem_singleton]

/-- The run of `unique` or `index` that passes a violation of the list on. -/
theorem keyed_none_run (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true)) {y : Outcome}
    (hy : Late.MayOut w ⟨Φ, l⟩ y) (hn : y.NoValue) :
    Late.AStep w (Decide.setM (fun _ => none) ⟨Φ, l⟩ y) ⟨Φ, x⟩ [⟨Φ, l⟩] y ∧
      Valid w (Decide.setM (fun _ => none) ⟨Φ, l⟩ y) [⟨Φ, l⟩] :=
  ⟨keyed_aStep hx (step_none (keyed_listOf hx) (Decide.setM_at _ _ _) hn)
    (fun _ => .none (Or.inl rfl) hn), Decide.valid_set (valid_nil _) hy⟩

/-- A value of `unique` or `index`: a boolean (rigid) or a table (list-like). -/
theorem keyed_stepOut_val (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    {v : Value} (h : StepOut w ⟨Φ, x⟩ (.val v)) : v.Rigid ∨ v.IsListLike := by
  obtain ⟨M, rs, hA, hV⟩ := h
  rcases keyed_runs hx hA hV with ⟨v', ts, rk, os, -, -, -, ho, -⟩ | ⟨-, hn, -⟩
  · rcases Family.strict_cases ho with ⟨vs, -, hf⟩ | hn
    · rcases QueryDepthW.TS.keyedOut_val hf with ⟨-, y, rfl⟩ | ⟨-, rows, rfl⟩
      · exact Or.inl (Value.Rigid.scalar (by simp [view]))
      · exact Or.inr ⟨_, rfl⟩
    · exact absurd rfl (hn v)
  · exact absurd rfl (hn v)

/-- When a run may give a `present` source, a rep exact for the violations, the rigid values and the
tables is exact for the closure of the outcomes of the abstract step. -/
theorem keyed_top_exact (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hp : ∃ o, StepOut w ⟨Φ, x⟩ o ∧ o.HasPresent) {C : ARep}
    (hC : Exact (Clo (Union (fun _ => False) RV)) C) : Exact (Clo (StepOut w ⟨Φ, x⟩)) C := by
  obtain ⟨p0, hp0, hpp⟩ := hp
  refine exact_transfer hC (fun o ho => ⟨p0, hp0, .present ?_ hpp⟩) (fun o ho => ⟨presentOut,
    Or.inr presentOut_rv, .present ?_ presentOut_has⟩)
  · rcases ho with h | h
    · exact h.elim
    · cases o with
      | val v => exact Or.inr ⟨v, rfl, Or.inl (h v rfl)⟩
      | violation => exact Or.inl (fun v hv => by cases hv)
  · cases o with
    | val v => exact Or.inr ⟨v, rfl, keyed_stepOut_val hx ho⟩
    | violation => exact Or.inl (fun v hv => by cases hv)

/-! ## What is collected -/

/-- A place read for an element that may be keyed has an outcome. -/
theorem keyRead_out {t : Thunk} (h : KeyOK w t) {r : Place} (hr : KeyReadAt w t r) :
    ∃ o, Late.MayOut w r o := by
  rcases hr with hr | ⟨j, ps, -, -, hall, hr⟩
  · cases t with
    | ready u => simp [Thunk.reads] at hr
    | pending e Ψ =>
      cases List.mem_singleton.mp hr
      rcases h with ⟨o, ho, -⟩ | ⟨j, ps, hj, -⟩
      · exact ⟨o, forceOut_pending_iff.mp ho⟩
      · exact ⟨_, forceOut_pending_iff.mp hj⟩
  · exact hall r hr

/-- An instance that an element of a list of `unique` or `index` may be has key places. -/
theorem keyed_inst_keys (F : FamWorld w A) (hx : x = .unique l ∨ x = .index l)
    (hg : Late.GoodP w A ⟨Φ, x⟩) {v : Value} {ts : List Thunk} (hm : Late.MayOut w ⟨Φ, l⟩ (.val v))
    (hv : v.asList? = some ts) {t : Thunk} (ht : t ∈ ts) {j : Instance}
    (hj : Late.ForceOut w t (.val (.inst j))) : ∃ qs, keyPlaces w.ctx.prog j = some qs := by
  have H := F.hyp
  obtain ⟨d, Γ, a, hP⟩ := good_placeTyW hg
  obtain ⟨T0, hT0⟩ := TS.typedP_of H hP (by rcases hx with rfl | rfl <;> simp [Expr.IsSizeOf])
  obtain ⟨E, s, ps, hlT, hs, hk⟩ : ∃ E s ps, Typed w.ctx.prog Γ l (.list E) ∧
      E.instDefs = some s ∧ KeyParts w.ctx.prog s ps := by
    rcases hx with rfl | rfl
    · cases hT0 with | unique hl hs hk => exact ⟨_, _, _, hl, hs, hk⟩
    · cases hT0 with | index hl hs hk _ => exact ⟨_, _, _, hl, hs, hk⟩
  obtain ⟨pa, hpa⟩ := TS.occ_part H hP.1 (p := l) (by rcases hx with rfl | rfl <;> rfl)
    (by rcases hx with rfl | rfl <;> simp [Expr.IsGiven])
    (by rcases hx with rfl | rfl <;> simp [Expr.parts])
  have hts := TS.operand_elems (TS.mayOut_ok H (hm.sound F.sound)) hv ⟨hpa, hP.2⟩ hlT
  have hrig : ¬ (Value.inst j).Rigid := fun h0 => Value.Rigid.ne_inst h0 j rfl
  obtain ⟨-, hds⟩ := TS.inst_fact (TS.forceOut_ok H (hj.sound F.sound) _ rfl hrig Φ _ (hts t ht))
  obtain ⟨D, hD, -, hkpD⟩ := hk.2 _ (hds s hs)
  exact TS.keyPlaces_some hD hkpD

/-- What `keys_of_lists` has collected over the lists of the list place. -/
inductive KRun (w : Late.World) (gv : List Place) (R : Place → ARec) (ρl : Place) (πs : List Place) :
    Bool → Bool → Prop
  /-- An element that can not be keyed. -/
  | none {t : Bool} {v : Value} {ts : List Thunk} (pin : ∀ o, Late.MayOut w ρl o ↔ o = .val v)
      (list : v.asList? = some ts) (no : ¬ ∀ t ∈ ts, KeyOK w t) : KRun w gv R ρl πs false t
  /-- The list place may be present. -/
  | topList (top : Late.MayBePresent w ρl) (nil : πs = []) : KRun w gv R ρl πs true true
  /-- A place collected may be present. -/
  | topKey {v : Value} {ts : List Thunk} (nt : ¬ Late.MayBePresent w ρl)
      (pin : ∀ o, Late.MayOut w ρl o ↔ o = .val v) (list : v.asList? = some ts)
      (all : ∀ t ∈ ts, KeyOK w t) (reads : ∀ r, r ∈ πs ↔ ∃ t ∈ ts, KeyReadAt w t r)
      (top : ∃ r ∈ πs, Late.MayBePresent w r) : KRun w gv R ρl πs true true
  /-- Every place has one outcome, or there is no list. -/
  | fixed (nt : ¬ Late.MayBePresent w ρl)
      (places : ∀ r ∈ πs, r ∈ gv ∧ ¬ Late.MayBePresent w r ∧ ∃ o, Late.MayOut w r o)
      (looked : ∀ v ts, Late.MayOut w ρl (.val v) → v.asList? = some ts →
        ts.length ≤ stepRoom ∧ listReads w.ctx.prog (repOf R) ts = πs ∧
        ∀ t ∈ ts, ElemLooked gv R w.ctx.prog t ∧ KeyOK w t) : KRun w gv R ρl πs true false

/-- **`keys_of_lists`** over the lists of the rep of the list place. -/
theorem keyed_collect_spec (F : FamWorld w A) (P : RepsAt w A look heap gv R)
    (Q : PlaceAt w A look.ctx.program.exprs.nodes.val heap place ⟨Φ, x⟩)
    (hx : x = .unique l ∨ x = .index l) (hρl : (⟨Φ, l⟩ : Place) ∈ gv)
    (hcap : heap.cells.val.length ≤ heapRoom) {s : Slice Usize}
    (hs : List.Forall₂ (fun (i : Usize) y =>
      ValueRep look.ctx.program.exprs.nodes.val heap i.val y) s.val (repLists (R ⟨Φ, l⟩).rep))
    (hnd : (repLists (R ⟨Φ, l⟩).rep).Nodup) {b : Bool} (hb : b = true ↔ ∃ p, (R ⟨Φ, l⟩).rep = .top p) :
    eval.query.astep.lists.keys_of_lists heap look s
      { reads := alloc.vec.Vec.new eval.outcome.Place, any_top := b, every := true } ⦃ r =>
      Kept look.ctx.program.exprs.nodes.val heap r.2.1 ∧
      (∀ e, r.1 = .Err e →
        AskErr look.ctx.program.exprs.nodes.val w A gv ⟨Φ, x⟩ r.2.1 more more e) ∧
      (∀ u, r.1 = .Ok u → r.2.2.every = true → ∃ πs,
        List.Forall₂ (PlaceRep look.ctx.program.exprs.nodes.val r.2.1) r.2.2.reads.val πs ∧
        KRun w gv R ⟨Φ, l⟩ πs r.2.2.every r.2.2.any_top) ∧
      (∀ u, r.1 = .Ok u → r.2.2.every = false → ∃ πs,
        KRun w gv R ⟨Φ, l⟩ πs r.2.2.every r.2.2.any_top) ⦄ := by
  classical
  set nodes := look.ctx.program.exprs.nodes.val with hnodes
  have hn : WfExprs nodes := P.env.wf.1.1
  have hw : WfHeap nodes heap := P.env.wf.2.2.1
  have hA := P.recs _ hρl
  have hgl := P.goods _ hρl
  have hbig : 4294967295 ≤ Usize.max := by scalar_tac
  have hrun0 : RunRep nodes heap (repOf R) b
      { reads := alloc.vec.Vec.new eval.outcome.Place, any_top := b, every := true } [] :=
    ⟨.nil, by simp⟩
  by_cases hm : Late.MayBePresent w ⟨Φ, l⟩
  · -- the list place may be present: no list
    have hbt : b = true := hb.mpr (hA.top.mpr hm)
    subst hbt
    refine keys_of_lists_spec heap look s _ (Or.inl ⟨?_, Kept.refl hw P.env.small,
      fun e he => (by cases he), fun u _ _ => ⟨[], .nil, .topList hm rfl⟩,
      fun u _ h => (by cases h)⟩)
    rw [repLists_top hA hm] at hs
    exact List.forall₂_nil_right_iff.mp hs
  have hbf : b = false := by
    cases b with
    | false => rfl
    | true => exact absurd (hA.top.mp (hb.mp rfl)) hm
  subst hbf
  have hpu : ∀ o o', Late.MayOut w ⟨Φ, l⟩ o → Late.MayOut w ⟨Φ, l⟩ o' → o = o' := fun _ _ => pinned F hgl hm
  rcases pinned_lists hA hm hpu hnd with hnil | ⟨v, ts, hv1, hts, hpin, -⟩
  · -- no list
    refine keys_of_lists_spec heap look s _ (Or.inl ⟨?_, Kept.refl hw P.env.small,
      fun e he => (by cases he), fun u _ _ => ⟨[], .nil, .fixed hm (by simp) fun v ts h1 h2 => ?_⟩,
      fun u _ h => (by cases h)⟩)
    · rw [hnil] at hs
      exact List.forall₂_nil_right_iff.mp hs
    · have := (mem_repLists hA hm v).mpr ⟨⟨ts, h2⟩, h1⟩
      rw [hnil] at this
      cases this
  · -- one list
    rw [hv1] at hs
    obtain ⟨vI, u', hvI, hnil', hs'⟩ := List.forall₂_cons_right_iff.mp hs
    rw [List.forall₂_nil_right_iff.mp hnil'] at hs'
    have hl := (hpin _).mpr rfl
    have hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max := fun ρ h => by
      have := given_size P.reps ρ h; omega
    refine keys_of_lists_spec heap look s _ (Or.inr ⟨vI, hs', spec_mono (keys_of_list_spec look hn
      (pureEnvR_of P) P.reps hsz hvI hts hcap hrun0 rfl fun t ht hrd j hj =>
        keyed_inst_keys F hx Q.good hl hts ht ((mem_elemVals P.recs hrd).mp hj)) ?_⟩)
    rintro ⟨r1, heap1, run⟩ ⟨hK, herr, hok⟩
    dsimp only at hK herr hok ⊢
    have hlt : ts.length ≤ stepRoom := asList_len_of_small P.env.small hvI hts
    refine ⟨hK, fun e he => ?_, fun u hu hev => ?_, fun u hu hev => ?_⟩
    · have := herr e he
      cases e with
      | Stop s => exact this
      | Need q =>
        obtain ⟨σ, hq, t, ht, hσ, hmiss⟩ := this
        refine askErr_one hq ⟨hσ, ?_⟩
        rcases hmiss with hr | ⟨hrd, j, ps, hj, hk, hσp⟩
        · exact wanted_picked F Q.good (by
            rcases hx with h | h
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))) (fun h => hm (F.changes _ h)) hl hts ht hr
        · exact wanted_key F hx Q.good hgl hm hl hts ht ((mem_elemVals P.recs hrd).mp hj) hk hσp
    · rcases hok hu with ⟨-, hrr, hall⟩ | ⟨h, -⟩
      · have hall' : ∀ t ∈ ts, ElemLooked gv R w.ctx.prog t ∧ KeyOK w t := fun t ht =>
          ⟨(hall t ht).1, (elemOk_iff P.recs (hall t ht).1).mp (hall t ht).2⟩
        have hmem : ∀ r, r ∈ listReads w.ctx.prog (repOf R) ts ↔ ∃ t ∈ ts, KeyReadAt w t r :=
          fun r => mem_listReads.trans (exists_congr fun t =>
            and_congr_right fun ht => elemReads_iff P.recs (hall t ht).1)
        have hgv : ∀ r ∈ listReads w.ctx.prog (repOf R) ts, r ∈ gv := fun r hr => by
          obtain ⟨t, ht, hr⟩ := (hmem r).mp hr
          exact elemReads_gv P.recs (hall t ht).1 hr
        refine ⟨_, hrr.1, ?_⟩
        rw [hev]
        have htop := hrr.2
        simp only [Bool.false_or] at htop
        cases hat : run.any_top with
        | true =>
          rw [hat] at htop
          obtain ⟨r, hr, hrt⟩ := List.any_eq_true.mp htop.symm
          exact .topKey hm hpin hts (fun t ht => (hall' t ht).2) hmem
            ⟨r, hr, (rep_isTop (P.recs r (hgv r hr))).mp hrt⟩
        | false =>
          rw [hat] at htop
          refine .fixed hm (fun r hr => ⟨hgv r hr, fun hp => ?_, ?_⟩) fun v' ts' h1 h2 => ?_
          · have := List.any_eq_false.mp htop.symm r hr
            exact this ((rep_isTop (P.recs r (hgv r hr))).mpr hp)
          · obtain ⟨t, ht, hr⟩ := (hmem r).mp hr
            exact keyRead_out (hall' t ht).2 hr
          · cases (hpin _).mp h1
            rw [hts] at h2
            cases h2
            exact ⟨hlt, rfl, hall'⟩
      · rw [hev] at h; cases h
    · rcases hok hu with ⟨h, -⟩ | ⟨-, t, ht, hlk, hno⟩
      · rw [hev] at h; cases h
      · rw [hev]
        refine ⟨[], .none hpin hts fun hall => ?_⟩
        have := (elemOk_iff P.recs hlk).mpr (hall t ht)
        rw [hno] at this
        cases this

/-! ## The rule -/

/-- What `unique` and `index` give when no place is missing: the rep is exact for the closure of the
outcomes of the abstract step; the reads are its reads, or the list alone when the list place may be
present. -/
def KeyedOk (nodes : List ir.program.Node) (w : Late.World) (π ρl : Place)
    (heap' : eval.heap.Heap) (res : eval.query.astep.AResult) : Prop :=
  ∃ sv rds, RepRep nodes heap' res.rep sv ∧ List.Forall₂ (PlaceRep nodes heap') res.reads.val rds ∧
    rds.Nodup ∧ Exact (Clo (StepOut w π)) sv ∧
    (¬ Late.MayBePresent w ρl → ∀ ρ, ρ ∈ rds ↔ ∃ M rs o, Late.AStep w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs) ∧
    (Late.MayBePresent w ρl → ∀ ρ, ρ ∈ rds ↔ ρ = ρl)

/-- The post of `keyed`. -/
def KeyedPost (nodes : List ir.program.Node) (w : Late.World) (A : Annotations) (heap : eval.heap.Heap)
    (gv : List Place) (π ρl : Place) (more : alloc.vec.Vec eval.outcome.Place)
    (r : core.result.Result eval.query.astep.AResult eval.query.table.Halt × eval.heap.Heap ×
      alloc.vec.Vec eval.outcome.Place) : Prop :=
  Kept nodes heap r.2.1 ∧ (∀ e, r.1 = .Err e → AskErr nodes w A gv π r.2.1 more r.2.2 e) ∧
  (∀ res, r.1 = .Ok res → r.2.2.val = more.val ∧ KeyedOk nodes w π ρl r.2.1 res)

/-- **The search of `unique` and `index`**: every place collected is fixed. -/
theorem keyed_searchAt (F0 : FamWorld w A) (P : RepsAt w A look heap gv R)
    (Q : PlaceAt w A look.ctx.program.exprs.nodes.val heap place ⟨Φ, x⟩)
    (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true)) {F : List Entry}
    (K : KeyedFix w A gv R ⟨Φ, l⟩ F) {fixedR : List eval.outcome.Entry}
    (hF : List.Forall₂ (EntryRep look.ctx.program.exprs.nodes.val heap) fixedR F)
    (hlen : F.length ≤ heapRoom) :
    SearchAt w A look heap gv R place ⟨Φ, x⟩ .Pass fixedR F where
  toRepsAt := P
  toPlaceAt := Q
  fam := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hx.imp And.left And.left⟩)))))
  step := searchStep_pass
  keyed := by
    intro le hle M hM hW v ts rs os h1 h2 h3
    have : le = l := by
      rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hle with h | h <;> cases h <;> rfl
    subst this
    exact keyed_room F0 P.recs P.goods K hM hW h1 h2 h3
  fix := K.fix
  fixRep := hF
  fixLen := hlen
  known := fun l' fb rv h => by rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases h
  values := fun h => by cases h

/-- **`keyed`** of `astep/lists.rs`: `unique` or `index` at `place`, its list at the node `lI`. -/
theorem keyed_spec (F0 : FamWorld w A) (P : RepsAt w A look heap gv R)
    (Q : PlaceAt w A look.ctx.program.exprs.nodes.val heap place ⟨Φ, x⟩)
    (hl : ExprRep look.ctx.program.exprs.nodes.val lI.val l)
    (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hcap : heap.cells.val.length ≤ heapRoom) (hmore : more.val.length ≤ heapRoom) :
    eval.query.astep.lists.keyed heap look place lI more ⦃ r =>
      KeyedPost look.ctx.program.exprs.nodes.val w A heap gv ⟨Φ, x⟩ ⟨Φ, l⟩ more r ⦄ := by
  classical
  set nodes := look.ctx.program.exprs.nodes.val with hnodes
  have hn : WfExprs nodes := P.env.wf.1.1
  have hw : WfHeap nodes heap := P.env.wf.2.2.1
  have hcs : CellsSmall heap := P.env.small
  have hbig : 4294967295 ≤ Usize.max := by scalar_tac
  have hx' : x = .unique l ∨ x = .index l := hx.imp And.left And.left
  have hrho : PlaceRep nodes heap { place with expr := lI } ⟨Φ, l⟩ := ⟨Q.rep.1, hl⟩
  unfold eval.query.astep.lists.keyed
  obtain ⟨r0, hr0, herr0, hok0⟩ := spec_imp_exists (rep_of_spec hn hw P.reps hrho)
  rw [hr0, bind_ok]
  cases r0 with
  | Err q =>
    obtain ⟨rfl, hq⟩ := (herr0 q).mp rfl
    simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
    refine ⟨Kept.refl hw hcs, fun e' he => ?_, fun res hres => by cases hres⟩
    cases he
    exact askErr_one hrho ⟨hq, wanted_list F0 Q.good (keyed_listOf hx)⟩
  | Ok val =>
    obtain ⟨hρl, hval⟩ := hok0 val rfl
    simp only [QueryWorld.branch_ok', bind_ok]
    obtain ⟨t, hte, ht⟩ := spec_imp_exists (rep_is_top_spec hval)
    obtain ⟨lists, hls, hlv⟩ := spec_imp_exists (lists_of_spec (nodes := nodes) (heap := heap) hval)
    rw [hte, bind_ok, hls, bind_ok]
    refine spec_bind (keyed_collect_spec (more := more) F0 P Q hx' hρl hcap
      (by rw [Lemma.Proofs.deref_val]; exact hlv) (repLists_nodup hw hval) ht) ?_
    rintro ⟨r1, heap1, run⟩ ⟨hK, herr, hev, hno⟩
    dsimp only at hK herr hev hno
    simp only [Std.uncurry_apply_pair]
    cases r1 with
    | Err e' =>
      simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
      exact ⟨hK, fun e'' he => by cases he; exact herr e' rfl, fun res hres => by cases hres⟩
    | Ok u =>
      simp only [QueryWorld.branch_ok', bind_ok]
      have hlr := alloc.vec.Vec.len_val run.reads
      refine spec_bind (table_step_room_spec _) ?_
      intro r2 hr2
      cases r2 with
      | Err e' =>
        simp only at hr2
        subst hr2
        simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
        exact ⟨hK, fun e'' he => by cases he; rfl, fun res hres => by cases hres⟩
      | Ok u2 =>
        simp only at hr2
        simp only [QueryWorld.branch_ok', bind_ok]
        cases hevr : run.every with
        | false =>
          -- an element that can not be keyed
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨πs, hk⟩ := hno u rfl hevr
          rw [hevr] at hk
          cases hk with
          | none pin list no =>
            have hno' : ∀ M rs o, Late.AStep w M ⟨Φ, x⟩ rs o → ¬ Valid w M rs := fun M rs o h1 h2 => by
              obtain ⟨rk, os, hKW, -, -⟩ := keys_inv hx pin list h1 h2
              exact no ((keysW_exists _).mp ⟨rk, os, hKW⟩)
            obtain ⟨g0, hg0e, hg0⟩ := spec_imp_exists (gathered_new_spec nodes heap1)
            rw [hg0e, bind_ok]
            refine spec_bind (gathered_into_result_spec g0) ?_
            rintro res ⟨hr1, hr2⟩
            rw [spec_ok]
            refine ⟨hK, fun q hq => (by cases hq), fun res' hres' => ?_⟩
            simp only [core.result.Result.Ok.injEq] at hres'
            subst hres'
            refine ⟨rfl, ARep.empty, [], by rw [hr1]; exact hg0.1, by rw [hr2]; exact hg0.2.1.1,
              List.nodup_nil, exact_congr (clo_congr fun o => ⟨False.elim,
                fun ⟨M, rs, h, hV⟩ => hno' M rs o h hV⟩) exact_empty,
              fun _ ρ => ⟨fun h => (by cases h), fun ⟨M, rs, o, h, hV, _⟩ => (hno' M rs o h hV).elim⟩,
              fun hp => ?_⟩
            obtain ⟨o, ho, hpo⟩ := hp
            cases (pin o).mp ho
            exact absurd rfl (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpo _)
        | true =>
          simp only [↓reduceIte]
          obtain ⟨πs, hreads, hk⟩ := hev u rfl hevr
          rw [hevr] at hk
          have hlπ : πs.length ≤ stepRoom := by
            have h1 := hreads.length_eq
            have h2 : run.reads.val.length ≤ stepRoom := le_of_eq_of_le hlr.symm hr2
            omega
          have hw1 := hK.2.1
          have hrho1 := placeRep_mono (nodesMono_refl nodes) hK.1 hrho
          cases hat : run.any_top with
          | true =>
            simp only [↓reduceIte]
            rw [hat] at hk
            refine spec_bind (top_reading_spec hn hw1 hrho1 (v := alloc.vec.Vec.deref run.reads)
              (by rw [Lemma.Proofs.deref_val]; exact hreads) (by omega)) ?_
            rintro res ⟨C, rds, hC1, hrd, hnd, hC, hrds⟩
            rw [spec_ok]
            refine ⟨hK, fun q hq => (by cases hq), fun res' hres' => ?_⟩
            simp only [core.result.Result.Ok.injEq] at hres'
            subst hres'
            cases hk with
            | topList top nil =>
              subst nil
              refine ⟨rfl, C, rds, hC1, hrd, hnd, keyed_top_exact hx ?_ hC, fun h => absurd top h,
                fun _ ρ => by rw [hrds]; simp⟩
              obtain ⟨p, hp, hpp⟩ := top
              obtain ⟨h1, h2⟩ := keyed_none_run hx hp (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hpp)
              exact ⟨p, ⟨_, _, h1, h2⟩, hpp⟩
            | topKey nt pin list all reads top =>
              obtain ⟨r, hr, hrp⟩ := top
              obtain ⟨t', ht', hrt⟩ := (reads r).mp hr
              refine ⟨rfl, C, rds, hC1, hrd, hnd, keyed_top_exact hx
                ((keys_present hx pin (not_cutAt_of_pin F0.tops pin) list).mpr ⟨all, t', ht', r, hrt, hrp⟩) hC, fun _ ρ => ?_,
                fun h => absurd h nt⟩
              rw [hrds, keys_reads hx pin (not_cutAt_of_pin F0.tops pin) list, reads]
              exact ⟨fun h => ⟨all, h⟩, fun h => h.2⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hat] at hk
            cases hk with
            | fixed nt places looked =>
              have P1 := P.mono hK
              obtain ⟨ds, hdse, hds⟩ := spec_imp_exists (distinct_spec hn hw1
                (ps := alloc.vec.Vec.deref run.reads) (by rw [Lemma.Proofs.deref_val]; exact hreads)
                (by omega))
              rw [hdse, bind_ok]
              have hdl : πs.eraseDups.length ≤ πs.length :=
                ((nodup_eraseDups πs).subperm fun _ hr => List.mem_eraseDups.mp hr).length_le
              refine spec_bind (first_outcomes_spec P1 (v := alloc.vec.Vec.deref ds)
                (by rw [Lemma.Proofs.deref_val]; exact hds) (fun r hr => by
                  obtain ⟨h1, -, h2⟩ := places r (List.mem_eraseDups.mp hr)
                  exact ⟨h1, h2⟩) (by omega)) ?_
              rintro ⟨r3, heap2⟩ ⟨hK2, herr2, hok2⟩
              dsimp only at hK2 herr2 hok2
              simp only [Std.uncurry_apply_pair]
              cases r3 with
              | Err e' =>
                cases herr2 e' rfl
                simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
                exact ⟨hK.trans hK2, fun e'' he => by cases he; rfl, fun res hres => by cases hres⟩
              | Ok es =>
                obtain ⟨F, hF, hFp, hFw⟩ := hok2 es rfl
                have P2 := P1.mono hK2
                have Q2 := Q.mono (hK.trans hK2).1
                have hmemF : ∀ e ∈ F, e.place ∈ πs := fun e he =>
                  List.mem_eraseDups.mp (hFp ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
                have KF : KeyedFix w A gv R ⟨Φ, l⟩ F :=
                  { fix := ⟨by rw [hFp]; exact nodup_eraseDups πs,
                      fun e he => P.recs _ (places _ (hmemF e he)).1,
                      fun e he => P.goods _ (places _ (hmemF e he)).1, hFw⟩
                    given := fun e he => (places _ (hmemF e he)).1
                    absent := fun e he => (places _ (hmemF e he)).2.1
                    listIn := hρl
                    list := nt
                    looked := fun v ts h1 h2 => (looked v ts h1 h2).2.2
                    places := fun v ts h1 h2 r hr => by
                      rw [(looked v ts h1 h2).2.1] at hr
                      have : r ∈ F.map (·.place) := by rw [hFp]; exact List.mem_eraseDups.mpr hr
                      exact List.mem_map.mp this
                    room := fun v ts h1 h2 => by
                      rw [(looked v ts h1 h2).2.1]
                      have := (looked v ts h1 h2).1
                      omega }
                have Sr := keyed_searchAt F0 P2 Q2 hx KF hF (by
                  have := congrArg List.length hFp
                  simp only [List.length_map] at this
                  omega)
                simp only [QueryWorld.branch_ok', bind_ok]
                refine spec_bind (Sr.search (alloc.vec.Vec.deref es) (Lemma.Proofs.deref_val es) more hmore) ?_
                rintro ⟨res, heap3, more3⟩ hpost
                cases res with
                | Err e' =>
                  simp only [Std.uncurry_apply_pair, QueryWorld.branch_err', bind_ok,
                    QueryWorld.from_residual_err', spec_ok]
                  refine ⟨(hK.trans hK2).trans hpost.1, fun e'' he => ?_, fun res hres => by cases hres⟩
                  cases he
                  cases e' with
                  | Stop s => exact hpost.2
                  | Need q =>
                    obtain ⟨-, σ, ms, tl, -, -, hiff, -⟩ := hpost
                    obtain ⟨hσ, M, rs, o, k, hM, hs, hk, hpre⟩ :=
                      Sr.miss_step ((hiff σ).mp List.mem_cons_self)
                    exact absurd (keyed_wit_reads F0 P.recs P.goods KF hx hM hs hk
                      fun j hj r hr => (hpre j hj r hr).2) hσ
                | Ok g =>
                  obtain ⟨hK3, rfl, ⟨-, a, rs, hg, hex, hrd, -⟩, -⟩ := Sr.ok hpost
                  simp only [Std.uncurry_apply_pair, QueryWorld.branch_ok', bind_ok]
                  refine spec_bind (gathered_into_result_spec g) ?_
                  rintro res ⟨hr1, hr2⟩
                  rw [spec_ok]
                  refine ⟨(hK.trans hK2).trans hK3, fun e'' he => (by cases he), fun res' hres' => ?_⟩
                  simp only [core.result.Result.Ok.injEq] at hres'
                  subst hres'
                  exact ⟨rfl, a, rs, by rw [hr1]; exact hg.1, by rw [hr2]; exact hg.2.1.1,
                    hg.2.1.2.1, keyed_wit_exact F0 P.recs P.goods KF hx hex,
                    fun _ ρ => (hrd ρ).trans (keyed_wit_read F0 P.recs P.goods KF hx ρ),
                    fun h => absurd h nt⟩

end Lemma.Link.QueryLists
