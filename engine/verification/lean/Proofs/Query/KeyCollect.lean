module
public import Proofs.Query.KeyOutcomes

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
theorem collect_with_storage {M : Type} {rows : eval.cells.RowBuffer M}
    {frames : eval.cells.FrameBuffer M} {slots : plan.typing.Slot M eval.outcome.Place}
    {ids : eval.table.IndexBuffer M} {reps : plan.typing.Slot M eval.query.table.Rep}
    {live : M → Prop} {denied : M → eval.storage.Stop → Prop} {state : M}
    (F : FamWorld w A) (P : RepsAt w A look heap gv R)
    (Q : PlaceAt w A look.ctx.program.exprs.nodes.val heap place ⟨Φ, x⟩)
    (hx : x = .unique l ∨ x = .index l) (hρl : (⟨Φ, l⟩ : Place) ∈ gv)
    (hcap : heap.cells.val.length ≤ heapRoom) {s : Slice Usize}
    (hs : List.Forall₂ (fun (i : Usize) y =>
      ValueRep look.ctx.program.exprs.nodes.val heap i.val y) s.val (repLists (R ⟨Φ, l⟩).rep))
    (hnd : (repLists (R ⟨Φ, l⟩).rep).Nodup) {b : Bool} (hb : b = true ↔ ∃ p, (R ⟨Φ, l⟩).rep = .top p)
    (cost : Nat)
    (budget : Nat) (fits : ∀ v ts (id : Usize), ⟨Φ,l⟩ ∈ gv → ¬ Late.MayBePresent w ⟨Φ,l⟩ →
      Late.MayOut w ⟨Φ,l⟩ (.val v) →
      ValueRep look.ctx.program.exprs.nodes.val heap id.val v → v.asList? = some ts → ts.length * cost ≤ budget)
    (bound : ∀ (t : Thunk), (∀ ρ ∈ t.reads, ρ ∈ gv) →
      2 + (elemVals (repOf R) t).length * w.ctx.prog.maxKey ≤ cost)
    (calls : ∀ (vI : Usize) v (ts : List Thunk) (k : Usize) t h n, ⟨Φ,l⟩ ∈ gv → ¬ Late.MayBePresent w ⟨Φ,l⟩ →
      Late.MayOut w ⟨Φ,l⟩ (.val v) →
      ValueRep look.ctx.program.exprs.nodes.val heap vI.val v → v.asList? = some ts →
      ts[k.val]? = some t → Kept look.ctx.program.exprs.nodes.val heap h →
      h.cells.val.length ≤ heap.cells.val.length + k.val * cost → n ≤ k.val * cost →
      ElementCalls rows frames slots ids reps live denied look h w.ctx gv R vI k t n)
    (start : live state) :
    eval.query.astep.lists.keys_of_lists rows frames ids slots reps heap look s
      { reads := alloc.vec.Vec.new eval.outcome.Place, any_top := b, every := true } state ⦃ r =>
      (live r.2.2.2 ∧
        eval.query.astep.lists.keys_of_lists Lemma.Link.Lists.directRows
          plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer directIds
          (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) directReps heap look s
          { reads := alloc.vec.Vec.new eval.outcome.Place, any_top := b, every := true } () =
          ok (r.1,r.2.1,r.2.2.1,()) ∧ Kept look.ctx.program.exprs.nodes.val heap r.2.1 ∧
      (∀ first, r.1 = .Err (.Need first) →
        ∃ (id : Usize) (v : Value) (ts : List Thunk), s.val = [id] ∧ ¬ Late.MayBePresent w ⟨Φ,l⟩ ∧
          Late.MayOut w ⟨Φ,l⟩ (.val v) ∧ ValueRep look.ctx.program.exprs.nodes.val heap id.val v ∧
          v.asList? = some ts ∧ r.2.1.cells.val.length ≤ heap.cells.val.length + budget) ∧
      (r.1 = .Ok () → r.2.2.1.every = true →
        r.2.1.cells.val.length ≤ heap.cells.val.length + budget ∧
        r.2.2.1.reads.val.length ≤ budget) ∧
      (∀ e, r.1 = .Err e →
        AskErr look.ctx.program.exprs.nodes.val w A gv ⟨Φ, x⟩ r.2.1 more more e) ∧
      (∀ u, r.1 = .Ok u → r.2.2.1.every = true → ∃ πs,
        List.Forall₂ (PlaceRep look.ctx.program.exprs.nodes.val r.2.1) r.2.2.1.reads.val πs ∧
        KRun w gv R ⟨Φ, l⟩ πs r.2.2.1.every r.2.2.1.any_top) ∧
      (∀ u, r.1 = .Ok u → r.2.2.1.every = false → ∃ πs,
        KRun w gv R ⟨Φ, l⟩ πs r.2.2.1.every r.2.2.1.any_top)) ∨
      ∃ reason, r.1 = .Err (.Stop reason) ∧ denied r.2.2.2 reason ⦄ := by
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
  have empty (flag : Bool) (nil : s.val = []) :
      eval.query.astep.lists.keys_of_lists Lemma.Link.Lists.directRows
          plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer directIds
          (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) directReps heap look s
          { reads := alloc.vec.Vec.new eval.outcome.Place, any_top := flag, every := true } () =
        ok (.Ok (),heap,⟨alloc.vec.Vec.new _,flag,true⟩,()) := by
    obtain ⟨_,call,rfl⟩ := spec_imp_exists (keys_of_lists_spec
      (rows := Lemma.Link.Lists.directRows)
      (frames := plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer)
      (ids := directIds) (reps := directReps)
      (slots := plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place)
      (Q := fun r => r = (.Ok (),heap,⟨alloc.vec.Vec.new _,flag,true⟩,()))
      () heap look s _ (Or.inl ⟨nil,rfl⟩))
    exact call
  by_cases hm : Late.MayBePresent w ⟨Φ, l⟩
  · -- the list place may be present: no list
    have hbt : b = true := hb.mpr (hA.top.mpr hm)
    subst hbt
    refine keys_of_lists_spec state heap look s _ (Or.inl ⟨?_, .inl ⟨start,empty _ ?_,Kept.refl hw P.env.small,by simp,by simp,
      fun e he => (by cases he), fun u _ _ => ⟨[], .nil, .topList hm rfl⟩,
      fun u _ h => (by cases h)⟩⟩)
    all_goals rw [repLists_top hA hm] at hs; exact List.forall₂_nil_right_iff.mp hs
  have hbf : b = false := by
    cases b with
    | false => rfl
    | true => exact absurd (hA.top.mp (hb.mp rfl)) hm
  subst hbf
  have hpu : ∀ o o', Late.MayOut w ⟨Φ, l⟩ o → Late.MayOut w ⟨Φ, l⟩ o' → o = o' := fun _ _ => pinned F hgl hm
  rcases pinned_lists hA hm hpu hnd with hnil | ⟨v, ts, hv1, hts, hpin, -⟩
  · -- no list
    refine keys_of_lists_spec state heap look s _ (Or.inl ⟨?_, .inl ⟨start,empty _ ?_,Kept.refl hw P.env.small,by simp,by simp,
      fun e he => (by cases he), fun u _ _ => ⟨[], .nil, .fixed hm (by simp) fun v ts h1 h2 => ?_⟩,
      fun u _ h => (by cases h)⟩⟩)
    iterate 2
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
    refine keys_of_lists_spec state heap look s _ (Or.inr ⟨vI, hs', spec_mono
      (list_with_storage look hn (pureEnvR_of P) P.reps hvI hts hcap hrun0 rfl
        (fun t ht hrd j hj =>
          keyed_inst_keys F hx Q.good hl hts ht ((mem_elemVals P.recs hrd).mp hj))
        cost (fun t _ => bound t) (fun k t h n => calls vI v ts k t h n hρl hm hl hvI hts) start) ?_⟩)
    rintro ⟨r1, heap1, run, next⟩ (⟨valid,ordinary,hK,grew,size,herr,hok⟩ | stop)
    case inr => exact .inr stop
    refine .inl ⟨valid,?_,?_⟩
    · obtain ⟨_,call,rfl⟩ := spec_imp_exists (keys_of_lists_spec
        (rows := Lemma.Link.Lists.directRows)
        (frames := plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer)
        (ids := directIds) (reps := directReps)
        (slots := plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place)
        (Q := fun r => r = (r1,heap1,run,()))
        () heap look s ⟨alloc.vec.Vec.new _,false,true⟩
        (Or.inr ⟨vI,hs',by rw [ordinary,spec_ok]⟩))
      exact call
    dsimp only at hK herr hok ⊢
    have hlt : ts.length ≤ stepRoom := asList_len_of_small P.env.small hvI hts
    refine ⟨hK,?_,?_,fun e he => ?_, fun u hu hev => ?_, fun u hu hev => ?_⟩
    · intro first missing
      have two := bound (.ready (.bool true)) (by simp [Thunk.reads])
      exact ⟨vI,v,ts,hs',hm,hl,hvI,hts,(grew (by omega)).trans
        (Nat.add_le_add_left (fits v ts vI hρl hm hl hvI hts) _)⟩
    · intro ok every
      obtain ⟨hc,hr⟩ := size ok every
      have := fits v ts vI hρl hm hl hvI hts
      exact ⟨hc.trans (Nat.add_le_add_left this _),hr.trans this⟩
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

end Lemma.Link.QueryLists
