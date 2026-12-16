module
public import Proofs.Query.RustWorldRulesReach
public import Proofs.Query.RoomLedgerNormalized
public import Proofs.Query.RoomLedgerRequestSite
public import Proofs.Query.RoomLedgerKeyed
public import Proofs.Query.RoomLedgerFold
public import Proofs.Query.RoomLedgerUnitSite
public import Proofs.Query.RoomLedgerLists
public import Proofs.Query.RoomLedgerHelperSite
public import Proofs.Query.RoomLedgerSizeSites
public import Proofs.Query.RoomLedgerEntryUniv
public import Proofs.Query.RoomLedgerRegionPlaces

/-! Lift the single-run cell charges of the entry to the planner's Hq0.
The weights come from the distinct stops at the actual frame of each site. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren
  Lemma.Ir.FrameHold Lemma.Ir.BoundProof Lemma.Ir.OutcomeChain
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
  Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS Lemma.Link.RoomCount.MustSplit
  Lemma.Link.QueryWorld Lemma.Link.QueryMust Lemma.Link.RoomLedger

variable {w : World} {A : Annotations} {L : Limits} {c : Ctx} {es : List Entry} {e : Entry}
  {Ask : List Key → Place → Prop} {r : Key → Option ReqVal} {T : List Key}
  {π a : Place}

noncomputable def computedSites (w : World) (Ask : List Key → Place → Prop)
    (all : Finset Place) : Finset Place :=
  all.filter fun π => ∃ T a, Demand.Run w Ask T ∧ Ask T a ∧ Done w T a π

noncomputable def queryRuns (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) := computedSites (c.widening A L) (QAsk c A L e) (QD hS hT he)

noncomputable def mustRuns (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) := computedSites (c.accepting A L) (MAsk c A L e) (MD hS hT he)

theorem computed_checks (E : Demand.Env w A L) {C : FrameHold.Check} (K : Keeps w A C)
    (pos : ReqPos r) (req : ∀ k v, w.ctx.req k = some v → r k = some v)
    {entry : Place} (good : GoodP w A entry)
    (path : FramesSitedProof.HoldF (KC w A r) entry.frame) (keys : HoldF C entry.frame)
    (start : ∀ {t p}, Ask t p → AskedM w t entry p)
    (met : ∀ t, Demand.Run w Ask t → GoodMet w t)
    {all : Finset Place} (mem : π ∈ computedSites w Ask all) :
    GoodP w A π ∧ HoldF C π.frame := by
  obtain ⟨_,T,p,run,ask,done⟩ := Finset.mem_filter.mp mem
  have checks := fun t (rt : Demand.Run w Ask t) (paths : ∀ k ∈ t, PathOK w A r k)
    p (ask : Ask t p) => asked_checks E K pos req (met t rt) paths good path keys (start ask)
  have paths := run_paths E pos req met
    (fun t rt ps p a => ⟨(checks t rt ps p a).1,(checks t rt ps p a).2.1⟩) run
  have table := fun k hk => (paths k hk).1
  obtain ⟨kc,gp,kp⟩ := checks T run table p ask
  exact loop_keys E K (met T run) (firstMet_choice E (goodMet_roots (met T run))) pos table
    done.choose_spec.1 gp kp kc

theorem queryRuns_frame (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (mem : π ∈ queryRuns hS hT he) :
    GoodP (c.widening A L) A π ∧ HoldF (CW (c.widening A L) A) π.frame := by
  have E := env_widening hS
  exact computed_checks E (keeps_cw E E.openKey (req_noZero hS)) hS.intake.2.1 (fun _ _ h => h)
    (answer_good_widening hS _ hT e he) (entry_kc_widening hS hT he) (entry_cw_widening hS hT he)
    (fun ask => ⟨e.place,.entry,ask⟩) (fun _ rt => (run_query hS hT he rt).1) mem

theorem mustRuns_frame (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (mem : π ∈ mustRuns hS hT he) :
    GoodP (c.accepting A L) A π ∧ ForceFrame c A L es π.frame := by
  have E := env_accepting hS
  obtain ⟨good,held⟩ := entry_budget_frame (π := e.place) hS hT ⟨e,he,rfl⟩
  have met := fun t (rt : MRun c A L e t) => (run_must hS hT he rt).1
  have frame := computed_checks E
    (keeps_cwm E E.openKey (fun _ => rfl) (w' := c.widening A L) (req_noZero hS))
    hS.intake.2.1 (fun _ _ h => nomatch h) good (entry_kc_accepting hS hT he) held.made
    (fun a => a) met mem
  exact ⟨frame.1,(computed_checks E (entry_keeps_selected hS hT) hS.intake.2.1
    (fun _ _ h => nomatch h) good (entry_kc_accepting hS hT he) held.selected
    (fun a => a) met mem).2,frame.2⟩

/-- Both modes read pinned values at the same lifts that pay the site. -/
noncomputable def queryLengths (c : Ctx) (A : Annotations) (L : Limits) : Memo :=
  fun p => tMemo (c.widening A L) A (liftP p)

noncomputable def mustLengths (c : Ctx) (A : Annotations) (L : Limits) : Memo :=
  fun p => MtM c A L (liftPM (c.accepting A L) p)

theorem query_helpers (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) :
    let w := c.widening A L
    let M := queryLengths c A L
    RunLedgerS w (QRun c A L e) (QAsk c A L e)
      (givenCharge w M) (elementCharge M) (keyCharge w) (nd w) endCharge (findCharge M) := by
  intro w M
  constructor
  intro t a p rt ha hd _ _
  have mem : p ∈ queryRuns hS hT he := Finset.mem_filter.mpr
    ⟨(askOk_query' hS hT he).inD t p rt (.inr ⟨a,ha,hd⟩),t,a,rt,ha,hd⟩
  obtain ⟨good,cw⟩ := queryRuns_frame hS hT he mem
  have legit := legit_of_lp (lp_of_cw cw)
  have F := famW_widening hS
  have src : LiftSrc w p.frame := ⟨legit,zeroCh_of_legit (fun q g => (F.fix q g).mpr) good.inv.2 legit⟩
  exact producer_helpers F (QueryFinite.finW_branch hS) (Record.rowsPinned_widening hS) good
    (fun _ _ => tMemo_pinned (chWorld_widening hS) src)

theorem must_helpers (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) :
    let w := c.accepting A L
    let M := mustLengths c A L
    RunLedgerS w (MRun c A L e) (MAsk c A L e)
      (givenCharge w M) (elementCharge M) (keyCharge w) (nd w) endCharge (findCharge M) := by
  intro w M
  constructor
  intro t a p rt ha hd _ _
  have mem : p ∈ mustRuns hS hT he := Finset.mem_filter.mpr
    ⟨(askOk_must' hS hT he).inD t p rt (.inr ⟨a,ha,hd⟩),t,a,rt,ha,hd⟩
  obtain ⟨good,force⟩ := mustRuns_frame hS hT he mem
  have src : SrcM c A L p.frame := ⟨lpm_of_cwm force.made,goodP_frame good⟩
  exact producer_helpers (famW_accepting hS) (QueryFinite.finW_branchA hS) Record.rowsPinned_accepting
    good (fun _ _ => mtM_pinA hS src)

/-- A single numerical inequality at one original place and its lifted frame.
The instance set determines which occurrences can pay. No other site's
producer cost enters the inequality. The guard selects precisely choose.
The other constructors are charged directly in the two run sums. -/
structure EntryCharges (w : World) (A : Annotations) (N : Nat) (M Mt : Memo)
    (I : Nat → Finset Instance) (lf : Place → Place) (s : Finset Place)
    (families : Nat) (step : Place → Nat) : Prop where
  site : let P := w.ctx.prog
    ∀ p ∈ s, ¬ Junction p.expr → (¬ ∃ l e, AbsStep.EwX p.expr l e) → ¬ QueryAStep.KeyRule p.expr →
    ¬ AbsStep.Folded p.expr → ¬ ListRule p.expr → ¬ Immediate p.expr →
    ¬ Fam.nameBinder p.expr → ¬ p.expr.IsGiven → ¬ Fam.project p.expr →
    ¬ QueryAStep.ListPair p.expr → ¬ Fam.unit p.expr →
    ∀ d D, P.definitions[d]? = some D → ∀ ro ∈ D.rootsOf A d,
    ∀ x ∈ (rootNodes M (I d) (P.framesOf A N d) ro).zip (rootOccs P A N d ro),
    ∀ Φ ∈ x.1.2.2.2.2, lf p = ⟨Φ,x.1.1⟩ →
      families * step p ≤ Cm * siteCells P A N Mt x.2 p.frame Φ -
        families * helperAllowance P A N Mt x.2 p.frame Φ

/-- A junction scans its operands once. The fixed three-cell body charge
is its only additional cost. The ordinary read and shared terms suffice. -/
theorem junction_cells {Cr Cost Ck Db Kg Kel Dk Dm De Df : Place → Nat}
    (P : Program) (A : Annotations) (N : Nat) (Mt : Memo) (o : Occ) (Φ : Frame)
    {families : Nat} (count : families ≤ Cm) (scan : Junction π.expr) (form : π.expr = o.e) :
    families * entryDr w Cr Cost Ck Db Kg Kel Dk Dm De Df π ≤
      Cm * siteCells P A N Mt o π.frame Φ := by
  apply Nat.mul_le_mul count
  apply LE.le.trans _ (Nat.le_add_right (frameCells P A N Mt o Φ) _)
  obtain ⟨Ψ,x⟩ := π
  change x = o.e at form
  change Junction x at scan
  obtain ⟨xs,rfl | rfl⟩ := scan
  all_goals
    have read := Nat.le_mul_of_pos_left xs.length
      (show 0 < 3 * (5 + o.W.ops.length) by omega)
    simp [entryDr,computeDr,QueryAStep.drAS,helperCost,Junction,rgCost,RgPush,
      frameCells,← form,appParts,Λ,rd0,rd,rd1,Expr.parts,cKey]
    omega

/-- Each history uses its own canonical places and the instances they generate. -/
noncomputable def ordinaryAt (kind : RunKind) (w : World) (A : Annotations) (entry : Place)
    (all : Finset Place) (t : List Key) : Finset Place :=
  (all.filter fun p => ¬ p.expr.IsSizeOf).filter fun p =>
    p ∈ KCanon kind w (firstMet w t) entry (ChargeableRecord w A)

def queryCharges (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (step : Place → Nat) : Prop :=
  let w := c.widening A L
  ∀ t, QRun c A L e t →
    let s := ordinaryAt .query w A e.place (queryRuns hS hT he) t
    EntryCharges w A L.rows (gMemo w A) (tMemo w A) (instS w A s) liftP s 1 step

def mustCharges (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (step : Place → Nat) : Prop :=
  let w := c.accepting A L
  let u := c.widening A L
  ∀ t, MRun c A L e t → ∀ b : Bool,
    let s := ordinaryAt .must w A e.place (mustRuns hS hT he) t
    EntryCharges w A L.rows (MfM c A L) (MtM c A L) (instSMb w u A b s) (liftPM w)
      (s.filter fun p => decide (Fam0 w u A p.frame.instance) = b) 2 step

/-- All sizes on this history fit the existing size term, including both
families of accepting instances. -/
theorem size_charges_at (limited : Bool) (M : Memo) (E : Demand.Env w A L) (s : Finset Place)
    (good : ∀ p ∈ s, GoodP w A p)
    (count : (s.filter fun p => p.expr.IsSizeOf).card ≤ 2 * sized w.ctx.prog (w.ctx.prog.framesOf A L.rows))
    (Cr Cost Ck Db Kg Kel Dk Dm De Df : Place → Nat) :
    (∑ p ∈ s.filter (fun p => p.expr.IsSizeOf),
      readDr w limited M (entryDr w Cr Cost Ck Db Kg Kel Dk Dm De Df) p) ≤
      Cm * sized w.ctx.prog (w.ctx.prog.framesOf A L.rows) * cellsSize w.ctx.prog A L.rows := by
  refine LE.le.trans (Finset.sum_le_card_nsmul _ _ 55 ?_) ?_
  · intro p h
    obtain ⟨mem,size⟩ := Finset.mem_filter.mp h
    rw [readDr_ordinary _ _ _ _ (p := p) (by
      obtain ⟨m,u,form⟩ := RKA.sizeOf_of size
      rw [form]
      exact id)]
    exact entryDr_size E (good p mem) size
  · rw [smul_eq_mul,cellsSize_eq]
    unfold Cm
    omega

theorem size_charges (E : Demand.Env w A L) (s : Finset Place)
    (good : ∀ p ∈ s, GoodP w A p)
    (count : (s.filter fun p => p.expr.IsSizeOf).card ≤ 2 * sized w.ctx.prog (w.ctx.prog.framesOf A L.rows))
    (Cr Cost Ck Db Kg Kel Dk Dm De Df : Place → Nat) :
    (∑ p ∈ s.filter (fun p => p.expr.IsSizeOf), entryDr w Cr Cost Ck Db Kg Kel Dk Dm De Df p) ≤
      Cm * sized w.ctx.prog (w.ctx.prog.framesOf A L.rows) * cellsSize w.ctx.prog A L.rows :=
  size_charges_at false (fun _ => none) E s good count Cr Cost Ck Db Kg Kel Dk Dm De Df

/-- A prefix reserved on an earlier table remains a prefix of a
canonical ordinary site at every compatible extension. -/
theorem reserved_norm {N : Nat} {kind : RunKind} {entry : Place} {G : List Key → Prop}
    (all : Finset Place) (T : List Key)
    (cap : ∀ t, G t → (normObjs (ordinaryAt kind w A entry all t)).card ≤
      Cm * ((occs w.ctx.prog A N).map pathShare).sum) :
    (normObjs (all.filter (RunReserved kind w entry G (ChargeableRecord w A) T))).card ≤
      Cm * ((occs w.ctx.prog A N).map pathShare).sum := by
  obtain ⟨paid,sub,bound⟩ := prefix_charge (G := G)
    (cost := fun t x => x ∈ normObjs (ordinaryAt kind w A entry all t))
    (fun t run => ⟨_,fun _ h => h,cap t run⟩) T
  refine (Finset.card_le_card ?_).trans bound
  intro o h
  obtain ⟨p,hp,key⟩ := Finset.mem_biUnion.mp h
  obtain ⟨mem,given⟩ := Finset.mem_filter.mp hp
  obtain ⟨inside,t,pre,run,pay⟩ := Finset.mem_filter.mp mem
  have ordinary : ¬ p.expr.IsSizeOf := by
    cases e : p.expr <;> simp [e,Expr.IsGiven,Expr.IsSizeOf] at given ⊢
  exact sub o ⟨t,pre,run,fun u ext ok => Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨inside,ordinary⟩,pay u ext ok⟩,given⟩,key⟩⟩

/-- Charge the ordinary and synthetic portions of Hq0 separately. -/
noncomputable def chargedRuns (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) :=
  Cm * (((occs P A N).map fun o => o.runs P A N * o.cells P A N false).sum +
    sized P (P.framesOf A N) * (runsSize P A N * cellsSize P A N))

theorem entry_runs_at [policy : ReadPolicy w.ctx.prog] {N : Nat} {Dr : Place → Nat} {kind : RunKind} {entry : Place}
    {G : List Key → Prop} (all : Finset Place) (T : List Key)
    (sizes : (∑ p ∈ (all.filter (RunReserved kind w entry G (ChargeableRecord w A) T)).filter
      (fun p => p.expr.IsSizeOf), Dr p) ≤
      Cm * sized w.ctx.prog (w.ctx.prog.framesOf A N) * cellsSize w.ctx.prog A N)
    (ordinary : ∀ t, G t →
      (∑ p ∈ ordinaryAt kind w A entry all t, retryMult w p * Dr p) ≤
        Cm * ((occs w.ctx.prog A N).map (runShare w.ctx.prog A N)).sum ∧
      (normObjs (ordinaryAt kind w A entry all t)).card ≤
        Cm * ((occs w.ctx.prog A N).map pathShare).sum) :
    (∑ p ∈ all.filter (RunReserved kind w entry G (ChargeableRecord w A) T),
      retryMult w p * Dr p) +
      (normObjs (all.filter (RunReserved kind w entry G (ChargeableRecord w A) T))).card ≤ chargedRuns w.ctx.prog A N := by
  let P := w.ctx.prog
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun π => π.expr.IsSizeOf), Nat.add_comm _ (∑ _ ∈ _, _), Nat.add_right_comm,
    chargedRuns, Nat.mul_add]
  apply Nat.add_le_add
  · rw [Finset.filter_filter, Finset.filter_congr (s := all)
      (fun _ _ => and_comm), ← Finset.filter_filter]
    apply LE.le.trans _ (Nat.mul_le_mul_left _ (shares_le P A N _))
    rw [Nat.mul_add]
    exact Nat.add_le_add (reserved_sum _ _ (fun t r => (ordinary t r).1) T)
      (reserved_norm all T (fun t r => (ordinary t r).2))
  · apply LE.le.trans _ (le_of_eq (show runsSize P A N * (Cm * sized P (P.framesOf A N) *
        cellsSize P A N) = Cm * (sized P (P.framesOf A N) * (runsSize P A N * cellsSize P A N))
        by ac_rfl))
    apply LE.le.trans _ (Nat.mul_le_mul_left _ sizes)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    rintro ⟨Φ,x⟩ mem
    obtain ⟨m,u,form⟩ := RKA.sizeOf_of (Finset.mem_filter.mp mem).2
    change x = .sizeOf m u at form
    subst x
    exact Nat.mul_le_mul_right _ (retry_size w A N)

theorem entry_runs_le {N : Nat} {Dr : Place → Nat} {kind : RunKind} {entry : Place}
    {G : List Key → Prop} (all : Finset Place) (T : List Key)
    (sizes : (∑ p ∈ (all.filter (RunReserved kind w entry G (ChargeableRecord w A) T)).filter
      (fun p => p.expr.IsSizeOf), Dr p) ≤
      Cm * sized w.ctx.prog (w.ctx.prog.framesOf A N) * cellsSize w.ctx.prog A N)
    (ordinary : ∀ t, G t →
      (∑ p ∈ ordinaryAt kind w A entry all t, retryMult w p * Dr p) ≤
        Cm * ((occs w.ctx.prog A N).map (runShare w.ctx.prog A N)).sum ∧
      (normObjs (ordinaryAt kind w A entry all t)).card ≤
        Cm * ((occs w.ctx.prog A N).map pathShare).sum) :
    (∑ p ∈ all.filter (RunReserved kind w entry G (ChargeableRecord w A) T),
      retryMult w p * Dr p) +
      (normObjs (all.filter (RunReserved kind w entry G (ChargeableRecord w A) T))).card ≤ Hq0 w.ctx.prog A N :=
  entry_runs_at all T sizes ordinary

theorem query_runs_at (chunks : Option Nat)
    (coverage : ReadCoverage (c.widening A L) ⟨chunks⟩)
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {Cr Cost : Place → Nat}
    (charges : queryCharges hS hT he
      (QueryAStep.drAS (c.widening A L) (foldCr (listCr (immediateCr (nameBinderCr (givenCr (c.widening A L) (projectCr (pairCr (unitCr Cr))))))))
        (foldCost (listCost (c.widening A L) (immediateCost (nameBinderCost (givenCost (projectCost (pairCost (c.widening A L) (unitCost Cost))))))))
        (QueryAStep.dxOf (c.widening A L) (foldCr (listCr (immediateCr (nameBinderCr (givenCr (c.widening A L) (projectCr (pairCr (unitCr Cr))))))))
          (foldCost (listCost (c.widening A L) (immediateCost (nameBinderCost (givenCost (projectCost (pairCost (c.widening A L) (unitCost Cost))))))))
          (QueryAStep.ewDb (c.widening A L)))
        (QueryAStep.keyedCost (c.widening A L))))
    (T : List Key) :
    let w := c.widening A L
    (∑ p ∈ (queryRuns hS hT he).filter
      (RunReserved .query w e.place (QRun c A L e) (ChargeableRecord w A) T),
      retryMult w p * readDr w chunks.isSome (queryLengths c A L)
        (producerDr w (queryLengths c A L) (foldCr (listCr (immediateCr (nameBinderCr (givenCr w (projectCr (pairCr (unitCr Cr))))))))
        (foldCost (listCost w (immediateCost (nameBinderCost (givenCost (projectCost (pairCost w (unitCost Cost))))))))
        (QueryAStep.keyedCost w) (QueryAStep.ewDb w)) p) +
      (normObjs ((queryRuns hS hT he).filter
        (RunReserved .query w e.place (QRun c A L e) (ChargeableRecord w A) T))).card ≤ @chargedRuns c.prog ⟨chunks⟩ A L.rows := by
  let w := c.widening A L
  let all := queryRuns hS hT he
  refine entry_runs_at (w := w) (policy := ⟨chunks⟩) (kind := .query) (entry := e.place) (G := QRun c A L e)
    all T (size_charges_at chunks.isSome (queryLengths c A L) (env_widening hS) _ (fun _ h => (queryRuns_frame hS hT he
      (Finset.mem_filter.mp h).1).1) ((query_size_sites hS hT he T all).trans
        (Nat.le_mul_of_pos_left _ (by decide))) ..) ?_
  intro t run
  let s := ordinaryAt .query w A e.place all t
  have canon := fun p (h : p ∈ s) => (Finset.mem_filter.mp h).2
  have mem := fun p (h : p ∈ s) => Finset.mem_filter.mp (Finset.mem_filter.mp h).1
  have choice := (run_query hS hT he run).2.1
  have rep := fun p a (h : ChargeableRecord w A p a) => h.1
  obtain ⟨inj,frames,_,cover⟩ := lift_widening hS hT he choice rep s canon
  have held := fun p h => (queryRuns_frame hS hT he (mem p h).1).2
  have W := chWorld_widening hS
  have totals := totG_world W hS (instS w A s) (instS_defn s)
    (fun _ _ hd _ _ ht => instS_supp hS held hd ht)
    (fun d l => instS_args W hS.planned.haccepted.hshaped L.rows held d l)
    (within_widening hS hT he choice rep s canon)
  constructor
  case right =>
    apply LE.le.trans _ (Nat.le_mul_of_pos_left _ (show 0 < Cm by decide))
    exact normObjs_le c.prog A L.rows (gMemo w A) (instS w A s) (gMk w)
      (fun p h => instS_self h) (query_origin hS held)
      (fun d D hd ro hr x node => (close_frame_budgets hS hT he choice rep canon hd hr node).1)
  rw [← Nat.one_mul (∑ p ∈ s, _)]
  refine @ordinary_family_le c ⟨chunks⟩ A L hS w (gMemo w A) (tMemo w A) (instS w A s) liftP s 1 _ inj ?_
    (fun d D hd => totals_sumG totals 0 (fun d D h _ => frames d D h) d D hd (Nat.zero_le _)) ?_
  · intro p h
    rcases cover p h with root | size
    · exact root
    obtain ⟨m,u,eq⟩ := sizeOfPlaces_expr size
    change p.expr = .sizeOf m u at eq
    exact ((mem p h).2 (by rw [eq]; trivial)).elim
  intro d D defn ro root x node
  obtain ⟨card,marked,_⟩ := close_frame_budgets hS hT he choice rep canon defn root node
  refine ⟨card,marked,?_⟩
  intro Φ frame π inside lift
  have pos := forall₂_mem_zip (CntS.rootNodes_pos (famW_widening hS) L.rows
    (hN_of_reqRowsIn hS.intake.2.2) le_rfl false (gMemo w A) liftOK_liftF defn root
    (instS_defn (w := w) (A := A) s d) (c.prog.framesOf A L.rows d) (c.prog.framesOf A L.rows d))
    x node
  obtain ⟨good,cw⟩ := queryRuns_frame hS hT he (mem π inside).1
  have lifted : liftF π.frame = Φ := congrArg Place.frame lift
  have site := pos.2.2 Φ frame π.frame lifted good.inv.2 (legitA_of_cw cw) (goodP_instTyW good)
  have form : π.expr = x.2.e := (congrArg Place.expr lift).trans pos.1
  obtain ⟨_,_,_,rt,ask,done⟩ := Finset.mem_filter.mp (mem π inside).1
  have reach := reached_qAsk hS hT he rt ask done
  have outputs := cntOK_pos (famW_widening hS) L.rows (hN_of_reqRowsIn hS.intake.2.2) pos frame lifted
    (congrArg Place.expr lift) good (legitA_of_cw cw) (mem π inside).2
  have bound := retry_query_occ hS site good.inv.2 cw
  rw [← form] at bound
  have defs : x.2.W.d = π.frame.instance.definition ∧ (Concrete π.frame → x.2.C.d = π.frame.instance.definition) := by
    obtain ⟨_,_,_,_,_,_,wide,conc⟩ := site
    exact ⟨(wide x.2.a).d,fun h => (conc h x.2.a).d⟩
  refine ⟨fun z => lifted ▸ hasFirst_query z,
    readSite (M := tMemo w A) (families := 1) ⟨chunks⟩ coverage (famW_widening hS) reach liftF lifted (by decide)
      form defs outputs ⟨bound,?_⟩⟩
  by_cases scan : Junction π.expr
  · exact junction_cells _ _ _ _ _ _ (by decide) scan form
  obtain ⟨ends,counts⟩ := query_helper_counts hS site form good cw
  have legit := legit_of_lp (lp_of_cw cw)
  have F := famW_widening hS
  have src : LiftSrc w π.frame :=
    ⟨legit,zeroCh_of_legit (fun q g => (F.fix q g).mpr) good.inv.2 legit⟩
  have pin : PinAt w A (tMemo w A) π.frame Φ :=
    lifted ▸ (show PinAt w A (tMemo w A) π.frame (liftF π.frame) from
      fun _ _ => tMemo_pinned (chWorld_widening hS) src)
  by_cases key : QueryAStep.KeyRule π.expr
  · exact keyed_site F good pin (lf := liftF) lifted (by decide) form (mem π inside).2 scan counts key
  refine producer_site (lf := liftF) lifted (by decide) form (mem π inside).2 scan counts.2 ?_
  by_cases ew : ∃ l e, AbsStep.EwX π.expr l e
  · obtain ⟨l,e,hx⟩ := ew
    exact ew_site F good pin (by decide) form hx
  by_cases fold : AbsStep.Folded π.expr
  · exact fold_site (env_widening hS) good (by decide) form (mem π inside).2 fold
  by_cases unit : Fam.unit π.expr
  · exact unit_site F reach (by decide) form unit (query_unit_counts hS site form good cw)
  by_cases pair : QueryAStep.ListPair π.expr
  · exact pair_site reach pin (by decide) form pair
  by_cases project : Fam.project π.expr
  · exact project_site F reach (by decide) form project (query_project_counts hS site form good cw)
  by_cases given : π.expr.IsGiven
  · exact given_site F reach (by decide) form given defs outputs
  by_cases nb : Fam.nameBinder π.expr
  · exact nameBinder_site F reach (by decide) form nb outputs
  by_cases imm : Immediate π.expr
  · have depth := node_depth c.prog A L.rows d (gMemo w A) (instS w A s d) ro x node Φ frame
    rw [← lifted,liftF_depth] at depth
    exact immediate_site reach pin (by decide) form depth imm
  by_cases rule : ListRule π.expr
  · exact list_site F reach pin (by decide) form (QueryLists.rrOne_le_room hS.planned.hroom
      (mem_occW defn (List.mem_map_of_mem root) (List.of_mem_zip node).2)) ends rule
  exact (charges t run).site π inside scan ew key fold rule imm nb given project pair unit d D defn ro root x node Φ frame lift

theorem query_runs_le (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {Cr Cost : Place → Nat}
    (charges : queryCharges hS hT he
      (QueryAStep.drAS (c.widening A L) (foldCr (listCr (immediateCr (nameBinderCr (givenCr (c.widening A L) (projectCr (pairCr (unitCr Cr))))))))
        (foldCost (listCost (c.widening A L) (immediateCost (nameBinderCost (givenCost (projectCost (pairCost (c.widening A L) (unitCost Cost))))))))
        (QueryAStep.dxOf (c.widening A L) (foldCr (listCr (immediateCr (nameBinderCr (givenCr (c.widening A L) (projectCr (pairCr (unitCr Cr))))))))
          (foldCost (listCost (c.widening A L) (immediateCost (nameBinderCost (givenCost (projectCost (pairCost (c.widening A L) (unitCost Cost))))))))
          (QueryAStep.ewDb (c.widening A L)))
        (QueryAStep.keyedCost (c.widening A L))))
    (T : List Key) :
    let w := c.widening A L
    (∑ p ∈ (queryRuns hS hT he).filter
      (RunReserved .query w e.place (QRun c A L e) (ChargeableRecord w A) T),
      retryMult w p * producerDr w (queryLengths c A L) (foldCr (listCr (immediateCr (nameBinderCr (givenCr w (projectCr (pairCr (unitCr Cr))))))))
        (foldCost (listCost w (immediateCost (nameBinderCost (givenCost (projectCost (pairCost w (unitCost Cost))))))))
        (QueryAStep.keyedCost w) (QueryAStep.ewDb w) p) +
      (normObjs ((queryRuns hS hT he).filter
        (RunReserved .query w e.place (QRun c A L e) (ChargeableRecord w A) T))).card ≤ Hq0 c.prog A L.rows :=
  query_runs_at none ⟨fun _ h => by cases h⟩ hS hT he charges T

theorem must_runs_at (chunks : Option Nat)
    (coverage : ReadCoverage (c.accepting A L) ⟨chunks⟩)
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {Cr Cost : Place → Nat}
    (charges : mustCharges hS hT he
      (QueryAStep.drAS (c.accepting A L) (foldCr (listCr (immediateCr (nameBinderCr (givenCr (c.accepting A L) (projectCr (pairCr (unitCr Cr))))))))
        (foldCost (listCost (c.accepting A L) (immediateCost (nameBinderCost (givenCost (projectCost (pairCost (c.accepting A L) (unitCost Cost))))))))
        (QueryAStep.dxOf (c.accepting A L) (foldCr (listCr (immediateCr (nameBinderCr (givenCr (c.accepting A L) (projectCr (pairCr (unitCr Cr))))))))
          (foldCost (listCost (c.accepting A L) (immediateCost (nameBinderCost (givenCost (projectCost (pairCost (c.accepting A L) (unitCost Cost))))))))
          (QueryAStep.ewDb (c.accepting A L)))
        (QueryAStep.keyedCost (c.accepting A L))))
    (T : List Key) :
    let w := c.accepting A L
    (∑ p ∈ (mustRuns hS hT he).filter
      (RunReserved .must w e.place (MRun c A L e) (ChargeableRecord w A) T),
      retryMult w p * readDr w chunks.isSome (mustLengths c A L)
        (producerDr w (mustLengths c A L) (foldCr (listCr (immediateCr (nameBinderCr (givenCr w (projectCr (pairCr (unitCr Cr))))))))
        (foldCost (listCost w (immediateCost (nameBinderCost (givenCost (projectCost (pairCost w (unitCost Cost))))))))
        (QueryAStep.keyedCost w) (QueryAStep.ewDb w)) p) +
      (normObjs ((mustRuns hS hT he).filter
        (RunReserved .must w e.place (MRun c A L e) (ChargeableRecord w A) T))).card ≤ @chargedRuns c.prog ⟨chunks⟩ A L.rows := by
  let w := c.accepting A L
  let u := c.widening A L
  let all := mustRuns hS hT he
  refine entry_runs_at (w := w) (policy := ⟨chunks⟩) (kind := .must) (entry := e.place) (G := MRun c A L e)
    all T (size_charges_at chunks.isSome (mustLengths c A L) (env_accepting hS) _ (fun _ h => (mustRuns_frame hS hT he
      (Finset.mem_filter.mp h).1).1) (must_size_sites hS hT he T all) ..) ?_
  intro t run
  let s := ordinaryAt .must w A e.place all t
  let family := fun p : Place => decide (Fam0 w u A p.frame.instance)
  let cost := fun p => retryMult w p *
    readDr w chunks.isSome (mustLengths c A L)
        (producerDr w (mustLengths c A L) (foldCr (listCr (immediateCr (nameBinderCr (givenCr w (projectCr (pairCr (unitCr Cr))))))))
      (foldCost (listCost w (immediateCost (nameBinderCost (givenCost (projectCost (pairCost w (unitCost Cost))))))))
      (QueryAStep.keyedCost w) (QueryAStep.ewDb w)) p
  have canon := fun p (h : p ∈ s) => (Finset.mem_filter.mp h).2
  have mem := fun p (h : p ∈ s) => Finset.mem_filter.mp (Finset.mem_filter.mp h).1
  have choice := (run_must hS hT he run).2.1
  have checks := fun p h => mustRuns_frame hS hT he (mem p h).1
  have made := fun p h => (checks p h).2.made
  have held := fun p h => And.intro (checks p h).1 (made p h)
  have zero := fun p h => SrcM.zeroCh hS ⟨lpm_of_cwm (made p h),goodP_frame (checks p h).1⟩
  have inj : Set.InjOn (liftPM w) (↑s : Set Place) := by
    intro p hp q hq eq
    obtain ⟨fr,ex⟩ := Place.mk.inj eq
    exact (Place.mk.injEq ..).mpr ⟨liftFM_inj (zero p hp) (zero q hq) fr,ex⟩
  have paid (b : Bool) : 2 * (∑ p ∈ s.filter (fun p => family p = b), cost p) ≤
      Cm * ((occs c.prog A L.rows).map (@runShare c.prog ⟨chunks⟩ A L.rows)).sum ∧
      (normObjs (s.filter fun p => family p = b)).card ≤
        ((occs c.prog A L.rows).map pathShare).sum := by
    let I := instSMb w u A b s
    let sb := s.filter fun p => family p = b
    have rows := fun d => rowsSMb_card hS rfl choice made b d (rowsSM_rep0 choice s canon d)
    obtain ⟨frames,nodes⟩ := instSMb_count hS held b rows
    constructor
    case right =>
      refine normObjs_le c.prog A L.rows (MfM c A L) I (gMkM c A L) ?_ (must_origin hS made b) ?_
      · intro p h
        obtain ⟨inside,bf⟩ := Finset.mem_filter.mp h
        have inst := instSMb_self (w := w) (w' := u) (A := A) inside
        change p.frame.instance ∈ instSMb w u A (family p) s _ at inst
        rwa [bf] at inst
      · intro d D defn ro root x node
        have occ := rootNodes_zip_nodeOcc c.prog A L.rows (MfM c A L) (I d) d ro x node
        exact occ.2.1 ▸ nodes d D defn ro root x.1 (List.of_mem_zip node).1
    have typed := fun d i (hi : i ∈ I d) =>
      instSM_instTyW (w' := u) (fun p h => (checks p h).1) d i (instSMb_sub hi)
    have totals := totG_must hS I (instSMb_defn b s)
      (fun _ _ hd _ _ ht => instSM_supp hS made hd ht _ fun _ hi => instSMb_sub hi)
      (fun d l => instSMb_args hS L.rows made b d l)
      (within_must hS I (instSMb_defn b s) typed)
    refine @ordinary_family_le c ⟨chunks⟩ A L hS w (MfM c A L) (MtM c A L) I (liftPM w) sb 2
      (readDr w chunks.isSome (mustLengths c A L)
        (producerDr w (mustLengths c A L) (foldCr (listCr (immediateCr (nameBinderCr (givenCr w (projectCr (pairCr (unitCr Cr))))))))
        (foldCost (listCost w (immediateCost (nameBinderCost (givenCost (projectCost (pairCost w (unitCost Cost))))))))
        (QueryAStep.keyedCost w) (QueryAStep.ewDb w)))
      (inj.mono (Finset.filter_subset ..)) ?_
      (fun d D hd => totals_sumG totals 0 (fun d D h _ => frames d D h) d D hd (Nat.zero_le _)) ?_
    · intro p h
      obtain ⟨inside,bf⟩ := Finset.mem_filter.mp h
      have inst := instSMb_self (w := w) (w' := u) (A := A) inside
      change p.frame.instance ∈ instSMb w u A (family p) s _ at inst
      rw [bf] at inst
      rcases cover_must hS L.rows I (checks p inside).1 (lpm_of_cwm (made p inside)) inst
          with root | size
      · exact root
      obtain ⟨m,v,eq⟩ := sizeOfPlaces_expr size
      change p.expr = .sizeOf m v at eq
      exact ((mem p inside).2 (by rw [eq]; trivial)).elim
    intro d D defn ro root x node
    have occ := rootNodes_zip_nodeOcc c.prog A L.rows (MfM c A L) (I d) d ro x node
    refine ⟨occ.2.1 ▸ nodes d D defn ro root x.1 (List.of_mem_zip node).1,
      first_root hS b held rows defn root x node,?_⟩
    intro Φ frame π inside lift
    obtain ⟨good,force⟩ := checks π (Finset.mem_filter.mp inside).1
    have pos := fun mode => receiverSites hS hT mode defn root (instSMb_defn b s d)
      (typed d) (c.prog.framesOf A L.rows d) x node
    have lifted : liftFM w π.frame = Φ := congrArg Place.frame lift
    have form : π.expr = x.2.e := (congrArg Place.expr lift).trans (pos false).1
    obtain ⟨_,_,_,rt,ask,done⟩ := Finset.mem_filter.mp (mem π (Finset.mem_filter.mp inside).1).1
    have reach := reached_mAsk hS hT he rt ask done
    obtain ⟨defs,outputs⟩ := nameBinder_must_counts hS hT (fun mode => (pos mode).2)
      (lifted.symm ▸ frame) form good force
    have bound := retry_must_occ hS hT (pos false).2 (lifted.symm ▸ frame) good.inv.2 force
    rw [← form] at bound
    refine ⟨fun z => lifted ▸ hasFirst_of_zero w π.frame z,
      readSite (M := MtM c A L) (families := 2) ⟨chunks⟩ coverage (famW_accepting hS) reach (liftFM w) lifted (by decide)
        form defs outputs ⟨bound,?_⟩⟩
    by_cases scan : Junction π.expr
    · exact junction_cells _ _ _ _ _ _ (by decide) scan form
    obtain ⟨ends,counts⟩ := must_helper_counts hS hT (fun mode => (pos mode).2)
      (lifted.symm ▸ frame) form good force
    have src : SrcM c A L π.frame := ⟨lpm_of_cwm force.made,goodP_frame good⟩
    have pin : PinAt w A (MtM c A L) π.frame Φ :=
      lifted ▸ (show PinAt w A (MtM c A L) π.frame (liftFM w π.frame) from
        fun _ _ => mtM_pinA hS src)
    by_cases key : QueryAStep.KeyRule π.expr
    · exact keyed_site (famW_accepting hS) good pin (lf := liftFM w) lifted (by decide) form
        (mem π (Finset.mem_filter.mp inside).1).2 scan counts key
    refine producer_site (lf := liftFM w) lifted (by decide) form
      (mem π (Finset.mem_filter.mp inside).1).2 scan counts.2 ?_
    by_cases ew : ∃ l e, AbsStep.EwX π.expr l e
    · obtain ⟨l,e,hx⟩ := ew
      exact ew_site (famW_accepting hS) good pin (by decide) form hx
    by_cases fold : AbsStep.Folded π.expr
    · exact fold_site (env_accepting hS) good (by decide) form (mem π (Finset.mem_filter.mp inside).1).2 fold
    by_cases unit : Fam.unit π.expr
    · exact unit_site (famW_accepting hS) reach (by decide) form unit
        (must_unit_counts hS hT (fun mode => (pos mode).2) (lifted.symm ▸ frame) form good force)
    by_cases pair : QueryAStep.ListPair π.expr
    · exact pair_site reach pin (by decide) form pair
    by_cases project : Fam.project π.expr
    · exact project_site (famW_accepting hS) reach (by decide) form project
        (must_project_counts hS hT (fun mode => (pos mode).2) (lifted.symm ▸ frame) form good force)
    by_cases given : π.expr.IsGiven
    · exact given_site (famW_accepting hS) reach (by decide) form given defs outputs
    by_cases nb : Fam.nameBinder π.expr
    · exact nameBinder_site (famW_accepting hS) reach (by decide) form nb outputs
    by_cases imm : Immediate π.expr
    · have depth := node_depth c.prog A L.rows d (MfM c A L) (I d) ro x node Φ frame
      rw [← lifted,liftFM_depth w] at depth
      exact immediate_site reach pin (by decide) form depth imm
    by_cases rule : ListRule π.expr
    · exact list_site (famW_accepting hS) reach pin (by decide) form (QueryLists.rrOne_le_room hS.planned.hroom
        (mem_occW defn (List.mem_map_of_mem root) (List.of_mem_zip node).2)) ends rule
    exact (charges t run b).site π inside scan ew key fold rule imm nb given project pair unit d D defn ro root x node Φ frame lift
  have split := Finset.sum_filter_add_sum_filter_not s (fun p => family p = true) cost
  simp only [Bool.not_eq_true] at split
  constructor
  case right =>
    have sub : normObjs s ⊆ normObjs (s.filter fun p => family p = true) ∪
        normObjs (s.filter fun p => family p = false) := by
      intro o ho
      obtain ⟨p,hp,key⟩ := Finset.mem_biUnion.mp ho
      obtain ⟨mem,given⟩ := Finset.mem_filter.mp hp
      cases eq : family p
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem,eq⟩,given⟩,key⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem,eq⟩,given⟩,key⟩)
    refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add (paid true).2 (paid false).2).trans ?_))
    rw [← two_mul]
    exact Nat.mul_le_mul_right _ (by decide)
  have both := Nat.add_le_add (paid true).1 (paid false).1
  rw [← Nat.mul_add,split,← two_mul] at both
  exact Nat.le_of_mul_le_mul_left both (by decide)

theorem must_runs_le (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {Cr Cost : Place → Nat}
    (charges : mustCharges hS hT he
      (QueryAStep.drAS (c.accepting A L) (foldCr (listCr (immediateCr (nameBinderCr (givenCr (c.accepting A L) (projectCr (pairCr (unitCr Cr))))))))
        (foldCost (listCost (c.accepting A L) (immediateCost (nameBinderCost (givenCost (projectCost (pairCost (c.accepting A L) (unitCost Cost))))))))
        (QueryAStep.dxOf (c.accepting A L) (foldCr (listCr (immediateCr (nameBinderCr (givenCr (c.accepting A L) (projectCr (pairCr (unitCr Cr))))))))
          (foldCost (listCost (c.accepting A L) (immediateCost (nameBinderCost (givenCost (projectCost (pairCost (c.accepting A L) (unitCost Cost))))))))
          (QueryAStep.ewDb (c.accepting A L)))
        (QueryAStep.keyedCost (c.accepting A L))))
    (T : List Key) :
    let w := c.accepting A L
    (∑ p ∈ (mustRuns hS hT he).filter
      (RunReserved .must w e.place (MRun c A L e) (ChargeableRecord w A) T),
      retryMult w p * producerDr w (mustLengths c A L) (foldCr (listCr (immediateCr (nameBinderCr (givenCr w (projectCr (pairCr (unitCr Cr))))))))
        (foldCost (listCost w (immediateCost (nameBinderCost (givenCost (projectCost (pairCost w (unitCost Cost))))))))
        (QueryAStep.keyedCost w) (QueryAStep.ewDb w) p) +
      (normObjs ((mustRuns hS hT he).filter
        (RunReserved .must w e.place (MRun c A L e) (ChargeableRecord w A) T))).card ≤ Hq0 c.prog A L.rows :=
  must_runs_at none ⟨fun _ h => by cases h⟩ hS hT he charges T

end Lemma.Link.QueryTop
