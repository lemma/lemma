module
public import Proofs.Query.RoomLedgerCloseReadCharge
public import Proofs.Query.RoomCountCntMustSplit

/-! Unit and projection occurrences pay for original sources across finished records. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof
  Lemma.Ir.FrameHold Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS Lemma.Link.QueryWorld

theorem accepting_request_rows (c : Ctx) (A : Annotations) (L : Limits) :
    ReqRowsIn (c.accepting A L).ctx.req L.rows :=
  ⟨∅, fun _ h => (h rfl).elim, by simp⟩

open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Link.RoomCount.MustSplit in
/-- At these canonical must sources the accepting node has both positional
environments. The family of the source is independent of the selected record. -/
def mustFamilySites (c : Ctx) (A : Annotations) (L : Limits) (family : Bool) : Set Place :=
  {π | decide (Fam0 (c.accepting A L) (c.widening A L) A π.frame.instance) = family ∧
    HoldF (LegitA (c.accepting A L) A) π.frame ∧
    (family = true → ∃ x l ds ty, π.expr = .project x l ds ty)}

def mustSourceSites (c : Ctx) (A : Annotations) (L : Limits) : Set Place :=
  mustFamilySites c A L false ∪ mustFamilySites c A L true

/-- Every canonical projection whose maker chain ends in an unknown row can
use the second family reserve, even with foreign binders at the entry. -/
theorem must_zero_projection {c : Ctx} {A : Annotations} {L : Limits} {π : Place}
    (frame : HoldF (CWM (c.accepting A L) (c.widening A L) A) π.frame)
    (family : Fam0 (c.accepting A L) (c.widening A L) A π.frame.instance)
    {x l ds ty} (form : π.expr = .project x l ds ty) : π ∈ mustSourceSites c A L := by
  refine Or.inr ⟨decide_eq_true family,rooted_must_site frame ?_,fun _ => ⟨x,l,ds,ty,form⟩⟩
  obtain ⟨j,q,label,last,path⟩ := family
  obtain ⟨y,hy,-⟩ := ancLM_prefix _ _ rfl j (List.mem_of_getLast? last)
  change ∃ i, RootAt π.frame.instance.path i
  rw [hy,path]
  exact ⟨_,(rootAt_append (Nat.le_refl _)).mpr (OutcomeChain.rootAt_self q label)⟩

open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family in
theorem unit_operand_reads {w : World} [ReadPolicy w.ctx.prog]
    {A : Annotations} {N : Nat} {o : Occ} {Φ : Frame}
    {fs : List (Expr × Nat × Nat × Int)} {b : Bool} (unit : o.e = .unit fs)
    (kids : ∀ i p, o.e.parts[i]? = some p → (o.e.bodyOp? = none ∨ i = 0) →
      CntB w ⟨Φ,p⟩ (kidCnt w.ctx.prog A N b (if b then o.C else o.W) o.e o.a i)) :
    AtMost {τ | MayReadOwn w ⟨Φ,o.e⟩ τ ∧ Place.path τ ≠ Φ.instance.path}
      (rd0 w.ctx.prog A N b (if b then o.C else o.W) o.e o.a) := by
  have ng : ∀ l fb, o.e ≠ .given l fb := fun l fb h => by rw [unit] at h; cases h
  have cap := otherPath_reads (B := fun _ => 0) ng kids kids
    (fun k l Ψ op bad => by rw [unit] at bad; cases bad)
  apply cap.mono (fun _ h => h)
  simpa [unit, cElem0, cPick, cKey, Expr.picksFrom?] using
    (route_base_le w.ctx.prog A N b (if b then o.C else o.W) o.e o.a)

open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family in
theorem unit_site_reads {w : World} [ReadPolicy w.ctx.prog]
    {A : Annotations} {L : Limits} {o : Occ} {Φ : Frame}
    {fs : List (Expr × Nat × Nat × Int)} (F : FamWorld w A L)
    (req : ReqRowsIn w.ctx.req L.rows) (unit : o.e = .unit fs)
    (pos : PosOK w A o Φ) (good : GoodF w A Φ) (legit : HoldF (LegitA w A) Φ)
    (b : Bool) (concrete : b = true → Concrete Φ) :
    AtMost {τ | MayReadOwn w ⟨Φ,o.e⟩ τ ∧ Place.path τ ≠ Φ.instance.path}
      (rd0 w.ctx.prog A L.rows b (if b then o.C else o.W) o.e o.a) := by
  obtain ⟨hd,Γ,ns,os,occ,ty,wide,con⟩ := pos
  have site : Site w A Φ os o.e o.a := ⟨⟨Γ, ns, hd ▸ occ, ty⟩,good,legit⟩
  have env : EnvOK w A (if b then o.C else o.W) Φ os o.a True := by
    cases b
    · exact wide _
    · exact con (concrete rfl) _
  have ng : ∀ l fb, o.e ≠ .given l fb := fun l fb h => by rw [unit] at h; cases h
  have kids := routeKids F L.rows (hN_of_reqRowsIn req) site ng env concrete
  exact unit_operand_reads unit kids


open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family

def directAt (w : World) (safe : Place → Prop) (π : Place) (source : Place → Place → Prop := DirectSource w) : Set Place :=
  {σ | ∃ τ, source π τ ∧ safe τ ∧ σ ∈ sourceOutputs w τ}

theorem direct_site_of_kids {w : World} [policy : ReadPolicy w.ctx.prog] [ReadCoverage w policy]
    {A : Annotations} {L : Limits} {o : Occ} {Φ : Frame}
    {safe : Place → Prop} (F : FamWorld w A L) (E : Demand.Env w A L) (rows : w.rowLimit = L.rows)
    (req : ReqRowsIn w.ctx.req L.rows) {K : Check} {os : List (Nat × Nat)}
    (site : Site w A Φ os o.e o.a K) (frames : ∀ τ, safe τ → GoodP w A τ ∧ HoldF (LegitA w A) τ.frame)
    (b : Bool)
    (kids : (∀ l fb, o.e ≠ .given l fb) → ∀ i p, o.e.parts[i]? = some p →
      (o.e.bodyOp? = none ∨ i = 0) →
        CntB w ⟨Φ,p⟩ (kidCnt w.ctx.prog A L.rows b (if b then o.C else o.W) o.e o.a i)) :
    AtMost (directAt w safe ⟨Φ,o.e⟩) (directWeight w.ctx.prog A L.rows o b) := by
  classical
  by_cases unit : ∃ fs, o.e = .unit fs
  · obtain ⟨fs,eq⟩ := unit
    have cap := unit_operand_reads eq (kids (fun l fb h => by rw [eq] at h; cases h))
    let size (τ : Place) : Prop := ∃ m u, τ.expr = .sizeOf m u
    let seeds := {τ : Place | MayReadOwn w ⟨Φ,o.e⟩ τ ∧ Place.path τ ≠ Φ.instance.path ∧ size τ}
    have sizes : AtMost seeds _ := cap.mono (S := seeds) (fun _ h => ⟨h.1,h.2.1⟩) le_rfl
    have bound (τ : Place) (h : τ ∈ seeds) : AtMost (sourceOutputs w τ) 2 := by
      obtain ⟨Ψ,x⟩ := τ
      obtain ⟨m,u,rfl⟩ := h.2.2
      exact sourceOutputs_size ..
    apply (sizes.biUnion bound).mono
    · rintro σ ⟨τ,src,-,out⟩
      rw [eq] at src
      cases src with
      | size read far => exact ⟨_, ⟨eq ▸ read, far, _, _, rfl⟩, out⟩
    · simp [directWeight,eq,Nat.mul_comm]
  by_cases project : ∃ x l ds ty, o.e = .project x l ds ty
  · obtain ⟨x,l,ds,ty,eq⟩ := project
    have ng : ∀ l fb, o.e ≠ .given l fb := fun l fb h => by rw [eq] at h; cases h
    have operand := kids ng 0 x (by simp [eq,Expr.parts]) (Or.inr rfl)
    let outs (j : Instance) := {σ : Place | ∃ D m, w.ctx.prog.definitions[j.definition]? = some D ∧
      D.member l = some m ∧ safe ⟨j.frame l,m.expr⟩ ∧ σ ∈ sourceOutputs w ⟨j.frame l,m.expr⟩}
    have one (j : Instance) (hj : j ∈ InstS w ⟨Φ,x⟩) :
        AtMost (outs j) (1 + ds.sup fun d => memRF w.ctx.prog A L.rows d l) := by
      by_cases existsOut : ∃ σ, σ ∈ outs j
      · obtain ⟨σ,D,m,dd,dm,h,-⟩ := existsOut
        have goodMember := frames _ h
        obtain ⟨scope,names,atSite,frameTy⟩ := site.occ
        have decls := (project_member_rank F.hyp (eq ▸ atSite) frameTy hj).2.1
        apply AtMost.mono (sourceOutputs_member F E rows req dd dm goodMember.1 goodMember.2)
        · rintro σ ⟨D',m',dd',dm',-,out⟩
          obtain rfl := Option.some.inj (dd.symm.trans dd')
          obtain rfl := Option.some.inj (dm.symm.trans dm')
          exact out
        · exact (Finset.le_sup (f := fun d => memRF w.ctx.prog A L.rows d l) decls).trans
            (Nat.le_add_left _ _)
      · exact AtMost.none (fun σ h => existsOut ⟨σ,h⟩) _
    apply (operand.v.biUnion one).mono
    · rintro σ ⟨τ,src,h,out⟩
      rw [eq] at src
      cases src with
      | member hj dd dm => exact ⟨_,hj,_,_,dd,dm,h,out⟩
    · simp [directWeight,eq]
  · apply AtMost.none
    rintro σ ⟨τ,src,-,-⟩
    generalize h : o.e = y at src
    cases src with
    | size => exact unit ⟨_,h⟩
    | member => exact project ⟨_,_,_,_,h⟩


theorem direct_site {w : World} [policy : ReadPolicy w.ctx.prog] [ReadCoverage w policy]
    {A : Annotations} {L : Limits} {o : Occ} {Φ : Frame}
    {safe : Place → Prop} (F : FamWorld w A L) (E : Demand.Env w A L) (rows : w.rowLimit = L.rows)
    (req : ReqRowsIn w.ctx.req L.rows) (pos : PosOK w A o Φ) (good : GoodF w A Φ)
    (legit : HoldF (LegitA w A) Φ) (frames : ∀ τ, safe τ → GoodP w A τ ∧ HoldF (LegitA w A) τ.frame)
    (b : Bool) (concrete : b = true → Concrete Φ) :
    AtMost (directAt w safe ⟨Φ,o.e⟩) (directWeight w.ctx.prog A L.rows o b) := by
  obtain ⟨d,Γ,ns,os,occ,ty,wide,con⟩ := pos
  have site : Site w A Φ os o.e o.a := ⟨⟨Γ,ns,d ▸ occ,ty⟩,good,legit⟩
  have env : EnvOK w A (if b then o.C else o.W) Φ os o.a True := by
    cases b
    · exact wide _
    · exact con (concrete rfl) _
  exact direct_site_of_kids F E rows req site frames b
    (fun ng => routeKids F L.rows (hN_of_reqRowsIn req) site ng env concrete)

/-- Count a finite sample by distinct producing places. Each output may use
its own admissible finished table. -/
theorem direct_sources_of_weights {w : World} {K : Set Place} {safe : Place → Prop} {m n : Nat}
    {source : Place → Place → Prop}
    (canon : FinLe K m)
    (weights : ∀ (t s : Finset Place), (∀ π ∈ s, π ∈ K ∧ ∃ τ, source π τ) →
      ∑ π ∈ s, (t.filter (fun σ => σ ∈ directAt w safe π source)).card ≤ n) :
    FinLe {σ | ∃ τ, (∃ π ∈ K, source π τ) ∧ safe τ ∧ σ ∈ sourceOutputs w τ} n := by
  classical
  let producers := {π : Place | π ∈ K ∧ ∃ τ, source π τ}
  apply finLe_of_subsets
  intro t sample
  let outs (π : Place) := t.filter (fun σ => σ ∈ directAt w safe π source)
  have bound : FinLe (↑t : Set Place) n := by
    apply finLe_of_weights (K := producers) (G := fun π => (outs π : Set Place)) (fun π => (outs π).card) _
      (canon.mono fun _ h => h.1)
    · intro σ ht
      obtain ⟨τ,⟨π,hπ,src⟩,h,out⟩ := sample σ ht
      exact ⟨π, ⟨hπ,τ,src⟩, Finset.mem_filter.mpr ⟨ht,τ,src,h,out⟩⟩
    · exact fun π _ => ⟨outs π, fun _ h => h, le_rfl⟩
    · exact weights t
  obtain ⟨s,incl,card⟩ := bound
  exact (Finset.card_le_card fun σ h => incl σ h).trans card

theorem DirectSource.not_size {w : World} {π τ : Place} (src : DirectSource w π τ) (m u : Nat) :
    π.expr ≠ .sizeOf m u := by cases src <;> intro bad <;> cases bad

/-- For the representative table of any actual widening run, every remaining
source comes from a distinct path at a canonical origin. Only the choice uses
this table. Each finished member of the record relation keeps its own table. -/
theorem widening_residual_origin {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    {e : Entry} {T : List Key} {rec : Place → ARec → Prop} {τ : Place}
    (setup : Setup c A L) (total : TotalLaw c (c.prog.bound A L.rows) es) (entry : e ∈ es)
    (run : QRun c A L e T) (rep : ∀ π a, rec π a → ARec.Rep (c.widening A L) π a) :
    let w := c.widening A L
    let ch := firstMet w T
    (Ens .query w ch e.place τ ∨ ∃ ρ, Ens .query w ch e.place ρ ∧ Canon w ch 0 ρ τ) →
    ¬ Canon w ch 0 τ τ → ¬ SupWalk w τ → τ ∉ directSources .query w ch e.place rec Set.univ →
    ∃ π ∈ KCanon .query w ch e.place rec, Place.path τ ≠ Place.path π ∧ ¬ DirectSource w π τ ∧
      (MayReadOwn w π τ ∨ ElemFar w π τ) := by
  intro w ch raw nc ns residual
  obtain ⟨met,choice,-⟩ := run_query setup total entry run
  have region := fun π (h : Ids .query w ch e.place rec π) => ids_region setup total entry choice rep h
  have env := env_widening setup
  rcases raw with ens | ⟨ρ,ens,hc⟩
  · obtain ⟨π,k,origin⟩ := (ens_far setup total entry met rep ens nc).resolve_left ns
    exact ⟨π,k, fun same => nc (canonical_samePath (fixed_of_canon env met (region _ k.1) k.2) same),
      fun src => residual ⟨π,⟨k,Set.mem_univ _⟩,src⟩,origin⟩
  · exact (nc (canonical_of_canon env met (region _ (ids_of_ens ens)) hc)).elim

open Lemma.Link.RoomCount.MustSplit in
theorem widening_occurrence_outputs {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    {e : Entry} {ch : Key → Key} {rec : Place → ARec → Prop}
    (setup : Setup c A L) (total : TotalLaw c (c.prog.bound A L.rows) es) (entry : e ∈ es)
    (choice : ClassChoice (c.widening A L) ch) (rep : ∀ τ a, rec τ a → ARec.Rep (c.widening A L) τ a)
    (source : Place → Place → Prop) (notSize : ∀ π τ, source π τ → ∀ m u, π.expr ≠ .sizeOf m u)
    (pay : Occ → Frame → Nat) (reserve : Occ → Nat)
    (perOcc : ∀ o (fs : Finset Frame), fs.card ≤ o.F → (fs.filter HasFirst).card ≤ o.sa →
      SlotBudget fs o.W o.abs → (fs.toList.map (pay o)).sum ≤ reserve o)
    (perSite : ∀ o Ψ, PosOK (c.widening A L) A o Ψ → GoodF (c.widening A L) A Ψ →
      HoldF (LegitA (c.widening A L) A) Ψ →
      AtMost (directAt (c.widening A L)
        (fun τ => Ids .query (c.widening A L) ch e.place rec τ ∧ ¬ Canon (c.widening A L) ch 0 τ τ)
        ⟨Ψ,o.e⟩ source) (pay o (liftF Ψ))) :
    FinLe (directOutputs .query (c.widening A L) ch e.place rec Set.univ source)
      (((occs c.prog A L.rows).map reserve).sum) := by
  classical
  let w := c.widening A L
  let K := KCanon .query w ch e.place rec
  let safe (τ : Place) := Ids .query w ch e.place rec τ ∧ ¬ Canon w ch 0 τ τ
  have canon := canon_widening_exact setup total entry choice rep
  apply direct_sources_of_weights (w := w) (source := source) (safe := safe) (K := K ∩ Set.univ)
    (canon.mono Set.inter_subset_left)
  intro t s hs
  have inside : ∀ π ∈ s, π ∈ K := fun π h => (hs π h).1.1
  apply sum_le_occs c.prog A L.rows (gMemo w A) (instS w A s) s
  · intro π hπ missing
    obtain root | size := (lift_widening setup total entry choice rep s inside).2.2.2 π hπ
    · exact (missing root).elim
    · obtain ⟨-, -, j, tab, row, -, -, -, -, eq⟩ := mem_sizeOfPlaces.mp size
      obtain ⟨τ,src⟩ := (hs π hπ).2
      exact (notSize _ _ src _ _ (congrArg Place.expr eq)).elim
  · intro d D defn ro root x node
    obtain ⟨frames, marked, slots⟩ := close_frame_budgets setup total entry choice rep inside defn root node
    apply LE.le.trans (query_node_weight setup total entry choice rep inside defn root node (pay x.2) ?_)
    · exact perOcc _ _ frames marked slots
    · intro pos Φ hΦ π hπ lifted good legit
      obtain ⟨Ψ,y⟩ := π
      obtain ⟨fl,ex⟩ := Place.mk.inj lifted
      have same : y = x.2.e := ex.trans pos.1
      subst y
      change liftF Ψ = Φ at fl
      subst Φ
      have hpos := pos.2.2 _ hΦ Ψ rfl good.inv.2 legit (goodP_instTyW good)
      obtain ⟨u,hu,card⟩ := perSite _ _ hpos good.inv.2 legit
      exact (Finset.card_le_card fun σ ht => hu σ (Finset.mem_filter.mp ht).2).trans card

open Lemma.Link.RoomCount.MustSplit in
theorem widening_direct_outputs {c : Ctx} {A : Annotations} {L : Limits} [policy : ReadPolicy c.prog] [ReadCoverage (c.widening A L) policy]
    {es : List Entry}
    {e : Entry} {ch : Key → Key} {rec : Place → ARec → Prop}
    (setup : Setup c A L) (total : TotalLaw c (c.prog.bound A L.rows) es) (entry : e ∈ es)
    (choice : ClassChoice (c.widening A L) ch) (rep : ∀ τ a, rec τ a → ARec.Rep (c.widening A L) τ a) :
    FinLe (directOutputs .query (c.widening A L) ch e.place rec Set.univ)
      (((occs c.prog A L.rows).map (directReserve c.prog A L.rows)).sum) := by
  classical
  let w := c.widening A L
  let safe (τ : Place) := Ids .query w ch e.place rec τ ∧ ¬ Canon w ch 0 τ τ
  let cost := directWeight c.prog A L.rows
  let pay (o : Occ) (Φ : Frame) := cost o true + if HasFirst Φ then cost o false else 0
  apply widening_occurrence_outputs setup total entry choice rep (DirectSource w) (fun _ _ h => h.not_size)
    pay (directReserve c.prog A L.rows)
  · intro o fs frames marked slots
    rw [← List.sum_toFinset _ fs.nodup_toList, Finset.toList_toFinset]
    simpa [pay, Finset.sum_add_distrib, ← Finset.sum_filter, directReserve, cost] using
      Nat.add_le_add (Nat.mul_le_mul_right (cost o true) frames) (Nat.mul_le_mul_right (cost o false) marked)
  · intro o Ψ hpos good legit
    have cap := direct_site (policy := policy) (safe := safe) (famW_widening setup) (env_widening setup) rfl
      setup.intake.2.2 hpos good legit (fun τ h => by
        obtain ⟨hp,hf⟩ := ids_cw_widening setup total entry choice rep h.1
        exact ⟨hp,legitA_of_cw hf⟩)
    by_cases con : Concrete Ψ
    · exact (cap true (fun _ => con)).mono (fun _ h => h) (Nat.le_add_right _ _)
    · apply (cap false (fun h => by cases h)).mono (fun _ h => h)
      change cost o false ≤ pay o (liftF Ψ)
      simp [pay,hasFirst_query con]

open Lemma.Link.RoomCount.MustSplit in
theorem must_family_outputs (family : Bool) {c : Ctx} {A : Annotations} {L : Limits} [policy : ReadPolicy c.prog] [ReadCoverage (c.accepting A L) policy]
    {es : List Entry}
    {e : Entry} {ch : Key → Key} {rec : Place → ARec → Prop}
    (setup : Setup c A L) (total : TotalLaw c (c.prog.bound A L.rows) es) (entry : e ∈ es)
    (choice : ClassChoice (c.accepting A L) ch) (rep : ∀ τ a, rec τ a → ARec.Rep (c.accepting A L) τ a) :
    FinLe (directOutputs .must (c.accepting A L) ch e.place rec (mustFamilySites c A L family))
      (((occs c.prog A L.rows).map (if family then familyReserve c.prog A L.rows else directReserve c.prog A L.rows)).sum) := by
  classical
  let w := c.accepting A L
  let u := c.widening A L
  let K := KCanon .must w ch e.place rec
  have canon := canon_accepting_exact setup total entry choice rep
  let safe (τ : Place) := Ids .must w ch e.place rec τ ∧ ¬ Canon w ch 0 τ τ
  apply direct_sources_of_weights (w := w) (source := DirectSource w) (safe := safe) (K := K ∩ mustFamilySites c A L family)
    (canon.mono Set.inter_subset_left)
  intro t s hs
  have inside : ∀ π ∈ s, π ∈ K := fun π h => (hs π h).1.1
  have held := fun π h => ids_cwm_accepting setup total entry choice rep (inside π h).1
  have rows := fun d => rowsSMb_card setup rfl choice (fun π h => (held π h).2) family d
    (rowsSM_rep0 choice s inside d)
  let I := instSMb w u A family s
  have nodes := (instSMb_count setup held family rows).2
  let outputs (π : Place) := t.filter (fun σ => σ ∈ directAt w safe π)
  apply sum_le_occsF (liftPM w) c.prog A L.rows (MfM c A L) I s (fun π => (outputs π).card)
  · intro π hπ missing
    have mem := instSMb_self (w := w) (w' := u) (A := A) hπ
    rw [(hs π hπ).1.2.1] at mem
    rcases cover_must setup L.rows _ (held π hπ).1 (lpm_of_cwm (held π hπ).2) mem with root | size
    · exact (missing root).elim
    · obtain ⟨m,v,eq⟩ := sizeOfPlaces_expr size
      obtain ⟨τ,src⟩ := (hs π hπ).2
      exact (src.not_size _ _ eq).elim
  · intro d D defn ro root x node
    rw [sum_atNode]
    let S := atNode w s x.1.2.2.2.2 x.1.1
    have occ := rootNodes_zip_nodeOcc c.prog A L.rows (MfM c A L) (I d) d ro x node
    have mem {π : Place} (h : π ∈ S) : π ∈ s ∧ π.expr = x.1.1 ∧ liftFM w π.frame ∈ x.1.2.2.2.2 :=
      ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩
    have zero := fun π h => SrcM.zeroCh setup ⟨lpm_of_cwm (held π h).2,
      OutcomeChain.goodP_frame (held π h).1⟩
    have frames : S.card ≤ x.2.F := by
      apply LE.le.trans _ (occ.2.1 ▸ nodes d D defn ro root x.1 (List.of_mem_zip node).1)
      apply Finset.card_le_card_of_injOn (fun π => liftFM w π.frame) (fun π h => (mem h).2.2)
      intro π hp τ ht eq
      exact Place.mk.injEq .. |>.mpr ⟨liftFM_inj (zero π (mem hp).1) (zero τ (mem ht).1) eq,
        (mem hp).2.1.trans (mem ht).2.1.symm⟩
    have abs := (nonconcrete_atNode w s x.1.2.2.2.2 x.1.1 zero).trans
      (first_root setup family held rows defn root x node)
    have pos := forall₂_mem_zip (rootNodes_pos (famW_accepting setup) L.rows
      (fun _ _ h => by cases h) (le_refl _) false (MfM c A L) (liftOK_liftFM w)
      defn root (instSMb_defn (w := w) (w' := u) (A := A) family s d)
      (c.prog.framesOf A L.rows d) (c.prog.framesOf A L.rows d)) x node
    have cost (b : Bool) (π : Place) (hπ : π ∈ S) (con : b = true → Concrete π.frame) :
        (outputs π).card ≤ directWeight c.prog A L.rows x.2 b := by
      have good := (held π (mem hπ).1).1
      have legit := (hs π (mem hπ).1).1.2.2.1
      have cap := direct_site (policy := policy) (safe := safe) (famW_accepting setup) (env_accepting setup) rfl
        (accepting_request_rows c A L)
        (pos.2.2 _ (mem hπ).2.2 π.frame rfl good.inv.2 legit (goodP_instTyW good))
        good.inv.2 legit (fun τ h => by
          obtain ⟨hp,hf⟩ := ids_cwm_accepting setup total entry choice rep h.1
          exact ⟨hp,noncanonical_must_site hf h.2⟩) b con
      obtain ⟨v, insideV, card⟩ := cap
      refine (Finset.card_le_card (fun σ ht => insideV σ ?_)).trans card
      have eq : π.expr = x.2.e := (mem hπ).2.1.trans pos.1
      simpa only [← eq] using (Finset.mem_filter.mp ht).2
    let rc := directWeight c.prog A L.rows x.2 true
    let rwid := directWeight c.prog A L.rows x.2 false
    have a : ∑ π ∈ S.filter (fun π => Concrete π.frame), (outputs π).card ≤ x.2.F * rc :=
      (Finset.sum_le_card_nsmul _ _ rc (fun π h => cost true π (Finset.mem_filter.mp h).1
        (fun _ => (Finset.mem_filter.mp h).2))).trans
          (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans frames))
    have b : ∑ π ∈ S.filter (fun π => ¬ Concrete π.frame), (outputs π).card ≤ x.2.sa * rwid :=
      (Finset.sum_le_card_nsmul _ _ rwid (fun π h => cost false π (Finset.mem_filter.mp h).1
        (fun h => by cases h))).trans (Nat.mul_le_mul_right _ abs)
    have both := Nat.add_le_add a b
    rw [Finset.sum_filter_add_sum_filter_not] at both
    have cap : ∑ π ∈ S, (outputs π).card ≤ directReserve c.prog A L.rows x.2 := both
    cases family with
    | false => exact cap
    | true =>
      by_cases existsPlace : S.Nonempty
      · obtain ⟨π,hπ⟩ := existsPlace
        obtain ⟨y,l,ds,ty,form⟩ := (hs π (mem hπ).1).1.2.2.2 rfl
        have atOcc : x.2.e = .project y l ds ty := ((mem hπ).2.1.trans occ.1).symm.trans form
        simpa [familyReserve,atOcc] using cap
      · change ∑ π ∈ S, (outputs π).card ≤ _
        rw [Finset.not_nonempty_iff_eq_empty.mp existsPlace]
        simp

theorem must_direct_outputs {c : Ctx} {A : Annotations} {L : Limits} [policy : ReadPolicy c.prog] [ReadCoverage (c.accepting A L) policy]
    {es : List Entry}
    {e : Entry} {ch : Key → Key} {rec : Place → ARec → Prop}
    (setup : Setup c A L) (total : TotalLaw c (c.prog.bound A L.rows) es) (entry : e ∈ es)
    (choice : ClassChoice (c.accepting A L) ch) (rep : ∀ τ a, rec τ a → ARec.Rep (c.accepting A L) τ a) :
    FinLe (directOutputs .must (c.accepting A L) ch e.place rec (mustSourceSites c A L))
      (((occs c.prog A L.rows).map (fun o => directReserve c.prog A L.rows o + familyReserve c.prog A L.rows o)).sum) := by
  have a := must_family_outputs false setup total entry choice rep
  have b := must_family_outputs true setup total entry choice rep
  rw [List.sum_map_add]
  apply (a.union b).mono
  rintro σ ⟨τ,⟨π,⟨k,eligible⟩,src⟩,id,out⟩
  rcases eligible with first | second
  · exact Or.inl ⟨τ,⟨π,⟨k,first⟩,src⟩,id,out⟩
  · exact Or.inr ⟨τ,⟨π,⟨k,second⟩,src⟩,id,out⟩

end Lemma.Link.QueryTop
