module

public import Proofs.Query.QueryAStepCover3
public import Proofs.Query.RustLists2LookTyped
public import Proofs.Query.RustSearchReadPlace
import Proofs.Machine.BytesChains
import Proofs.Room.SuppliedSteps

/-! Search coverage for `given`. A supplied value gives a chain of at most `asDem + 1`
nodes. Its reads and unit walks fit the occurrence's `rdC` by `supplied_demands_rdC`.
An argument or missing request gives at most one read per concrete step, hence at most one
internal node. A pending bound argument can demand just its own place. The missing unbound
case adds its fallback to the finite cover of potential unit walks. Raw supplied reads and temporary vectors have
separate bounds from request representability. -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
open Lemma.Ir.QueryDepthW Lemma.Ir.Demand Lemma.Link.QuerySearch Lemma.Link.QueryLists

/-- The full raw read list at a done `given` leaf fits the per-value request budget.
The supplied branch counts all occurrences in the request, including repeated list items. -/
theorem given_leaf_raw_reads {w : World} (hR : w.ctx.Representable) {R : Place → ARec}
    {gs : List Place} {m : Mode} {Φ : Ir.Frame} {l : Nat} {fb : Option Expr}
    {fs : List LFrame} {rs : List Place} {o : Outcome}
    (hre : Reach (SK w.ctx R gs m ⟨Φ, .given l fb⟩) fs)
    (hk : SK w.ctx R gs m ⟨Φ, .given l fb⟩ fs = .leaf (.done rs o)) :
    rs.length ≤ 2 ^ 29 := by
  obtain ⟨M, _, _, hs, _⟩ := leaf_done_sound hre hk
  cases hs with
  | givenBound _ hf => exact (gvr_forces_len hf).trans (by decide)
  | givenSupplied _ _ _ hr hread =>
    exact (gvr_reads_len hread).trans (hR.2.2.2.2.2.2.2.2 _ _ hr)
  | givenFallback | givenPresent => simp

/-- The raw place buffer in the inner copy loop fits at every prefix of the next item's reads.
The per-item outcome, value-id and thunk-id vectors fit up to the full input length. -/
theorem given_list_buffers_fit {c : Ctx} {k : Key} {xs : List ReqVal} {M : Memo} {Φ : Ir.Frame}
    {I : Instance} {l : Nat} {Tm : Ty} {e : Elem} {t : Nat} {rs : List Place} {os : List Outcome}
    (hR : c.RequestRepresentable) (hr : c.req k = some (.list xs))
    (hitems : ReadsItems c M Φ I l Tm e (xs.take t) rs os) :
    (∀ n ≤ rs.length, VecFits n Room.bPlace) ∧
      ∀ n ≤ xs.length, VecFits n Room.bOutcome ∧ VecFits n Room.bUsize := by
  have hc := hR.2.2.2.2.2.2 _ _ hr
  simp only [ReqVal.cost] at hc
  have hraw := (gvr_items_reads_len hitems).trans (gvr_costs_take_le xs t)
  exact ⟨fun n hn => Lemma.Machine.rows_vec_fits (by omega) (by decide),
    fun n hn => ⟨Lemma.Machine.rows_vec_fits (by omega) (by decide),
      Lemma.Machine.rows_vec_fits (by omega) (by decide)⟩⟩

/-- The completed raw place buffer fits for every supplied shape. When `reads_top`
constructs rows instead of copying item reads, the thunk-id vector fits at every row. -/
theorem given_supplied_buffers_fit {c : Ctx} {k : Key} {rv : ReqVal} {M : Memo} {Φ : Ir.Frame}
    {I : Instance} {l : Nat} {Tm T : Ty} {rs : List Place} {o : Outcome}
    (hR : c.RequestRepresentable) (hr : c.req k = some rv)
    (hs : ReadsSup c M Φ I l Tm T rv rs o) :
    (∀ n ≤ rs.length, VecFits n Room.bPlace) ∧
      ∀ count, rv = .rows count → ∀ n ≤ count, VecFits n Room.bUsize := by
  have hc := hR.2.2.2.2.2.2 _ _ hr
  have hraw := gvr_reads_len hs
  refine ⟨fun n hn => Lemma.Machine.rows_vec_fits (by omega) (by decide), ?_⟩
  rintro count rfl n hn
  simp only [ReqVal.cost] at hc
  exact Lemma.Machine.rows_vec_fits (by omega) (by decide)

/-- A reached place has the expression evidence and numeric literal fit used by search and folds. -/
theorem reached_search_expr {w : World} {A : Annotations} {π : Place}
    (hre : OutcomeReach.Reached w A π) :
    (w.ctx.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u) ∧
      ∀ q, π.expr = .number q → Fits q := by
  obtain ⟨L, H, _, _⟩ := reached_hyp hre
  obtain ⟨d, Γ, ns, a, hP⟩ := Family.good_placeTyW (OutcomeReach.reached_good hre)
  refine ⟨Lemma.Machine.occ_hasExpr hP.1, ?_⟩
  intro q hq
  have hns : ¬ π.expr.IsSizeOf := by simp [hq, Expr.IsSizeOf]
  obtain ⟨_, hty⟩ := infra.occTyped w.ctx A L d Γ ns _ a H.setup hP.1 hns
  exact Lemma.Machine.typed_number_fits hty q hq

/-- At a reached `given`, demand cardinality bounds the reads retained from each leaf.
The only remaining node field is the existing witness-memo side cost. -/
theorem given_searchStatic {w : World} {A : Annotations} {Φ : Ir.Frame} {l : Nat}
    {fb : Option Expr} (hre : OutcomeReach.Reached w A ⟨Φ, .given l fb⟩)
    (hside : ∀ (R : Place → ARec) (gs : List Place), (∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) →
      (∀ ρ ∈ gs, Demands w ⟨Φ, .given l fb⟩ ρ) → ∀ fs,
      Reach (SK w.ctx R gs .pass ⟨Φ, .given l fb⟩) fs →
        TS.SideCost w.ctx (Memo.ofEntries (nodeEntries [] fs)) ⟨Φ, .given l fb⟩) :
    SearchStatic w ⟨Φ, .given l fb⟩ (asDem w ⟨Φ, .given l fb⟩) 7 := by
  obtain ⟨_, _, DE, _⟩ := reached_hyp hre
  obtain ⟨hx, hfits⟩ := reached_search_expr hre
  exact ⟨hfits, hx, hside, fun _ _ _ _ hng => False.elim (hng l fb rfl),
    ⟨fun hng => False.elim (hng l fb rfl), le_rfl⟩, fun _ _ _ hd _ _ _ hr hk =>
      leaf_reads_le_asDem (Demand.demands_finite DE (OutcomeReach.reached_good hre)) hd hr hk⟩

/-- The actual step at a missing member with no argument or fallback has no reads
and returns the present violation in every memo. -/
theorem given_present_step {c : Ctx} {Φ : Ir.Frame} {l : Nat} {M : Memo} {rs o}
    (hb : Φ.instance.argument l = none) (hr : c.req (Φ.keyOf l) = none)
    (hs : Step c M ⟨Φ, .given l none⟩ rs o) : rs = [] ∧ o = c.raise Φ .present := by
  cases hs with
  | givenBound ha => rw [hb] at ha; cases ha
  | givenSupplied _ _ _ hp =>
    rw [show c.req (Φ.instance.path ++ [.label l]) = none from hr] at hp
    cases hp
  | givenPresent => exact ⟨rfl, rfl⟩

/-- The memo side cost for this missing member follows from its present step. -/
theorem given_present_searchStatic {w : World} {A : Annotations} {Φ : Ir.Frame} {l : Nat}
    (hre : OutcomeReach.Reached w A ⟨Φ, .given l none⟩)
    (hb : Φ.instance.argument l = none) (hr : w.ctx.req (Φ.keyOf l) = none) :
    SearchStatic w ⟨Φ, .given l none⟩ (asDem w ⟨Φ, .given l none⟩) 7 := by
  apply given_searchStatic hre
  intro R gs ha hd fs hreach rs o hs
  obtain ⟨rfl, rfl⟩ := given_present_step hb hr hs
  exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- The search of a present step visits just its done root, whatever places are given. -/
theorem given_present_leaves {w : World} {Φ : Ir.Frame} {l cap : Nat}
    (hb : Φ.instance.argument l = none) (hr : w.ctx.req (Φ.keyOf l) = none) (h1 : 1 ≤ cap) :
    PassLeaves w ⟨Φ, .given l none⟩ cap := by
  let M := Memo.ofEntries []
  have he : ExtOf [] M := fun _ _ h => h
  have hs : Step w.ctx M ⟨Φ, .given l none⟩ [] (w.ctx.raise Φ .present) := .givenPresent hb hr
  have hd := (stepRes_of he hs ⟨M, _, _, he, hs, by trivial⟩).1 rfl
  intro R gs _
  apply (leafCount_leaf (K := SK w.ctx R gs .pass ⟨Φ, .given l none⟩) (fs := []) ?_ gs.length).le.trans h1
  simp [SK, kindOf, nodeEntries, hd, TNode.IsLeaf]

/-- **The real tree of the search at a reached, supplied `given` is a chain**: at most one node
more than the places the `given` demands. -/
theorem asT_given_supplied {w : World} {A : Annotations} {Φ : Ir.Frame} {l : Nat}
    {fb : Option Expr} {rv : ReqVal} (hre : OutcomeReach.Reached w A ⟨Φ, .given l fb⟩)
    (hel : ¬ (⟨Φ, .given l fb⟩ : Place).IsElement) (hb : Φ.instance.argument l = none)
    (hr : w.ctx.req (Φ.instance.path ++ [.label l]) = some rv) :
    asT w ⟨Φ, .given l fb⟩ .pass ≤ asDem w ⟨Φ, .given l fb⟩ + 1 := by
  obtain ⟨c, L, hS, hw⟩ := reached_setup hre
  obtain ⟨L', H, DE, hW⟩ := reached_hyp hre
  have hgπ : GoodP w A ⟨Φ, .given l fb⟩ := OutcomeReach.reached_good hre
  have hfin : {ρ | Demands w ⟨Φ, .given l fb⟩ ρ}.Finite := Demand.demands_finite DE hgπ
  rcases hw with rfl | rfl
  swap
  · simp [Ctx.accepting, Ctx.acceptingCh] at hr
  have hS' : Setup (c.widening A L).ctx (c.widening A L).ctx.ann L := by
    show Setup c c.ann L
    rw [hS.ann]
    exact hS
  have hP := pinW_widening hS
  refine csSup_le' ?_
  rintro _ ⟨R, gs, ⟨hnd, hA, hd, hpn⟩, rfl⟩
  have hg : ∀ ρ ∈ gs, GoodP (c.widening A L) A ρ := fun ρ hρ =>
    OutcomeReach.reached_good (OutcomeReach.reached_demand hre (hd ρ hρ))
  have hTot := searchTotal_searched H (qWorld_rowsFixed hW) hA hg hgπ hel
    (show Searched (.given l fb) from trivial)
  have hTot' : SearchTotal (c.widening A L).ctx ⟨Φ, .given l fb⟩
      (SK (c.widening A L).ctx R gs .pass ⟨Φ, .given l fb⟩) [] := hTot
  have hRP : ∀ {fs : List LFrame}, Reach (SK (c.widening A L).ctx R gs .pass ⟨Φ, .given l fb⟩) fs →
      ∀ f ∈ fs, ReadPlace (c.widening A L).ctx f.p :=
    frames_readPlace (w := c.widening A L) hS' hb hr hA hTot'
  have hB : tsize (SK (c.widening A L).ctx R gs .pass ⟨Φ, .given l fb⟩) [] gs.length ≤
      treeSize 1 gs.length :=
    tsize_le_treeSize gs.length [] fun fs q ws hreach hk => by
      have hk' : SK (c.widening A L).ctx R gs .pass ⟨Φ, .given l fb⟩ fs = .branch q ws := by
        simpa using hk
      obtain ⟨-, hq, rfl, hne⟩ := kindOf_branch hk'
      have hq' : ReadPlace (c.widening A L).ctx q :=
        hRP (reach_snoc hreach hk' (List.length_pos_of_ne_nil hne))
          ⟨q, witnesses (c.widening A L).ctx q (R q).rep .pass, 0⟩ (by simp)
      exact readPlace_wit_le_one hP _ (hA q hq) (partOuts_nodup_of_rec (hA q hq) (hpn q hq))
        (hg q hq) hq'
  rw [treeSize_one] at hB
  have hD := gs_le_asDem hfin hnd hd
  omega

/-- **Coverage at a supplied `given`** (as `cover_given`, with `asT` from `asT_given_supplied`):
`drAS ≤ 12 (asDem + 1) + Cr + asDem`, within `Λ F s0 + 15 rdC` (`Λ ≥ 1` at a `given`, `s0 ≥ 28`,
`F ≥ 1`) when `asDem ≤ rdC` and `Cr ≤ rdC`. -/
theorem cover_given_supplied (w : World) (A : Annotations) (N : Nat) (Cr Cost Dx Ck : Place → Nat)
    (Φ : Ir.Frame) (o : Room.Occ) (l : Nat) (fb : Option Expr) {rv : ReqVal}
    (hre : OutcomeReach.Reached w A ⟨Φ, .given l fb⟩)
    (hel : ¬ (⟨Φ, .given l fb⟩ : Place).IsElement) (hb : Φ.instance.argument l = none)
    (hr : w.ctx.req (Φ.instance.path ++ [.label l]) = some rv) (he : o.e = .given l fb)
    (hF : 1 ≤ o.F) (hCost : Cost ⟨Φ, .given l fb⟩ ≤ 7)
    (hD : asDem w ⟨Φ, .given l fb⟩ ≤ o.rdC w.ctx.prog A N false)
    (hCr : Cr ⟨Φ, .given l fb⟩ ≤ o.rdC w.ctx.prog A N false) :
    drAS w Cr Cost Dx Ck ⟨Φ, .given l fb⟩ ≤ Room.Occ.cells w.ctx.prog A N false o := by
  have hT := asT_given_supplied hre hel hb hr
  have hd : drAS w Cr Cost Dx Ck ⟨Φ, .given l fb⟩ = asT w ⟨Φ, .given l fb⟩ .pass *
      (Cost ⟨Φ, .given l fb⟩ + 5) + Cr ⟨Φ, .given l fb⟩ + asDem w ⟨Φ, .given l fb⟩ := rfl
  have hTC : asT w ⟨Φ, .given l fb⟩ .pass * (Cost ⟨Φ, .given l fb⟩ + 5) ≤
      (asDem w ⟨Φ, .given l fb⟩ + 1) * 12 :=
    Nat.mul_le_mul hT (by omega)
  have hΛ : 1 ≤ Room.Λ w.ctx.prog A N true o.C o.e o.a := by
    rw [he]; simp only [Room.Λ]; omega
  have hleaf : 28 ≤ leafC w.ctx.prog A N o := by
    have h := Nat.mul_le_mul hF (s0_ge o.W o.e)
    unfold leafC
    omega
  have hΛl : leafC w.ctx.prog A N o ≤ Room.Λ w.ctx.prog A N true o.C o.e o.a * leafC w.ctx.prog A N o :=
    Nat.le_mul_of_pos_left _ hΛ
  have hc := cells_ge w.ctx.prog A N o
  omega

theorem given_forward {w : World} {Φ : Ir.Frame} {l : Nat} {fb : Option Expr}
    {M : Memo} {rs : List Place} {o : Outcome}
    (hc : Φ.instance.argument l ≠ none ∨ w.ctx.req (Φ.keyOf l) = none)
    (step : Step w.ctx M ⟨Φ,.given l fb⟩ rs o) :
    rs = [] ∨ ∃ q, rs = [q] ∧ ∀ y, Step w.ctx (fun _ => some y) ⟨Φ,.given l fb⟩ [q] y := by
  cases step with
  | givenBound ha hf =>
    cases hf with
    | ready => exact .inl rfl
    | pending => exact .inr ⟨_,rfl,fun _ => .givenBound ha (.pending rfl)⟩
  | givenSupplied ha _ _ hr _ =>
    have h := hc.resolve_left (fun hn => hn ha)
    rw [Ir.Frame.keyOf,hr] at h
    cases h
  | givenFallback ha hr => exact .inr ⟨_,rfl,fun _ => .givenFallback ha hr rfl⟩
  | givenPresent => exact .inl rfl

/-- A bound argument or missing request gives at most one read in every concrete step.
Only the root can be an internal search node. -/
theorem asT_given_one_read {w : World} {A : Annotations} {Φ : Ir.Frame} {l : Nat}
    {fb : Option Expr} {cap : Nat} (hre : OutcomeReach.Reached w A ⟨Φ, .given l fb⟩)
    (hcase : Φ.instance.argument l ≠ none ∨ w.ctx.req (Φ.keyOf l) = none)
    (hleaves : PassLeaves w ⟨Φ, .given l fb⟩ cap) : asT w ⟨Φ, .given l fb⟩ .pass ≤ cap + 1 := by
  obtain ⟨LL, H, -, hW⟩ := reached_hyp hre
  refine csSup_le' ?_
  rintro _ ⟨R, gs, hrun, rfl⟩
  have hc := hleaves R gs hrun
  obtain ⟨-, hA, hd, -⟩ := hrun
  have ht := searchTotal_searched H (qWorld_rowsFixed hW) hA
    (fun p hp => OutcomeReach.reached_good (OutcomeReach.reached_demand hre (hd p hp)))
    (OutcomeReach.reached_good hre) (by rintro ⟨k, hk, -⟩; cases hk)
    (show Searched (.given l fb) from trivial)
  apply (tsize_single_read (m := .pass) ht _ gs.length).trans (Nat.add_le_add_right hc 1)
  intro M rs o hs
  rcases given_forward hcase hs with rfl | ⟨_,rfl,-⟩ <;> simp

/-- At the matching occurrence, request intake discharges the supplied demand bound.
A bound argument can demand only its one pending place. -/
theorem given_requested_demands {w : World} {A : Annotations} {N : Nat} {Φ : Ir.Frame}
    {l : Nat} {fb : Option Expr} {o : Room.Occ} (hre : OutcomeReach.Reached w A ⟨Φ, .given l fb⟩)
    (he : o.e = .given l fb) (hd : o.C.d = Φ.instance.definition) (hF : 1 ≤ o.F)
    (hN : w.rowLimit ≤ N)
    (hcase : Φ.instance.argument l ≠ none ∨ w.ctx.req (Φ.keyOf l) ≠ none) :
    asDem w ⟨Φ, .given l fb⟩ ≤ o.rdC w.ctx.prog A N false := by
  obtain ⟨LL, H, DE, -⟩ := reached_hyp hre
  cases ha : Φ.instance.argument l with
  | none =>
    obtain ⟨rv, hr⟩ := Option.ne_none_iff_exists'.mp (hcase.resolve_left fun hn => hn ha)
    obtain ⟨ks, hks, hrows⟩ := H.setup.intake.2.2
    exact Room.SuppliedSites.supplied_demands_rdC DE hN
      ⟨ks, hks, hrows.trans (H.rows ▸ hN)⟩ ha hr he hd hF
  | some t =>
    obtain ⟨s, hs, hc⟩ := Room.SuppliedSites.bound_demands_atMost (w := w) (fb := fb) ha
    have hu := Set.ncard_le_ncard (t := (s : Set Place)) hs s.finite_toSet
    rw [Set.ncard_coe_finset] at hu
    apply (hu.trans hc).trans
    unfold Room.Occ.rdC
    rw [he]
    simp only [Room.rd0, Room.rd, Room.rd1, Nat.zero_mul, Nat.add_zero]
    exact (le_max_left _ _).trans (Nat.le_mul_of_pos_left _ hF)

/-- Removing the fallback of an unsupplied, unbound member preserves every demand
except the fallback place itself, including all possible-unit walks. -/
theorem given_missing_demand_cases {w : World} {Φ : Ir.Frame} {l : Nat} {fb : Option Expr}
    {ρ : Place} (hb : Φ.instance.argument l = none) (hr : w.ctx.req (Φ.keyOf l) = none)
    (hd : Demands w ⟨Φ, .given l fb⟩ ρ) :
    Demands w ⟨Φ, .given l none⟩ ρ ∨ ∃ e, fb = some e ∧ ρ = ⟨Φ, e⟩ := by
  cases hd with
  | unit hu hw =>
    obtain ⟨Ψ, k, f, D, m, rv, he, ha, hD, hm, hs, hn, hkey⟩ := hu
    cases he
    exact Or.inl (.unit ⟨_, _, _, D, m, rv, rfl, ha, hD, hm, hs, hn, hkey⟩ hw)
  | read h =>
    cases h with
    | step ha hv hmem =>
      cases ha with
      | step hs =>
        cases hs with
        | givenBound ha hf => rw [hb] at ha; cases ha
        | givenSupplied _ _ _ hval _ => rw [show w.ctx.req (Φ.instance.path ++ [.label l]) = none from hr] at hval; cases hval
        | givenFallback => exact Or.inr ⟨_, rfl, List.mem_singleton.mp hmem⟩
        | givenPresent => simp at hmem
      | openReads ha hD hm hop hsh hf hu =>
        exact Or.inl (.read (.step (.openReads ha hD hm hop hsh hf hu) hv hmem))
      | supplied => simp at hmem
      | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
    | listOf hb | body hb => simp [Expr.bodyOp?] at hb
    | pick hx => simp [Expr.picksFrom?] at hx
    | keyElem hx | keyPlace hx => rcases hx with h | h <;> cases h
    | supplied _ _ _ hval => rw [hr] at hval; cases hval

/-- All potential unit walks fit the planner's supplied-place count, even when no
value is supplied. The fallback can add one distinct place to this union. -/
theorem given_missing_demands {w : World} {A : Annotations} {N : Nat} {Φ : Ir.Frame}
    {l : Nat} {fb : Option Expr} {o : Room.Occ} (hre : OutcomeReach.Reached w A ⟨Φ, .given l fb⟩)
    (he : o.e = .given l fb) (hd : o.C.d = Φ.instance.definition) (hF : 1 ≤ o.F)
    (hN : w.rowLimit ≤ N) (hb : Φ.instance.argument l = none) (hr : w.ctx.req (Φ.keyOf l) = none) :
    asDem w ⟨Φ, .given l fb⟩ ≤ o.rdC w.ctx.prog A N false + 1 := by
  obtain ⟨LL, H, DE, -⟩ := reached_hyp hre
  obtain ⟨ks, hks, hrows⟩ := H.setup.intake.2.2
  obtain ⟨s, hs, hc⟩ := Room.SuppliedSites.unit_demands_atMost DE hN
    ⟨ks, hks, hrows.trans (H.rows ▸ hN)⟩ hb (fb := none) (Or.inl rfl)
  let extra := (fb.toList.map (fun e => (⟨Φ, e⟩ : Place))).toFinset
  have hall : {ρ | Demands w ⟨Φ, .given l fb⟩ ρ} ⊆ ((s ∪ extra : Finset Place) : Set Place) := by
    intro ρ hρ
    rcases given_missing_demand_cases hb hr hρ with h | ⟨e, rfl, rfl⟩
    · exact Finset.mem_union.mpr (Or.inl (hs _ h))
    · exact Finset.mem_union.mpr (Or.inr (by simp [extra]))
  have hcard := Set.ncard_le_ncard hall (s ∪ extra).finite_toSet
  rw [Set.ncard_coe_finset] at hcard
  have h1 : extra.card ≤ 1 := by cases fb <;> simp [extra]
  have hsup : Room.supRd w.ctx.prog A N Φ.instance.definition l ≤ o.rdC w.ctx.prog A N false := by
    simp only [Room.Occ.rdC, he, Room.rd0, Room.rd1, Room.rd, hd, Nat.zero_mul, Nat.add_zero]
    exact (le_max_right _ _).trans (Nat.le_mul_of_pos_left _ hF)
  exact (hcard.trans (Finset.card_union_le _ _)).trans (Nat.add_le_add (hc.trans hsup) h1)

/-- The matched, supplied occurrence needs no independent tree, read, or demand estimate. -/
theorem cover_given_supplied_occurrence {w : World} {A : Annotations} {N : Nat} {Φ : Ir.Frame}
    {l : Nat} {fb : Option Expr} {o : Room.Occ} {rv : ReqVal} (Cost Dx Ck : Place → Nat)
    (hre : OutcomeReach.Reached w A ⟨Φ, .given l fb⟩) (he : o.e = .given l fb)
    (hd : o.C.d = Φ.instance.definition) (hF : 1 ≤ o.F) (hN : w.rowLimit ≤ N)
    (hb : Φ.instance.argument l = none) (hr : w.ctx.req (Φ.keyOf l) = some rv)
    (hCost : Cost ⟨Φ, .given l fb⟩ ≤ 7) :
    drAS w (asDem w) Cost Dx Ck ⟨Φ, .given l fb⟩ ≤ o.cells w.ctx.prog A N false := by
  have hrd := given_requested_demands hre he hd hF hN (.inr (by simp [hr]))
  exact cover_given_supplied _ _ _ _ _ _ _ _ _ _ _ hre
    (by rintro ⟨k, hk, _⟩; cases hk) hb hr he hF hCost hrd hrd

/-- A supplied value provides both read bounds from intake. A bound argument also
provides both. A missing, unbound member pays for the union with its fallback.
Neither a bound argument nor a fallback charges internal nodes to the leaf allowance. -/
theorem givenCount_at_demand {w : World} {A : Annotations} {N : Nat} {Φ : Ir.Frame}
    {l : Nat} {fb : Option Expr} {o : Room.Occ}
    (hre : OutcomeReach.Reached w A ⟨Φ, .given l fb⟩) (he : o.e = .given l fb)
    (hd : o.C.d = Φ.instance.definition) (hF : 1 ≤ o.F) (hN : w.rowLimit ≤ N)
    {cap : Nat} (h1 : 1 ≤ cap)
    (hL : (Φ.instance.argument l ≠ none ∨ (w.ctx.req (Φ.keyOf l) = none ∧ fb ≠ none)) →
      PassLeaves w ⟨Φ, .given l fb⟩ cap) :
    GivenCount w A N (asDem w) ⟨Φ, .given l fb⟩ o cap := by
  have hcount (hcase : Φ.instance.argument l ≠ none ∨ w.ctx.req (Φ.keyOf l) = none)
      (hleaves : PassLeaves w ⟨Φ, .given l fb⟩ cap)
      (hrd : asDem w ⟨Φ, .given l fb⟩ ≤ o.rdC w.ctx.prog A N false + 1) :
      GivenCount w A N (asDem w) ⟨Φ, .given l fb⟩ o cap :=
    .leaves (asT_given_one_read hre hcase hleaves) hrd hrd
  by_cases hb : Φ.instance.argument l = none
  · cases hr : w.ctx.req (Φ.keyOf l) with
    | none =>
      apply hcount (.inr hr) _ (given_missing_demands hre he hd hF hN hb hr)
      cases fb with
      | none => exact given_present_leaves hb hr h1
      | some e => exact hL (.inr ⟨hr, by simp⟩)
    | some rv =>
      have hrd := given_requested_demands hre he hd hF hN (.inr (by simp [hr]))
      exact .chain (asT_given_supplied hre (by rintro ⟨k, hk, _⟩; cases hk) hb hr) hrd hrd
  · exact hcount (.inl hb) (hL (.inl hb)) ((given_requested_demands hre he hd hF hN (.inl hb)).trans (Nat.le_succ _))

/-- The occurrence's given count covers the additive charge with retained reads at demand. -/
theorem cover_given_at_demand {w : World} {A : Annotations} {N : Nat} {Φ : Ir.Frame}
    {l : Nat} {fb : Option Expr} {o : Room.Occ} (Cost Dx Ck : Place → Nat)
    (hre : OutcomeReach.Reached w A ⟨Φ, .given l fb⟩) (he : o.e = .given l fb)
    (hd : o.C.d = Φ.instance.definition) (hF : 1 ≤ o.F) (hN : w.rowLimit ≤ N)
    (hCost : Cost ⟨Φ, .given l fb⟩ ≤ 7)
    (hL : (Φ.instance.argument l ≠ none ∨ (w.ctx.req (Φ.keyOf l) = none ∧ fb ≠ none)) →
      PassLeaves w ⟨Φ, .given l fb⟩ (Room.Λ w.ctx.prog A N true o.C o.e o.a)) :
    drAS w (asDem w) Cost Dx Ck ⟨Φ, .given l fb⟩ ≤ o.cells w.ctx.prog A N false :=
  cover_given w A N (asDem w) Cost Dx Ck Φ o l fb hF hCost
    (givenCount_at_demand hre he hd hF hN (by rw [he]; simp [Room.Λ]) hL)

end Lemma.Link.QueryAStep
