module

public import Proofs.Query.QueryAStepCtx
public import Proofs.Query.QueryAStepUnit

/-! **`AbstractStepSpecA` for the world of `query` and of `must`**. The growth of one run
of `abstract_step` at `π` is `drAS` (by the rule at `π`, see its doc); the premise of the rule
comes from the ledger bound `heap.cells + drAS π ≤ H0 + Hq` of a plan within `roomCap` and from
premises that do not depend on the heap (`StepStatic`), but at `project`, the body operators and
`first`/`last`, whose premise (`RulePremG` at `Dx π`) is a premise of the theorem (`OtherPrem`).

the theorem is `AbstractStepSpecG` (the Grow form): the cost of a node of a search has
no `suppliedCost`; the objects of a `given` at every node are in `givenOg w π` (`searchStatic_hOb`, no longer a premise), and the run is charged against every list `S` that holds
them. `AbstractStepSpecA` follows at `drAS π + |givenOg w π|` (`abstractStepSpecA_of_G`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
open Lemma.Ir.QueryDepthW Lemma.Ir.Demand Lemma.Link.QuerySearch Lemma.Link.QueryLists

/-! ## The growth of one run -/

/-- The scan of a violation never searches. A synthetic size keeps its
original tree bound. Every other fold that searches sees only pinned records. -/
noncomputable def foldNodes (w : World) (π : Place) : Nat :=
  if foldViolate π.expr then 0 else
    if π.expr.IsSizeOf then asT w π .values else asDem w π + 1

noncomputable def foldDr (w : World) (π : Place) (Cr Cost : Nat) : Nat :=
  foldNodes w π * (Cost + 5) + Cr + asDem w π

/-- **The growth `Dr_AS` of one run of `abstract_step` at `π`**, by the expression at `π` (at an
element the run adds nothing, `astep_element_spec`, and any bound holds):
- `unique`/`index`: the pinned list's local count including repeated positions;
- `lookup t ks`: at most `ks.length + 2` visits and one completed set of reads;
- `and`/`or`: `es.length + 1` (`astep_andOr_spec`: the distinct operands and one);
- `project`, the body operators, `first`, `last`: `Dx π`, given with their premise (`OtherPrem`);
- unit: the objects of the leaves and five witness cells per visit (unitDr)
- append and top: the unary search visits plus one materialization (pairDr)
- the folds: `foldDr π (Cr π) (Cost π)` (`foldRest_of`), the search in the mode `values`;
- every other rule (the searched rules): `searchDr π (modeOf π.expr) (Cr π) (Cost π)`
  (`searchRest_of`).
`searchDr` charges the real tree of the search (`asT`), at most the full tree of the
counts (`searchDr_le_tree`). -/
noncomputable def drAS (w : World) (Cr Cost Dx Ck : Place → Nat)
    (π : Place) : Nat :=
  match π.expr with
  | .unit .. => unitDr w π (Cr π) (Cost π)
  | .append .. | .top .. => pairDr w π (Cr π) (Cost π)
  | .binder _ => if π.IsElement then 0 else searchDr w π .pass (Cr π) (Cost π)
  | .unique _ | .index _ => Ck π
  | .lookup _ ks => lookupBill ks
  | .and es | .or es => es.length + 1
  | .project .. | .map .. | .filter .. | .sort .. | .find .. | .any .. | .all .. | .sum ..
  | .product .. | .first _ | .last _ => Dx π
  | .prim .. | .violate .. | .range .. | .member .. | .lower .. | .upper .. | .sizeOf .. =>
    foldDr w π (Cr π) (Cost π)
  | _ => searchDr w π (modeOf π.expr) (Cr π) (Cost π)

/-- **The premise of a fold at `π` that does not depend on the heap**: the operands `πs`, at most
`Cr`, and the fields of `FoldRest` but the rooms, for every set of exact records `R` of distinct
places `gs` that `π` demands. -/
structure FoldStatic (w : World) (π : Place) (πs : List Place) (Cr Cost : Nat) : Prop where
  hfo : foldOperands w.ctx π = some πs
  hlen : πs.dedup.length ≤ Cr
  hsz : ∀ m u, π.expr = .sizeOf m u → π.frame = π.frame.instance.sizeFrame
  hfits : ∀ q, π.expr = .number q → Fits q
  hx : w.ctx.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u
  hcost : ∀ (R : Place → ARec) (gs : List Place), (∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) →
    (∀ ρ ∈ gs, Demands w π ρ) → ∀ fs, Reach (SK w.ctx R gs .values π) fs →
      TS.SideCost w.ctx (Memo.ofEntries (nodeEntries [] fs)) π
  hCost : ∀ (R : Place → ARec) (gs : List Place), (∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) →
    (∀ ρ ∈ gs, Demands w π ρ) → ∀ fs rs o, Reach (SK w.ctx R gs .values π) fs →
      stepRes w.ctx π (nodeEntries [] fs) = .done rs o →
        16 + 4 * max rs.dedup.length o.listLen + shapeCost π ≤ Cost
  hCostN : 16 + shapeCost π ≤ Cost

/-- A fold is not a `given`. -/
theorem foldOperands_not_given {c : Ctx} {π : Place} {πs : List Place}
    (h : foldOperands c π = some πs) : ∀ l fb, π.expr ≠ .given l fb := by
  intro l fb he
  simp [foldOperands, he] at h

/-- **The premise at `project` that does not depend on the heap**: that of the search, and a
member place for every instance the operand may be. -/
structure ProjectStatic (w : World) (Φ : Ir.Frame) (e : Expr) (lab : Nat) (ds : Finset Nat)
    (ty : Ty) (Cr Cost : Nat) : Prop where
  S : SearchStatic w ⟨Φ, .project e lab ds ty⟩ Cr Cost
  hmem : ∀ j, MayOut w ⟨Φ, e⟩ (.val (.inst j)) → ∃ ρ, memberPlace w.ctx.prog lab j = some ρ

/-- **The premise at `π` that does not depend on the heap**, by the expression at `π`: the counts
of the pinned positions at `unique`/`index`, the temporary room for typed rows at `lookup`;
`FoldStatic` at a fold; `SearchStatic` at a
searched rule; nothing at `and`/`or`. at `project` `ProjectStatic`, at `first`, `last`
and `map` `SearchStatic` (their premise `OtherPrem` comes from it, `otherPrem_of`); nothing at the
other body operators. The public entries construct the fixed-list search of `filter`, `sort`,
`sum` and `product` with `ew_loop`. -/
def StepStatic (w : World) (A : Annotations) (N : Nat) (Cr Cost Ck : Place → Nat) (π : Place) :
    Prop :=
  match π.expr with
  | .unique l | .index l => ∀ v ts, (∀ o, MayOut w ⟨π.frame,l⟩ o ↔ o = .val v) →
      v.asList? = some ts → keyedBill w ts ≤ Ck π
  | .lookup t _ => ∀ rows, MayOut w ⟨π.frame,t⟩ (.val (.keyed rows)) →
      ledgerB w A N + rows.length + 8 ≤ 2 ^ 64 - 1
  | .and _ | .or _ => True
  | .project e lab ds ty => ProjectStatic w π.frame e lab ds ty (Cr π) (Cost π)
  | .first _ | .last _ | .map .. => SearchStatic w π (Cr π) (Cost π)
  | .filter .. | .sort .. | .find .. | .any .. | .all .. | .sum .. | .product .. => True
  | .prim .. | .violate .. | .range .. | .member .. | .lower .. | .upper .. | .sizeOf .. =>
    ∃ πs, FoldStatic w π πs (Cr π) (Cost π)
  | _ => SearchStatic w π (Cr π) (Cost π)

/-! ## The premises of the rules from the ledger bound -/

theorem searchDr_mono {w : World} {π : Place} {m : Mode} {Cr Cr' Cost Cost' : Nat} (h1 : Cr ≤ Cr')
    (h2 : Cost ≤ Cost') : searchDr w π m Cr Cost ≤ searchDr w π m Cr' Cost' := by
  unfold searchDr
  have := Nat.mul_le_mul_left (asT w π m) (show Cost + 5 ≤ Cost' + 5 by omega)
  omega

/-- Only operand places can be demanded, even if a maker fails. -/
theorem fold_demand {w : World} {π q : Place} {ps : List Place}
    (fo : foldOperands w.ctx π = some ps) (d : Demands w π q) : q ∈ ps := by
  have hk := folded_of_operands fo
  obtain ⟨Φ,x⟩ := π
  change Folded x at hk
  cases d with
  | unit u =>
    obtain ⟨_,_,_,_,_,_,eq,_⟩ := u
    cases eq
    exact hk.elim
  | read h =>
    cases h with
    | step hs _ mem =>
      cases hs with
      | step st => rwa [step_reads_fold fo st] at mem
      | keys hx => rcases hx with ⟨h,-⟩ | ⟨h,-⟩ <;> cases h <;> exact hk.elim
      | _ => exact hk.elim
    | listOf hb | body hb | pick hb => cases x <;> first | exact hk.elim | cases hb
    | keyElem hx | keyPlace hx => rcases hx with rfl | rfl <;> exact hk.elim
    | element | supplied => exact hk.elim

theorem fold_nodes_le {w : World} {A : Annotations} {LL : Limits}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    {π : Place} {πs : List Place} {Cost : Nat}
    (E : AStepEnv w A LL ctx heap depths limit rr gs R) (hfin : {ρ | Demands w π ρ}.Finite)
    (hd : ∀ ρ ∈ gs, Demands w π ρ) (fo : foldOperands w.ctx π = some πs)
    (gate : FoldGate R π πs) :
    (foldEnv ctx heap w R gs π πs Cost).T ≤ foldNodes w π := by
  simp only [foldNodes,gate.1,Bool.false_eq_true,↓reduceIte]
  split
  · exact foldEnv_T_le_asT πs Cost E.hw E.hrr E.hA hfin hd
  change tsize (SK w.ctx R gs .values π) [] gs.length ≤ _
  refine LE.le.trans (tsize_le_treeSize (B := 1) gs.length [] ?_) ?_
  · intro fs q ws reach branch
    obtain ⟨_,mem,rfl,_⟩ := kindOf_branch (by simpa using branch)
    exact values_unary E mem (fold_notTop gate.2 q (fold_demand fo (hd q mem)))
  rw [treeSize_one]
  exact Nat.succ_le_succ (gs_le_asDem hfin E.hrr.1.2.1 hd)

/-- **`FoldRest` from the static premise and the ledger bound** (as `searchRest_of`). -/
theorem foldRest_of {w : World} {A : Annotations} {LL : Limits} {N : Nat}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    {π : Place} {πs : List Place} {Cr Cost : Nat}
    (E : AStepEnv w A LL ctx heap depths limit rr gs R) (hfin : {ρ | Demands w π ρ}.Finite)
    (hd : ∀ ρ ∈ gs, Demands w π ρ) (S : FoldStatic w π πs Cr Cost)
    (hplan : w.ctx.prog.queryRoom A N ≤ Room.roomCap) (hmax : Usize.max = 2 ^ 64 - 1)
    (hB : heap.cells.val.length + foldDr w π Cr Cost ≤ ledgerB w A N) :
    FoldRest w ctx heap rr gs R π πs Cost
      (heap.cells.val.length + foldGrowth R π πs (foldEnv ctx heap w R gs π πs Cost)) ∧
    foldGrowth R π πs (foldEnv ctx heap w R gs π πs Cost) ≤ foldDr w π Cr Cost := by
  have h55 : ledgerB w A N ≤ 2 ^ 55 := QueryLists.room_cells hplan
  set L := foldEnv ctx heap w R gs π πs Cost
  have hD := gs_le_asDem hfin E.hrr.1.2.1 hd
  have hlen := S.hlen
  have growth : foldGrowth R π πs L ≤ foldNodes w π * (Cost + 5) := by
    unfold foldGrowth
    split
    · rename_i gate
      exact Nat.mul_le_mul_right _ (fold_nodes_le E hfin hd S.hfo gate)
    exact Nat.zero_le _
  unfold foldDr at hB ⊢
  have h0 : suppliedCost w.ctx π = 0 := suppliedCost_of_not_given (foldOperands_not_given S.hfo)
  refine ⟨
    { hfo := S.hfo, hsz := S.hsz, hfits := S.hfits, hx := S.hx,
      hcost := S.hcost R gs E.hA hd,
      hCost := fun fs rs o hr hs => by rw [h0]; exact S.hCost R gs E.hA hd fs rs o hr hs,
      hCostN := by rw [h0]; exact S.hCostN,
      hroomL := fun gate => by
        have nodes : L.T ≤ foldNodes w π := fold_nodes_le E hfin hd S.hfo gate
        have bound := Nat.le_mul_of_pos_right (foldNodes w π) (show 0 < Cost + 5 by omega)
        exact { lim := by rw [foldGrowth,ite_eq_left gate]; exact le_rfl
                lim8 := by omega
                rep := by change L.T + 3 ≤ _; omega
                reads := Or.inr ⟨doneDom_stepRes rfl,
                  by show 0 + gs.length + πs.dedup.length + 2 ≤ _; omega⟩,
                fixed := by show 0 + gs.length + 2 ≤ _; omega,
                repLen := fun x hx => by
                  obtain ⟨ρ, -, hr⟩ := QuerySearch.forall₂_mem_left E.hrr.2 hx
                  have := repLen_le hr
                  omega },
      hLim := by omega, hroom := by omega }, by omega⟩

theorem andOrPlaces_length_le (Φ : Ir.Frame) (es : List Expr) :
    (andOrPlaces Φ es).length ≤ es.length := by
  have := ((nodup_eraseDups (es.map fun e => (⟨Φ, e⟩ : Place))).subperm
    (fun x hx => List.mem_eraseDups.mp hx)).length_le
  simpa [andOrPlaces] using this

/-- The search family: `RulePremG`'s premise of a searched rule from `SearchStatic`, the loop
holding the objects `Ob ⊇ givenOg w π`. -/
theorem premG_search {w : World} {A : Annotations} {LL : Limits} {N : Nat}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    {π : Place} {more : alloc.vec.Vec eval.outcome.Place} {Cr Cost D : Nat}
    {Ob : List RoomLedger.SObj}
    (E : AStepEnv w A LL ctx heap depths limit rr gs R) (hfin : {ρ | Demands w π ρ}.Finite)
    (hd : ∀ ρ ∈ gs, Demands w π ρ) (hplan : w.ctx.prog.queryRoom A N ≤ Room.roomCap)
    (hmax : Usize.max = 2 ^ 64 - 1) (S : SearchStatic w π Cr Cost)
    (hre : OutcomeReach.Reached w A π) (hel : ¬ π.IsElement) (hS : ∀ x ∈ givenOg w π, x ∈ Ob)
    (hdr : searchDr w π (modeOf π.expr) Cr Cost ≤ D)
    (hB : heap.cells.val.length + D + unheld ctx.program.exprs.nodes.val heap Ob ≤ ledgerB w A N)
    (hroom : ledgerB w A N + more.val.length + D + 2 ≤ Usize.max) :
    ∃ Cr Cost Lim, SearchRest w ctx heap rr gs R π more Cr Cost Lim Ob ∧
      (searchEnv ctx heap w R gs π Cr Cost Ob).T * (Cost + 5) ≤ D := by
  obtain ⟨h1, h2⟩ :=
    searchRest_of (more := more) E hfin hd S hre hel hS hplan hmax (by omega) (by omega)
  exact ⟨Cr, Cost, _, h1, by omega⟩

/-- The folds: `RulePremG`'s premise of a fold from `FoldStatic`. -/
theorem premG_fold {w : World} {A : Annotations} {LL : Limits} {N : Nat}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    {π : Place} {πs : List Place} {Cr Cost D : Nat}
    (E : AStepEnv w A LL ctx heap depths limit rr gs R) (hfin : {ρ | Demands w π ρ}.Finite)
    (hd : ∀ ρ ∈ gs, Demands w π ρ) (hplan : w.ctx.prog.queryRoom A N ≤ Room.roomCap)
    (hmax : Usize.max = 2 ^ 64 - 1) (S : FoldStatic w π πs Cr Cost)
    (hdr : foldDr w π Cr Cost ≤ D) (hB : heap.cells.val.length + D ≤ ledgerB w A N) :
    ∃ πs Cost Lim, FoldRest w ctx heap rr gs R π πs Cost Lim ∧
      foldGrowth R π πs (foldEnv ctx heap w R gs π πs Cost) ≤ D := by
  obtain ⟨h1, h2⟩ := foldRest_of E hfin hd S hplan hmax (by omega)
  exact ⟨πs, Cost, _, h1, by omega⟩

/-- `and`/`or`: `JunctionRest` and the growth from the ledger bound. -/
theorem premG_junction {w : World} {A : Annotations} {N : Nat} {heap : eval.heap.Heap}
    {Φ : Ir.Frame} {es : List Expr} {D : Nat}
    (hplan : w.ctx.prog.queryRoom A N ≤ Room.roomCap) (hmax : Usize.max = 2 ^ 64 - 1)
    (hdr : es.length + 1 ≤ D) (hB : heap.cells.val.length + D ≤ ledgerB w A N) :
    JunctionRest heap Φ es ∧ (andOrPlaces Φ es).length + 1 ≤ D := by
  have h55 : ledgerB w A N ≤ 2 ^ 55 := QueryLists.room_cells hplan
  have := andOrPlaces_length_le Φ es
  exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩

theorem keyedFunds {w : World} {A : Annotations} {LL : Limits} {N : Nat}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    {Φ : Ir.Frame} {x l : Expr} {b : Bool}
    {D : Nat}
    (E : AStepEnv w A LL ctx heap depths limit rr gs R)
    (hxb : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hgπ : GoodP w A ⟨Φ, x⟩)
    (hplan : w.ctx.prog.queryRoom A N ≤ Room.roomCap) (hmax : Usize.max = 2 ^ 64 - 1)
    {Ck : Nat}
    (hcount : ∀ v ts, (∀ o, MayOut w ⟨Φ,l⟩ o ↔ o = .val v) →
      v.asList? = some ts → keyedBill w ts ≤ Ck)
    (hdr : Ck ≤ D) (hB : heap.cells.val.length + D ≤ ledgerB w A N) :
    KeyedPrem w heap gs R Φ l ∧
    ∀ v ts, (∀ o, MayOut w ⟨Φ,l⟩ o ↔ o = .val v) → v.asList? = some ts →
      keyedListGrow w.ctx.prog (repOf (hideR gs R)) ts ≤ D := by
  have localBound : ∀ v ts, (∀ o, MayOut w ⟨Φ,l⟩ o ↔ o = .val v) →
      v.asList? = some ts → keyedLocal w.ctx.prog (repOf (hideR gs R)) ts ≤ D :=
    fun v ts pin hv => (keyed_local_le E ts).trans ((hcount v ts pin hv).trans hdr)
  have K : KeyedPrem w heap gs R Φ l := by
    refine keyedPrem_of_rooms E.H (keyed_hx hxb) hgπ E.hA E.hg hmax ?_
    intro hk v ts pin hv
    exact keyed_local_rooms hk ((Nat.add_le_add_left (localBound v ts pin hv) _).trans
      (hB.trans (room_cells hplan)))
  exact ⟨K,fun v ts pin hv => (keyedListGrow_le_local _ _ ts).trans (localBound v ts pin hv)⟩

/-- The actual read reps bound both the temporary work and the emitted cells
of a pinned list. No scan is performed on the Top path. -/
theorem premG_keyed {w : World} {A : Annotations} {LL : Limits}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {Φ : Ir.Frame} {x l : Expr} {b : Bool}
    {more : alloc.vec.Vec eval.outcome.Place} {D : Nat}
    (E : AStepEnv w A LL ctx heap depths limit rr gs R)
    (hxb : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, x⟩) (hgπ : GoodP w A ⟨Φ, x⟩)
    {Ck : Nat}
    (hcount : ∀ v ts, (∀ o, MayOut w ⟨Φ,l⟩ o ↔ o = .val v) →
      v.asList? = some ts → keyedBill w ts ≤ Ck)
    (hdr : Ck ≤ D) (hB : heap.cells.val.length + D + 2 ≤ Usize.max) :
    ∀ lI : Usize, ExprRep ctx.program.exprs.nodes.val lI.val l →
      KeyedPost ctx heap depths limit rr place lI more w gs ⟨Φ, x⟩ ∧
        KeyedErrPost ctx heap limit rr place lI more w ⟨Φ, x⟩ ∧
          KeyedGrow ctx heap limit rr place lI D ∧ KeyedDet ctx heap limit rr place lI w gs R Φ l := by
  intro lI hl
  have localBound : ∀ v ts, (∀ o, MayOut w ⟨Φ,l⟩ o ↔ o = .val v) →
      v.asList? = some ts → keyedLocal w.ctx.prog (repOf (hideR gs R)) ts ≤ D :=
    fun v ts pin hv => (keyed_local_le E ts).trans ((hcount v ts pin hv).trans hdr)
  have K : KeyedScan w gs R Φ l (KeyScanRoom w.ctx.prog heap (repOf (hideR gs R))) := by
    refine keyedScan_of_rooms E.H (keyed_hx hxb) hgπ E.hA E.hg ?_
    intro hk v ts pin hv
    have bound := localBound v ts pin hv
    have keys := keys_sum_le w.ctx.prog (repOf (hideR gs R)) ts
    have pool := Nat.le_mul_of_pos_left
      (ts.map fun t => (elemVals (repOf (hideR gs R)) t).length).sum hk
    have keyLimit := Nat.mul_le_mul_right ts.length (min_le_left (Room.κ w.ctx.prog) (2 ^ 20))
    unfold keyedLocal at bound
    rw [Nat.add_mul] at bound
    unfold KeyScanRoom
    rw [elemGrow_sum, elemReads_sum, Nat.mul_comm ts.length, Nat.add_mul]
    omega
  exact ⟨keyedPost_holds kdRaiseAllR_proof E hxb hp hl K,
    keyedErrPost_of_good kdRaiseAllR_proof E hxb hp hl K hgπ,
    keyedGrow_holds kdRaiseAllR_proof E hxb hp hl K (fun v ts pin hv =>
      (keyedListGrow_le_local _ _ ts).trans (localBound v ts pin hv)),
    keyedDet_holds kdRaiseAllR_proof E hxb hp hl K⟩

/-- Charge the unary lookup search and reuse the table's row values. -/
theorem premG_lookup {w : World} {A : Annotations} {LL : Limits} {N : Nat}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {Φ : Ir.Frame} {t : Expr} {ks : List Expr}
    {more : alloc.vec.Vec eval.outcome.Place} {Cr Cost Dx Ck : Place → Nat}
    (E : AStepEnv w A LL ctx heap depths limit rr gs R)
    (hd : ∀ ρ ∈ gs, Demands w ⟨Φ, .lookup t ks⟩ ρ)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, .lookup t ks⟩)
    (hgπ : GoodP w A ⟨Φ, .lookup t ks⟩)
    (hplan : w.ctx.prog.queryRoom A N ≤ Room.roomCap) (hmax : Usize.max = 2 ^ 64 - 1)
    (hcount : ∀ rows, MayOut w ⟨Φ,t⟩ (.val (.keyed rows)) →
      ledgerB w A N + rows.length + 8 ≤ 2 ^ 64 - 1)
    (hB : heap.cells.val.length + drAS w Cr Cost Dx Ck ⟨Φ, .lookup t ks⟩ ≤ ledgerB w A N)
    (hroom : ledgerB w A N + more.val.length + drAS w Cr Cost Dx Ck ⟨Φ, .lookup t ks⟩ + 2 ≤
      Usize.max) :
    LookupPost ctx heap depths limit rr place more w gs ⟨Φ, .lookup t ks⟩ ∧
      LookupErrPost ctx heap depths limit rr place more w ⟨Φ, .lookup t ks⟩ ∧
        LookupGrow ctx heap depths limit rr place more (drAS w Cr Cost Dx Ck ⟨Φ, .lookup t ks⟩) ∧
          LookupDet ctx heap depths limit rr place more gs R Φ t ks := by
  have hcells : heap.cells.val.length ≤ Room.H0 w.ctx.prog A N + Room.Hq w.ctx.prog A N := by
    show _ ≤ ledgerB w A N; omega
  have cells := hcells.trans (room_cells hplan)
  have charged := lookup_charged (more := more) E hp hgπ hd cells (by
    change ledgerB w A N + more.val.length + lookupBill ks + 2 ≤ Usize.max at hroom
    omega) hmax
  have keys := lookup_keys_le E.H hgπ
  have spec := lookup_read_spec (lookupEnv ctx heap w R gs Φ t ks) _ E.hn E.hw E.hcs E.hD E.hrr
    E.hA E.hsz hp.1 hp.2 E.hlimit
    (fun hnp hin o o' h h' => qWorld_pinned E.hW (E.hg _ hin) hnp h h')
    (lookupTab_of E.H hgπ E.hg) (fun _ rows h => by have := hcount rows h; omega)
    (by omega) (by omega) charged
  exact ⟨spec_mono spec (fun _ h => h.1),
    lookupErrPost_of_read (spec_mono spec fun _ h => ⟨h.1,h.2.1⟩),
    lookupGrow_of_read spec, spec_mono spec (fun _ h => h.2.2.2)⟩

/-- The rules whose premise is `OtherPrem`: `project`, the body operators, `first`, `last`. -/
def OtherRule : Expr → Prop
  | .project .. | .map .. | .filter .. | .sort .. | .find .. | .any .. | .all .. | .sum ..
  | .product .. | .first _ | .last _ => True
  | _ => False

/-- **The premise left at `project`, the body operators and `first`/`last`**: at a reached place
not an element, with the facts of the world (`AStepEnv`) and the ledger bound at `Dx π`, the premise
of its rule with its growth within `Dx π` (`RulePremG`). discharged at `project` and
`first`/`last` (`otherPrem_of`, `QueryAStepOther`) at `Dx = dxOf`; the body operators keep it
(`BodyPrem`). -/
def OtherPrem (ctx : eval.context.Ctx) (w : World) (A : Annotations) (N : Nat) (Dx : Place → Nat) :
    Prop :=
  ∀ (LL : Limits) (heap : eval.heap.Heap) (depths : eval.query.table.DepthTable) (limit : Usize)
    (reps : eval.query.astep.ReadReps) (gs : List Place) (R : Place → ARec)
    (p : eval.outcome.Place) (π : Place) (more : alloc.vec.Vec eval.outcome.Place),
    OtherRule π.expr → ¬ π.IsElement → OutcomeReach.Reached w A π →
    AStepEnv w A LL ctx heap depths limit reps gs R → (∀ ρ ∈ gs, Demands w π ρ) →
    PlaceRep ctx.program.exprs.nodes.val heap p π →
    heap.cells.val.length + Dx π ≤ ledgerB w A N →
    ledgerB w A N + more.val.length + Dx π + 2 ≤ Usize.max →
    RulePremG w A LL ctx heap depths limit reps gs R p π.frame π.expr more (Dx π) []

/-- **`AbstractStepSpecG` at `drAS`**: from the facts of the context (`AStepCtx`), a
plan within `roomCap` at `N`, the static premise of every reached place not an element
(`StepStatic`), and the premise left at `project`, the body operators and `first`/`last`
(`OtherPrem`). The objects of a `given` are `givenOg w π` (`searchStatic_hOb`). The
search of a rule holds the objects `S` the run is charged against (`premG_search`); every other
rule adds at most its cells whatever `S` (`AStepGrow.toS`). -/
theorem abstractStepSpecG_of {ctx : eval.context.Ctx} {w : World} {A : Annotations} {N : Nat}
    {Cr Cost Dx Ck : Place → Nat} (F : AStepCtx ctx w)
    (hplan : w.ctx.prog.queryRoom A N ≤ Room.roomCap) (hmax : Usize.max = 2 ^ 64 - 1)
    (hS : ∀ π, OutcomeReach.Reached w A π → ¬ π.IsElement → StepStatic w A N Cr Cost Ck π)
    (hO : OtherPrem ctx w A N Dx) :
    AbstractStepSpecG ctx.program.exprs.nodes.val ctx w A N (drAS w Cr Cost Dx Ck) (givenOg w) := by
  intro heap depths limit reps gs R p π more S hOS hrq hwr hw hcs hD hlimit hrr hA hd hp hre hBS
    hroom
  have hB : heap.cells.val.length + drAS w Cr Cost Dx Ck π ≤ ledgerB w A N := by omega
  obtain ⟨LL, E, DE⟩ := aStepEnv_of F hplan hrq hwr hw hcs hD hlimit hrr hA hd hre
    (by omega) hmax
  have hgπ : GoodP w A π := OutcomeReach.reached_good hre
  have hfin : {ρ | Demands w π ρ}.Finite := Demand.demands_finite DE hgπ
  by_cases unit : Fam.unit π.expr
  · have ne : ¬ π.IsElement := by
      rintro ⟨k,eq,-⟩
      rw [eq] at unit
      exact unit.elim
    have bill : drAS w Cr Cost Dx Ck π = unitDr w π (Cr π) (Cost π) := by
      obtain ⟨Φ,x⟩ := π
      cases x <;> first | exact unit.elim | rfl
    have stat : SearchStatic w π (Cr π) (Cost π) := by
      obtain ⟨Φ,x⟩ := π
      cases x <;> first | exact unit.elim | exact hS _ hre ne
    rw [bill] at hB hroom ⊢
    exact spec_mono (unit_abstract E hp hre unit ne hd hfin stat hplan hmax hB hroom)
      fun _ h => ⟨h.2.1.1,h.2.2.1.toS h.2.1.1.1,h.2.1.2,stepDone_of_astepDet hA h.2.2.2⟩
  by_cases pair : ListPair π.expr
  · have ne : ¬ π.IsElement := by
      rintro ⟨k,eq,-⟩
      rw [eq] at pair
      exact pair.elim
    have bill : drAS w Cr Cost Dx Ck π = pairDr w π (Cr π) (Cost π) := by
      obtain ⟨a,b,eq|eq⟩ := pair_form pair <;> simp [drAS,eq]
    have stat : SearchStatic w π (Cr π) (Cost π) := by
      have st := hS π hre ne
      obtain ⟨a,b,eq|eq⟩ := pair_form pair <;> simpa only [StepStatic,eq] using st
    rw [bill] at hB hroom ⊢
    exact spec_mono (pair_abstract E hp hre pair ne hd hfin stat hplan hmax hB hroom)
      fun _ h => ⟨h.2.1.1,h.2.2.1.toS h.2.1.1.1,h.2.1.2,stepDone_of_astepDet hA h.2.2.2⟩
  obtain ⟨Φ, x⟩ := π
  refine spec_mono (abstract_step_grow_spec (S := S) E hp hgπ fun hel => ?_) fun _ h =>
    ⟨h.1.1, h.2.1, h.1.2, stepDone_of_astepDet hA h.2.2⟩
  have hSx := hS _ hre hel
  have search : SearchStatic w ⟨Φ, x⟩ (Cr ⟨Φ, x⟩) (Cost ⟨Φ, x⟩) →
      searchDr w ⟨Φ, x⟩ (modeOf x) (Cr ⟨Φ, x⟩) (Cost ⟨Φ, x⟩) ≤ drAS w Cr Cost Dx Ck ⟨Φ, x⟩ →
      ∃ cr k Lim, SearchRest w ctx heap reps gs R ⟨Φ, x⟩ more cr k Lim S ∧
        (searchEnv ctx heap w R gs ⟨Φ, x⟩ cr k S).T * (k + 5) ≤
          drAS w Cr Cost Dx Ck ⟨Φ, x⟩ := fun St hdr =>
    premG_search (more := more) E hfin hd hplan hmax St hre hel hOS hdr hBS hroom
  have fold : (∃ πs, FoldStatic w ⟨Φ, x⟩ πs (Cr ⟨Φ, x⟩) (Cost ⟨Φ, x⟩)) →
      foldDr w ⟨Φ, x⟩ (Cr ⟨Φ, x⟩) (Cost ⟨Φ, x⟩) ≤ drAS w Cr Cost Dx Ck ⟨Φ, x⟩ →
      ∃ πs k Lim, FoldRest w ctx heap reps gs R ⟨Φ, x⟩ πs k Lim ∧
        foldGrowth R ⟨Φ, x⟩ πs (foldEnv ctx heap w R gs ⟨Φ, x⟩ πs k) ≤
          drAS w Cr Cost Dx Ck ⟨Φ, x⟩ := fun ⟨_, St⟩ hdr =>
    premG_fold E hfin hd hplan hmax St hdr hB
  cases x with
  | unique l =>
    exact premG_keyed E (Or.inl ⟨rfl, rfl⟩) hp hgπ hSx le_rfl (by
      have cap : ledgerB w A N ≤ 2 ^ 55 := room_cells hplan
      omega)
  | index l =>
    exact premG_keyed (b := true) E (Or.inr ⟨rfl, rfl⟩) hp hgπ hSx le_rfl (by
      have cap : ledgerB w A N ≤ 2 ^ 55 := room_cells hplan
      omega)
  | lookup t ks => exact premG_lookup E hd hp hgπ hplan hmax hSx hB hroom
  | and es => exact premG_junction hplan hmax le_rfl hB
  | or es => exact premG_junction hplan hmax le_rfl hB
  | project | map | filter | sort | find | any | all | sum | product | first | last =>
    refine hO LL heap depths limit reps gs R p _ more ?_ hel hre E hd hp hB hroom
    exact trivial
  | prim | violate | range | member | lower | upper | sizeOf => exact fold hSx le_rfl
  | binder => exact search hSx (by simp [drAS,hel,modeOf])
  | boolean | number | text | given | «self» | «name» | apply | choose | list => exact search hSx le_rfl
  | unit => exact (unit trivial).elim
  | append | top => exact (pair trivial).elim

end Lemma.Link.QueryAStep

namespace Lemma.Link.QueryTop

open Lemma.Link Lemma.Ir Lemma.Link.QueryAStep

/-- **`stepQ` in the additive room, against objects**: `AbstractStepSpecG` in the world of `query`
(`c.widening` on `ctx`), at `drAS` and the objects `givenOg`. -/
theorem abstractStepSpecG_query {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {N : Nat}
    {Cr Cost Dx Ck : Place → Nat} (F : CtxFacts ctx c)
    (hplan : (c.widening c.ann L).ctx.prog.queryRoom c.ann N ≤ Room.roomCap)
    (hmax : Usize.max = 2 ^ 64 - 1)
    (hS : ∀ π, OutcomeReach.Reached (c.widening c.ann L) c.ann π → ¬ π.IsElement →
      StepStatic (c.widening c.ann L) c.ann N Cr Cost Ck π)
    (hO : OtherPrem ctx (c.widening c.ann L) c.ann N Dx) :
    AbstractStepSpecG ctx.program.exprs.nodes.val ctx (c.widening c.ann L) c.ann N
      (drAS (c.widening c.ann L) Cr Cost Dx Ck) (givenOg (c.widening c.ann L)) :=
  abstractStepSpecG_of (aStepCtx_widening F c.ann L) hplan hmax hS hO

/-- **`stepM` in the additive room, against objects**: `AbstractStepSpecG` in the world of `must`
(`c.accepting` on `mustCtx ctx`), at `drAS` and the objects `givenOg`. -/
theorem abstractStepSpecG_must {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {N : Nat}
    {Cr Cost Dx Ck : Place → Nat} (F : CtxFacts ctx c)
    (hplan : (c.accepting c.ann L).ctx.prog.queryRoom c.ann N ≤ Room.roomCap)
    (hmax : Usize.max = 2 ^ 64 - 1)
    (hS : ∀ π, OutcomeReach.Reached (c.accepting c.ann L) c.ann π → ¬ π.IsElement →
      StepStatic (c.accepting c.ann L) c.ann N Cr Cost Ck π)
    (hO : OtherPrem (mustCtx ctx) (c.accepting c.ann L) c.ann N Dx) :
    AbstractStepSpecG ctx.program.exprs.nodes.val (mustCtx ctx) (c.accepting c.ann L) c.ann N
      (drAS (c.accepting c.ann L) Cr Cost Dx Ck) (givenOg (c.accepting c.ann L)) :=
  abstractStepSpecG_of (aStepCtx_accepting F c.ann L) hplan hmax hS hO

/-- **`stepQ` in the additive room** (`AbstractStepSpecA`, the ledger form): from
`abstractStepSpecG_query`, the objects `givenOg` charged as cells. -/
theorem abstractStepSpecA_query {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {N : Nat}
    {Cr Cost Dx Ck : Place → Nat} (F : CtxFacts ctx c)
    (hplan : (c.widening c.ann L).ctx.prog.queryRoom c.ann N ≤ Room.roomCap)
    (hmax : Usize.max = 2 ^ 64 - 1)
    (hS : ∀ π, OutcomeReach.Reached (c.widening c.ann L) c.ann π → ¬ π.IsElement →
      StepStatic (c.widening c.ann L) c.ann N Cr Cost Ck π)
    (hO : OtherPrem ctx (c.widening c.ann L) c.ann N Dx) :
    AbstractStepSpecA ctx.program.exprs.nodes.val ctx (c.widening c.ann L) c.ann N
      (fun π => drAS (c.widening c.ann L) Cr Cost Dx Ck π +
        (givenOg (c.widening c.ann L) π).length) :=
  abstractStepSpecA_of_G (abstractStepSpecG_query F hplan hmax hS hO)

/-- **`stepM` in the additive room** (`AbstractStepSpecA`): from `abstractStepSpecG_must`, the
objects `givenOg` charged as cells. -/
theorem abstractStepSpecA_must {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {N : Nat}
    {Cr Cost Dx Ck : Place → Nat} (F : CtxFacts ctx c)
    (hplan : (c.accepting c.ann L).ctx.prog.queryRoom c.ann N ≤ Room.roomCap)
    (hmax : Usize.max = 2 ^ 64 - 1)
    (hS : ∀ π, OutcomeReach.Reached (c.accepting c.ann L) c.ann π → ¬ π.IsElement →
      StepStatic (c.accepting c.ann L) c.ann N Cr Cost Ck π)
    (hO : OtherPrem (mustCtx ctx) (c.accepting c.ann L) c.ann N Dx) :
    AbstractStepSpecA ctx.program.exprs.nodes.val (mustCtx ctx) (c.accepting c.ann L) c.ann N
      (fun π => drAS (c.accepting c.ann L) Cr Cost Dx Ck π +
        (givenOg (c.accepting c.ann L) π).length) :=
  abstractStepSpecA_of_G (abstractStepSpecG_must F hplan hmax hS hO)

end Lemma.Link.QueryTop
