module

public import Proofs.Steps.GrowS1
public import Proofs.Query.QueryAStepAdd
public import Proofs.Query.RustSearchOneWit

/-! sl-run-20, job 3: **`OtherPrem` at `project` and at `first`/`last`, discharged.**

sl-run-19 showed that `OtherPrem` could not hold at a projection or at `first`/`last` whose operand
is not given: `ProjectRest` and `EndRest` bounded the record of the operand (and those of the member
places) for every `R`, while `AStepEnv` constrains `R` only at the places given. sl-run-20 guards
those rooms and growth bounds by the conditions under which the Rust reads the records (the operand
given: `abstract_member`, `end`; the member places given: `need_all`), and makes the rooms of the
joins come from the cells of the heap (`repRep_size_le_cells`: a rep of the heap has at most three
entries per cell), not from the sizes of the records joined. The reads the search keeps are places
of its memo (`DoneDom`), so their room is the places given, not `T * Cr`.

With those guards, the premise at `project` and at `first`/`last` comes from the static premise of
the search (`SearchStatic`, with the members of the operand at `project`: `ProjectStatic`) and the
ledger bound. The charge `dxOf` covers the search (`searchDr` for project and `endDr` for the
ends) and the witnesses of the record of the
operand (`asWit`), which bound its instances (`project` interns the member places of each) and its
lists (`first`/`last` interns two cells per list). Both are counts of the world: no record off the
places given enters them.

The body operators keep their premise (`BodyPrem`): `OtherPrem` restricted to them.
- `parts_le_asWit`: the instances and lists of an exact record are within `asWit`.
- `opInsts_le_asWit`, `opLists_le_asWit`: the guarded counts of the operand, within `asWit`.
- `premG_project`: `RulePremG` at `project` from `ProjectStatic` and the ledger bound.
- `endHyp_of`, `premG_end`: `RulePremG` at `first`/`last` from `SearchStatic` and the ledger bound.
- `otherPrem_of`: `OtherPrem` at `dxOf` from the static premises and `BodyPrem`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
open Lemma.Ir.QueryDepthW Lemma.Ir.Demand Lemma.Link.QuerySearch Lemma.Link.QueryLists

/-! ## The parts of the record of a place given -/

/-- **The instances and the lists of an exact record are within `asWit`**: they are values of its
parts, each once. -/
theorem parts_le_asWit {w : World} {ρ : Place} {a : ARec} (h : ARec.Rep w ρ a)
    (hnd : a.rep.parts.lists.Nodup ∧ a.rep.parts.insts.Nodup ∧ a.rep.parts.other.Nodup) :
    a.rep.parts.insts.length + a.rep.parts.lists.length ≤ asWit w ρ := by
  unfold asWit
  cases hr : a.rep with
  | single r => simp [ARep.parts, AParts.empty]
  | top p =>
    rw [hr] at hnd
    have := partVals_length h (Or.inl hr) hnd
    simp only [partVals, List.length_append, List.length_map] at this
    simp only [ARep.parts]
    omega
  | plain f p =>
    rw [hr] at hnd
    have := partVals_length h (Or.inr ⟨f, hr⟩) hnd
    simp only [partVals, List.length_append, List.length_map] at this
    simp only [ARep.parts]
    omega

theorem repLists_le_parts (r : ARep) : (repLists r).length ≤ r.parts.lists.length := by
  cases r <;> simp [repLists, ARep.parts]

/-- The parts of the record of a place given are within `asWit`. -/
theorem given_parts_le_asWit {w : World} {A : Annotations} {LL : Limits} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable} {limit : Usize}
    {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    (E : AStepEnv w A LL ctx heap depths limit rr gs R) {σ : Place} (hσ : σ ∈ gs) :
    (R σ).rep.parts.insts.length + (R σ).rep.parts.lists.length ≤ asWit w σ := by
  obtain ⟨r, hr⟩ := repRep_of_mem E.hrr hσ
  exact parts_le_asWit (E.hA σ hσ) (repRep_parts_nodup E.hw hr)

/-- **The instances of the operand that `project` reads**: within `asWit` of the operand. -/
theorem opInsts_le_asWit {w : World} {A : Annotations} {LL : Limits} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable} {limit : Usize}
    {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    (E : AStepEnv w A LL ctx heap depths limit rr gs R) (σ : Place) :
    opInsts gs R σ ≤ asWit w σ := by
  by_cases hσ : σ ∈ gs
  · rw [opInsts_of_mem hσ]
    have := given_parts_le_asWit E hσ
    omega
  · simp [opInsts, hσ]

/-- **The lists of the operand that `first`/`last` reads**: within `asWit` of the operand. -/
theorem opLists_le_asWit {w : World} {A : Annotations} {LL : Limits} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable} {limit : Usize}
    {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    (E : AStepEnv w A LL ctx heap depths limit rr gs R) (σ : Place) :
    opLists gs R σ ≤ asWit w σ := by
  by_cases hσ : σ ∈ gs
  · rw [opLists_of_mem hσ]
    have := given_parts_le_asWit E hσ
    have := repLists_le_parts (R σ).rep
    omega
  · simp [opLists, hσ]

/-! ## `project` -/

theorem givenOg_project {w : World} {Φ : Ir.Frame} {e : Expr} {lab : Nat} {ds : Finset Nat}
    {ty : Ty} : givenOg w ⟨Φ, .project e lab ds ty⟩ = [] := rfl

/-- **`RulePremG` at `project`** from `ProjectStatic` and the ledger bound at `D`, with the search
(`searchDr`) and the witnesses of the operand (`asWit`) within `D`. -/
theorem premG_project {w : World} {A : Annotations} {LL : Limits} {N : Nat}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    {Φ : Ir.Frame} {e : Expr} {lab : Nat} {ds : Finset Nat} {ty : Ty}
    {more : alloc.vec.Vec eval.outcome.Place} {Cr Cost D : Nat}
    (F : AStepCtx ctx w) (E : AStepEnv w A LL ctx heap depths limit rr gs R)
    (hfin : {ρ | Demands w ⟨Φ, .project e lab ds ty⟩ ρ}.Finite)
    (hd : ∀ ρ ∈ gs, Demands w ⟨Φ, .project e lab ds ty⟩ ρ)
    (hplan : w.ctx.prog.queryRoom A N ≤ Room.roomCap) (hmax : Usize.max = 2 ^ 64 - 1)
    (P : ProjectStatic w Φ e lab ds ty Cr Cost)
    (hre : OutcomeReach.Reached w A ⟨Φ, .project e lab ds ty⟩)
    (hel : ¬ Place.IsElement ⟨Φ, .project e lab ds ty⟩)
    (hdr : searchDr w ⟨Φ, .project e lab ds ty⟩ .pass Cr Cost + asWit w ⟨Φ, e⟩ ≤ D)
    (hB : heap.cells.val.length + D ≤ ledgerB w A N)
    (hroom : ledgerB w A N + more.val.length + D + 2 ≤ Usize.max) :
    RulePremG w A LL ctx heap depths limit rr gs R p Φ (.project e lab ds ty) more D [] := by
  have h55 : ledgerB w A N ≤ 2 ^ 55 := QueryLists.room_cells hplan
  have hng : ∀ l fb, (Expr.project e lab ds ty) ≠ .given l fb := fun _ _ h => by cases h
  obtain ⟨h1, h2⟩ := searchRest_of (Ob := []) (more := more) E hfin hd P.S hre hel
    (fun x hx => by rw [givenOg_project] at hx; exact hx) hplan hmax
    (by rw [unheld_nil, show modeOf (Expr.project e lab ds ty) = .pass from rfl]; omega)
    (by rw [show modeOf (Expr.project e lab ds ty) = .pass from rfl]; omega)
  have hD := gs_le_asDem hfin E.hrr.1.2.1 hd
  have hsd : searchDr w ⟨Φ, .project e lab ds ty⟩ .pass Cr Cost =
      asT w ⟨Φ, .project e lab ds ty⟩ .pass * (Cost + 5) + Cr +
        asDem w ⟨Φ, .project e lab ds ty⟩ := rfl
  have hI := opInsts_le_asWit E ⟨Φ, e⟩
  refine ⟨Cr, Cost, _, ⟨P.S.hx.resolve_right (by rintro ⟨m, u, h⟩; cases h), h1.hcost,
    fun fs rs o hr hs => h1.hCost hng fs rs o hr hs, h1.hCostN, h1.hCr, h1.hroom, h1.hLim,
    h1.hmore, E.hC.1, F.tables, Lemma.Machine.gvInternAt_of E.hn, P.hmem, fun hin => ?_,
    fun hin => ?_⟩, ?_⟩
  · rw [opInsts_of_mem hin] at hI
    have h2' := h2
    simp only [modeOf] at h2'
    omega
  · rw [opInsts_of_mem hin] at hI
    omega
  · have h2' := h2
    simp only [modeOf] at h2'
    omega

/-! ## `first` and `last` -/

theorem givenOg_end {w : World} {Φ : Ir.Frame} {first : Bool} {l : Expr} :
    givenOg w ⟨Φ, endX first l⟩ = [] := by
  cases first <;> rfl

theorem modeOf_end (first : Bool) (l : Expr) : modeOf (endX first l) = .pass := by
  cases first <;> rfl

/-- **`EndRest` from `SearchRest`**: the loop of the search of `first`/`last` in the mode `Pass`
(`LoopHyp`), as `search_part` builds it for a searched rule, at the search total over the family of
`first`/`last` (`SearchFam`). -/
theorem endHyp_of {w : World} {A : Annotations} {LL : Limits}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {Φ : Ir.Frame} {first : Bool} {l : Expr}
    {more : alloc.vec.Vec eval.outcome.Place} {Cr Cost Lim : Nat}
    (E : AStepEnv w A LL ctx heap depths limit rr gs R)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, endX first l⟩)
    (hgπ : GoodP w A ⟨Φ, endX first l⟩) (hel : ¬ Place.IsElement ⟨Φ, endX first l⟩)
    (B : SearchRest w ctx heap rr gs R ⟨Φ, endX first l⟩ more Cr Cost Lim []) :
    LoopHyp (searchEnv ctx heap w R gs ⟨Φ, endX first l⟩ Cr Cost) Lim ctx.program
      ctx.annotations ctx.tables ctx.request place .Pass rr limit := by
  have hfam : TS.SearchFam (endX first l) := by
    cases first
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))
  have hsize : ∀ mm u, (⟨Φ, endX first l⟩ : Place).expr = .sizeOf mm u →
      (⟨Φ, endX first l⟩ : Place).frame = (⟨Φ, endX first l⟩ : Place).frame.instance.sizeFrame ∧
      ∃ (D : Definition) (e : Expr),
        w.ctx.prog.definitions[(⟨Φ, endX first l⟩ : Place).frame.instance.definition]? = some D ∧
          D.size mm u = some e := by
    intro mm u he
    cases first <;> cases he
  have hTot := searchTotal_witnesses E.H (qWorld_rowsFixed E.hW) E.hA E.hg hgπ hel hfam
    (searched_mode _) hsize (R := R) (ps := gs)
  have hst : TS.SearchStep (modeOf (endX first l)) ⟨Φ, endX first l⟩ := by
    refine ⟨fun le => ⟨fun h => ?_, fun h => ?_⟩, fun hm => ?_⟩
    · cases first <;> cases h
    · cases first <;> cases h
    · rw [modeOf_end] at hm; cases hm
  exact
    { nodes := rfl
      wfe := E.hn
      raise := ⟨E.hC.1, E.hWf.1, E.hδ, E.hWf.2.2.2.2⟩
      modeEq := modeOf_end first l
      values := fun hv => by cases hv
      repsRep := E.hrr
      lim := E.hlimit
      wit := wit_of_ps witB_le
      reads := B.hCr
      room := B.hroom
      node := nodeOk_searchG (LL := LL) stepAtAll StepRefinesGrow.given_proof stepGrow_project stepGrow_nameBinder E.H E.hann
        (L := searchEnv ctx heap w R gs ⟨Φ, endX first l⟩ Cr Cost) (ctx := ctx) rfl rfl rfl rfl hp
        trivial B.hfits B.hx hTot E.hC E.hWf E.hR E.hδ B.hLim E.hA E.hg hgπ hst B.hcost B.hCost
        B.hCostN B.hOb }

/-- Given places use temporary read room. The tree pays for heap growth. Keep
the excess over the planner's record limit for arbitrary search inputs.
At an admitted end occurrence the entire demand fits that limit. -/
noncomputable def endDr (w : World) (π : Place) (Cr Cost : Nat) : Nat :=
  asT w π .pass * (Cost + 5) + Cr + (asDem w π - 2 ^ 56)

/-- The end loop pays the real search tree and two cells per operand witness. -/
theorem premG_end {w : World} {A : Annotations} {LL : Limits} {N : Nat}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {Φ : Ir.Frame} {first : Bool} {l : Expr}
    {more : alloc.vec.Vec eval.outcome.Place} {Cr Cost D : Nat}
    (E : AStepEnv w A LL ctx heap depths limit rr gs R)
    (hfin : {ρ | Demands w ⟨Φ, endX first l⟩ ρ}.Finite)
    (hd : ∀ ρ ∈ gs, Demands w ⟨Φ, endX first l⟩ ρ)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, endX first l⟩)
    (hplan : w.ctx.prog.queryRoom A N ≤ Room.roomCap) (hmax : Usize.max = 2 ^ 64 - 1)
    (S : SearchStatic w ⟨Φ, endX first l⟩ Cr Cost)
    (hre : OutcomeReach.Reached w A ⟨Φ, endX first l⟩)
    (hel : ¬ Place.IsElement ⟨Φ, endX first l⟩)
    (hdr : endDr w ⟨Φ, endX first l⟩ Cr Cost + 2 * asWit w ⟨Φ, l⟩ ≤ D)
    (hB : heap.cells.val.length + D ≤ ledgerB w A N)
    (hroom : ledgerB w A N + more.val.length + D + 2 ≤ Usize.max) :
    ∃ L Lim, EndRest w ctx heap limit rr gs R place Φ first l more L Lim ∧
      L.T * (L.Cost + 5) + 2 * opLists gs R ⟨Φ, l⟩ ≤ D := by
  have h55 : ledgerB w A N ≤ 2 ^ 55 := QueryLists.room_cells hplan
  have hgπ : GoodP w A ⟨Φ, endX first l⟩ := OutcomeReach.reached_good hre
  have hm := modeOf_end first l
  unfold endDr at hdr
  have visits := Nat.le_mul_of_pos_right (asT w ⟨Φ, endX first l⟩ .pass)
    (show 0 < Cost + 5 by omega)
  obtain ⟨h1, -⟩ := searchRest_of_machine (Ob := []) (more := more) E hfin hd S hre hel
    (fun x hx => by rw [givenOg_end] at hx; exact hx) hmax
    (by rw [unheld_nil,hm]; unfold searchDr; omega) (by rw [hm]; omega)
  have hD := gs_le_asDem hfin E.hrr.1.2.1 hd
  have tree := searchEnv_T_le_asT (Ob := []) Cr Cost E.hw E.hrr E.hA hfin hd
  rw [hm] at tree
  have growth := Nat.mul_le_mul_right (Cost + 5) tree
  have hL := opLists_le_asWit E ⟨Φ, l⟩
  refine ⟨searchEnv ctx heap w R gs ⟨Φ, endX first l⟩ Cr Cost, _,
    { hL0 := rfl, hLp := rfl, hLR := rfl, H := endHyp_of E hp hgπ hel h1, hfR0 := rfl,
      hfx := rfl, hOb := rfl, hmore := h1.hmore, hc := rfl, hS := rfl, hlim := rfl,
      hroom := fun hin => ?_ }, ?_⟩
  · have hl : (repLists (R ⟨Φ, l⟩).rep).length = opLists gs R ⟨Φ, l⟩ := (opLists_of_mem hin).symm
    show 6 * (heap.cells.val.length +
      (searchEnv ctx heap w R gs ⟨Φ, endX first l⟩ Cr Cost).T * (Cost + 5) +
        2 * (repLists (R ⟨Φ, l⟩).rep).length) + gs.length + 4 ≤ Usize.max
    omega
  · show (searchEnv ctx heap w R gs ⟨Φ, endX first l⟩ Cr Cost).T * (Cost + 5) +
      2 * opLists gs R ⟨Φ, l⟩ ≤ D
    omega


/-! ## The body operators (sl-run-21) -/

/-- A project reads its operand and at most one member. -/
theorem project_read_tail {c : Ctx} {M : Memo} {Φ : Ir.Frame} {e : Expr} {lab ds ty rs o}
    (hs : Step c M ⟨Φ, .project e lab ds ty⟩ rs o) :
    ∃ tl, rs = ⟨Φ, e⟩ :: tl ∧ tl.length ≤ 1 := by cases hs <;> exact ⟨_, rfl, by simp⟩

/-- An end reads its operand and at most the pending place of the selected thunk. -/
theorem end_read_tail (first : Bool) {c : Ctx} {M : Memo} {Φ : Ir.Frame} {l : Expr} {rs o}
    (hs : Step c M ⟨Φ, Lists.endExpr first l⟩ rs o) :
    ∃ tl, rs = ⟨Φ, l⟩ :: tl ∧ tl.length ≤ 1 := by
  rcases Lists.end_step_inv first hs with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl, _⟩ |
    ⟨_, _, _, rt, _, _, _, hf, rfl⟩
  · exact ⟨[], rfl, by simp⟩
  · exact ⟨[], rfl, by simp⟩
  · exact ⟨rt, rfl, Lists.forces_len_le hf⟩

/-- A map step reads exactly its operand. -/
theorem map_read_eq {c : Ctx} {M : Memo} {Φ : Ir.Frame} {l b : Expr} {rs o}
    (hs : Step c M ⟨Φ, .map l b⟩ rs o) : rs = [⟨Φ, l⟩] := by cases hs <;> rfl

/-- After the operand witness is chosen, a map cannot open another branch. -/
theorem map_children_leaf {c : Ctx} {R : Place → ARec} {gs : List Place} {m : Mode}
    {Φ : Ir.Frame} {l b : Expr} {q : Place} {ws : List Outcome}
    (ht : SearchTotal c ⟨Φ, .map l b⟩ (SK c R gs m ⟨Φ, .map l b⟩) [])
    (hb : SK c R gs m ⟨Φ, .map l b⟩ [] = .branch q ws) {i : Nat} (hi : i < ws.length) :
    (SK c R gs m ⟨Φ, .map l b⟩ [⟨q, ws, i⟩]).IsLeaf := by
  let K := SK c R gs m ⟨Φ, .map l b⟩
  have onlyOperand {fs : List LFrame} {p : Place} {vs : List Outcome}
      (hr : Reach K fs) (h : K fs = .branch p vs) :
      p = ⟨Φ, l⟩ ∧ Memo.ofEntries (nodeEntries [] fs) p = none := by
    obtain ⟨hn, -, -, -⟩ := kindOf_branch h
    obtain ⟨M, rs, o, -, hs, hm⟩ := stepRes_need hn (ht fs hr)
    have hrs := map_read_eq hs
    obtain ⟨hp, hmissing⟩ := firstMissing_some hm
    exact ⟨by simpa [hrs] using hp, hmissing⟩
  obtain ⟨rfl, -⟩ := onlyOperand (.nil []) hb
  have hreach := reach_snoc (.nil [] : Reach K []) hb hi
  change (K [⟨⟨Φ, l⟩, ws, i⟩]).IsLeaf
  cases hchild : K [⟨⟨Φ, l⟩, ws, i⟩] with
  | leaf => trivial
  | branch p vs =>
    obtain ⟨rfl, hnone⟩ := onlyOperand hreach hchild
    simp [nodeEntries, chosenE, List.getElem?_eq_getElem hi, Memo.ofEntries] at hnone

/-- A branching map visits the root and exactly one leaf per witness of its operand. -/
theorem map_tree_size {c : Ctx} {R : Place → ARec} {gs : List Place} {m : Mode}
    {Φ : Ir.Frame} {l b : Expr} {q : Place} {ws : List Outcome}
    (ht : SearchTotal c ⟨Φ, .map l b⟩ (SK c R gs m ⟨Φ, .map l b⟩) [])
    (hb : SK c R gs m ⟨Φ, .map l b⟩ [] = .branch q ws) (h : Nat) :
    tsize (SK c R gs m ⟨Φ, .map l b⟩) [] (h + 1) = 1 + ws.length := by
  rw [tsize_branch hb]
  congr 1
  simp only [List.nil_append]
  rw [sumBelow_congr (g' := fun _ => 1) (fun i hi =>
    tsize_leaf (map_children_leaf ht hb hi) h)]
  generalize ws.length = n
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumBelow, ih]

/-- The operand of a reached map has at most one witness in Pass mode. -/
theorem map_operand_witness {w : World} {A : Annotations} {Φ : Ir.Frame} {l b : Expr}
    (hre : OutcomeReach.Reached w A ⟨Φ, .map l b⟩) {a : ARec}
    (ha : ARec.Rep w ⟨Φ, l⟩ a) (hn : (partOuts a.rep.parts).Nodup)
    (hg : GoodP w A ⟨Φ, l⟩) :
    (witnesses w.ctx ⟨Φ, l⟩ a.rep .pass).length ≤ 1 := by
  obtain ⟨LL, H, -, hW⟩ := reached_hyp hre
  apply pass_wit_le_one ha hn (fun hnp _ _ h h' => qWorld_pinned hW hg hnp h h')
  intro _ v hm
  by_cases hr : v.Rigid
  · exact Or.inl hr
  right
  obtain ⟨d, Γ, ns, ann, hP⟩ := Family.good_placeTyW (OutcomeReach.reached_good hre)
  obtain ⟨_, hT⟩ := TS.typedP_of H hP (by simp [Expr.IsSizeOf])
  obtain ⟨E, _, hl, -⟩ := bodyOp_typed hT (show (Expr.map l b).bodyOp? = some (l, b) from rfl)
  obtain ⟨al, _, -, hal⟩ := TS.occ_operand H hP.1 (show (Expr.map l b).bodyOp? = some (l, b) from rfl)
  have hv := TS.mayOut_ok H hm v rfl hr d Γ ns al ⟨hal, hP.2⟩ (.list E) hl
  cases hv <;> exact ⟨_, rfl⟩

/-- A reached map visits at most one root and one child. -/
theorem asT_map_le_two {w : World} {A : Annotations} {Φ : Ir.Frame} {l b : Expr}
    (hre : OutcomeReach.Reached w A ⟨Φ, .map l b⟩) :
    asT w ⟨Φ, .map l b⟩ .pass ≤ 2 := by
  obtain ⟨LL, H, -, hW⟩ := reached_hyp hre
  refine csSup_le' ?_
  rintro _ ⟨R, gs, ⟨-, hA, hd, hn⟩, rfl⟩
  let K := SK w.ctx R gs .pass ⟨Φ, .map l b⟩
  have hg : ∀ p ∈ gs, GoodP w A p := fun p hp =>
    OutcomeReach.reached_good (OutcomeReach.reached_demand hre (hd p hp))
  have ht : SearchTotal w.ctx ⟨Φ, .map l b⟩ K [] :=
    searchTotal_witnesses H (qWorld_rowsFixed hW) hA hg (OutcomeReach.reached_good hre)
      map_notElement (Or.inl (Or.inr ⟨l, b, rfl⟩)) (fun h => nomatch h) (fun _ _ h => by cases h)
  change tsize K [] gs.length ≤ 2
  cases k : gs.length with
  | zero => simp [tsize]
  | succ n =>
    cases hk : K [] with
    | leaf => rw [tsize_leaf (by rw [hk]; trivial)]; decide
    | branch q ws =>
      obtain ⟨hneed, hq, rfl, -⟩ := kindOf_branch hk
      obtain ⟨M, rs, o, -, hs, hm⟩ := stepRes_need hneed (ht [] (.nil []))
      have hrs := map_read_eq hs
      obtain ⟨hmem, -⟩ := firstMissing_some hm
      obtain rfl : q = ⟨Φ, l⟩ := by simpa [hrs] using hmem
      rw [map_tree_size ht hk]
      have := map_operand_witness hre (hA _ hq) (partOuts_nodup_of_rec (hA _ hq) (hn _ hq)) (hg _ hq)
      omega

/-- **The length of the one list a place is pinned to**: a place with the one outcome `.val v`
whose list is `ts` has `ts.length` (`le_pinLen`); a place not pinned to a list has none (`0`). -/
noncomputable def pinLen (w : World) (ρ : Place) : Nat :=
  sSup {n | ∃ v ts, (∀ o, MayOut w ρ o ↔ o = .val v) ∧ v.asList? = some ts ∧ n = ts.length}

theorem le_pinLen {w : World} {ρ : Place} {v : Value} {ts : List Thunk}
    (hp : ∀ o, MayOut w ρ o ↔ o = .val v) (hv : v.asList? = some ts) :
    ts.length ≤ pinLen w ρ := by
  refine le_csSup ⟨ts.length, ?_⟩ ⟨v, ts, hp, hv, rfl⟩
  rintro n ⟨v', ts', hp', hv', rfl⟩
  have h := (hp (.val v')).mp ((hp' (.val v')).mpr rfl)
  cases h
  rw [hv] at hv'
  cases hv'
  exact le_rfl

/-- **The loop of the search of `map`** in the mode `Pass` (`LoopHyp`) from `SearchRest`, as
`endHyp_of` for `first`/`last`. -/
theorem mapHyp_of {w : World} {A : Annotations} {LL : Limits}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {Φ : Ir.Frame} {l e : Expr}
    {more : alloc.vec.Vec eval.outcome.Place} {Cr Cost Lim : Nat}
    (E : AStepEnv w A LL ctx heap depths limit rr gs R)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, .map l e⟩)
    (hgπ : GoodP w A ⟨Φ, .map l e⟩) (hel : ¬ Place.IsElement ⟨Φ, .map l e⟩)
    (B : SearchRest w ctx heap rr gs R ⟨Φ, .map l e⟩ more Cr Cost Lim []) :
    LoopHyp (searchEnv ctx heap w R gs ⟨Φ, .map l e⟩ Cr Cost) Lim ctx.program
      ctx.annotations ctx.tables ctx.request place .Pass rr limit := by
  have hfam : TS.SearchFam (Expr.map l e) := Or.inl (Or.inr ⟨l, e, rfl⟩)
  have hsize : ∀ mm u, (⟨Φ, .map l e⟩ : Place).expr = .sizeOf mm u →
      (⟨Φ, .map l e⟩ : Place).frame = (⟨Φ, .map l e⟩ : Place).frame.instance.sizeFrame ∧
      ∃ (D : Definition) (e' : Expr),
        w.ctx.prog.definitions[(⟨Φ, .map l e⟩ : Place).frame.instance.definition]? = some D ∧
          D.size mm u = some e' := by
    intro mm u he
    cases he
  have hTot := searchTotal_witnesses E.H (qWorld_rowsFixed E.hW) E.hA E.hg hgπ hel hfam
    (searched_mode _) hsize (R := R) (ps := gs)
  have hst : TS.SearchStep (modeOf (Expr.map l e)) ⟨Φ, .map l e⟩ := by
    refine ⟨fun le => ⟨fun h => ?_, fun h => ?_⟩, fun hm => ?_⟩
    · cases h
    · cases h
    · cases hm
  exact
    { nodes := rfl
      wfe := E.hn
      raise := ⟨E.hC.1, E.hWf.1, E.hδ, E.hWf.2.2.2.2⟩
      modeEq := rfl
      values := fun hv => by cases hv
      repsRep := E.hrr
      lim := E.hlimit
      wit := wit_of_ps witB_le
      reads := B.hCr
      room := B.hroom
      node := nodeOk_searchG (LL := LL) stepAtAll StepRefinesGrow.given_proof stepGrow_project stepGrow_nameBinder E.H E.hann
        (L := searchEnv ctx heap w R gs ⟨Φ, .map l e⟩ Cr Cost) (ctx := ctx) rfl rfl rfl rfl hp
        trivial B.hfits B.hx hTot E.hC E.hWf E.hR E.hδ B.hLim E.hA E.hg hgπ hst B.hcost B.hCost
        B.hCostN B.hOb }

/-- **`BodyRest` from its parts**: the growth `Hb` within the ledger bound and at least four cells
per element of the pinned operand and three more (`pinLen`), the size `Sz := 4 (|heap| + Hb)`
(the reps a body operator joins are reps of the heap, at most three entries per cell), and the
premises of the searches of `map` and of `elementwise`. -/
theorem bodyRest_mk {w : World} {A : Annotations} {LL : Limits} {N : Nat}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {lI : Usize} {Φ : Ir.Frame} {x l e : Expr}
    {more : alloc.vec.Vec eval.outcome.Place} {Lm : LoopEnv} {Lim Hb : Nat}
    (E : AStepEnv w A LL ctx heap depths limit rr gs R)
    (hplan : w.ctx.prog.queryRoom A N ≤ Room.roomCap) (hmax : Usize.max = 2 ^ 64 - 1)
    (hB : heap.cells.val.length + Hb ≤ ledgerB w A N)
    (hHb : ListBody x l e → 4 * pinLen w ⟨Φ, l⟩ + 3 ≤ Hb)
    (hMap : x = .map l e → MapPrem Lm Lim { ctx, reps := rr, limit } place w A LL
      ctx.program.exprs.nodes.val heap gs R ⟨Φ, x⟩ more Hb (4 * (heap.cells.val.length + Hb)))
    (hEw : EwX x l e → ∀ (vI : Usize) v ts, ValueRep ctx.program.exprs.nodes.val heap vI.val v →
      v.asList? = some ts → (∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) →
      EwPrem w A LL (atOf ctx { ctx, reps := rr, limit } place lI) ctx.program.exprs.nodes.val heap
        gs R Φ x l e vI v ts more Hb (4 * (heap.cells.val.length + Hb))) :
    BodyRest w A LL ctx heap limit rr gs R place lI Φ x l e more Lm Lim Hb
      (4 * (heap.cells.val.length + Hb)) := by
  have h55 : ledgerB w A N ≤ 2 ^ 55 := QueryLists.room_cells hplan
  exact
    { hE := ⟨E.hC.1, E.hWf.1, E.hδ, E.hWf.2.2.2.2⟩
      hroom := ⟨by rw [hmax]; omega, E.hcs⟩
      hMap := hMap
      hEw := hEw
      hFz := fun _ => ⟨by rw [hmax]; omega, by omega⟩
      hHb := fun hBody v ts hp hv => by have := le_pinLen hp hv; have := hHb hBody; omega
      hSz := by rw [hmax]; omega }

theorem ewX_not_map {x l e : Expr} (hX : EwX x l e) (b : Expr) : x ≠ .map l b := by
  rintro rfl
  rcases hX with h | ⟨_, h⟩ | ⟨_, h⟩ | h <;> cases h

theorem givenOg_map {w : World} {Φ : Ir.Frame} {l e : Expr} :
    givenOg w ⟨Φ, .map l e⟩ = [] := rfl

/-- The empty-memo map step adds no heap cells. Its sole child may materialize the list.
Each of the two visited nodes retains five cells of witness room. -/
noncomputable def mapDr (w : World) (π : Place) (Cr Cost : Nat) : Nat :=
  Cost + 10 + Cr + asDem w π

/-- **`RulePremG` at `map`** from `SearchStatic` and the ledger bound at `D`, with the root lookup
and the one possible materializing leaf within `D`. -/
theorem premG_map {w : World} {A : Annotations} {LL : Limits} {N : Nat}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {Φ : Ir.Frame} {l e : Expr}
    {more : alloc.vec.Vec eval.outcome.Place} {Cr Cost D : Nat}
    (E : AStepEnv w A LL ctx heap depths limit rr gs R)
    (hfin : {ρ | Demands w ⟨Φ, .map l e⟩ ρ}.Finite)
    (hd : ∀ ρ ∈ gs, Demands w ⟨Φ, .map l e⟩ ρ)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, .map l e⟩)
    (hplan : w.ctx.prog.queryRoom A N ≤ Room.roomCap) (hmax : Usize.max = 2 ^ 64 - 1)
    (S : SearchStatic w ⟨Φ, .map l e⟩ Cr Cost)
    (hre : OutcomeReach.Reached w A ⟨Φ, .map l e⟩)
    (hel : ¬ Place.IsElement ⟨Φ, .map l e⟩)
    (hdr : mapDr w ⟨Φ, .map l e⟩ Cr Cost ≤ D)
    (hB : heap.cells.val.length + D ≤ ledgerB w A N)
    (hroom : ledgerB w A N + more.val.length + D + 2 ≤ Usize.max) :
    RulePremG w A LL ctx heap depths limit rr gs R place Φ (.map l e) more D [] := by
  have hgπ : GoodP w A ⟨Φ, .map l e⟩ := OutcomeReach.reached_good hre
  have hm : modeOf (Expr.map l e) = .pass := rfl
  let Lm := searchEnv ctx heap w R gs ⟨Φ, .map l e⟩ Cr Cost
  have htwo := asT_map_le_two hre
  have hT : Lm.T ≤ 2 := (searchEnv_T_le_asT Cr Cost E.hw E.hrr E.hA hfin hd).trans htwo
  have h55 : ledgerB w A N ≤ 2 ^ 55 := QueryLists.room_cells hplan
  unfold mapDr at hdr
  have hcoarse := Nat.mul_le_mul_right (Cost + 5) htwo
  obtain ⟨h1, -⟩ := searchRest_of_machine (Ob := []) (more := more) E hfin hd S hre hel
    (fun x hx => by rw [givenOg_map] at hx; exact hx) hmax
    (by rw [unheld_nil, hm]; unfold searchDr; omega) (by rw [hm]; omega)
  have he : afterRootCharge Lm Lm.T ≤ D := by
    have h := Nat.mul_le_mul_right Cost (show Lm.T - 1 ≤ 1 by omega)
    change (Lm.T - 1) * Cost + Lm.T * 5 ≤ D
    omega
  intro lI _
  refine ⟨searchEnv ctx heap w R gs ⟨Φ, .map l e⟩ Cr Cost,
    heap.cells.val.length + (searchEnv ctx heap w R gs ⟨Φ, .map l e⟩ Cr Cost).T * (Cost + 5) +
      unheld ctx.program.exprs.nodes.val heap [], D, 4 * (heap.cells.val.length + D),
    bodyRest_mk (N := N) E hplan hmax hB (fun hb => (listBody_not_map hb ⟨e, rfl⟩).elim) (fun _ => ?_) (fun hX => ?_), le_rfl⟩
  · obtain ⟨a, b, hn⟩ : ∃ a b, ctx.program.exprs.nodes.val[place.expr.val]? = some (.Map a b) := by
      cases hp.2 with
      | map h _ _ => exact ⟨_, _, h⟩
    have hcharge : SearchCharge Lm ctx place (afterRootCharge Lm) :=
      afterRoot_searchCharge fun _ _ _ _ hm hs => Lists.step_map_empty_memo hn hm hs
    exact ⟨mapHyp_of E hp hgπ hel h1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, E.H,
      qWorld_rowsFixed E.hW, E.hg, hgπ, h1.hmore, ⟨by change Lm.T ≤ D; omega, afterRootCharge Lm, hcharge, he⟩,
      by change Lm.T ≤ 4 * (heap.cells.val.length + D); omega⟩
  · exact (ewX_not_map hX e rfl).elim

/-- **`RulePremG` at `find`, `any` and `all`**: no search of their own; four cells per element of
the pinned operand and three more within `D`. -/
theorem premG_findAnyAll {w : World} {A : Annotations} {LL : Limits} {N : Nat}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {Φ : Ir.Frame} {x l e : Expr}
    {more : alloc.vec.Vec eval.outcome.Place} {D : Nat}
    (hx : x = .find l e ∨ x = .any l e ∨ x = .all l e)
    (E : AStepEnv w A LL ctx heap depths limit rr gs R)
    (hplan : w.ctx.prog.queryRoom A N ≤ Room.roomCap) (hmax : Usize.max = 2 ^ 64 - 1)
    (hdr : 4 * pinLen w ⟨Φ, l⟩ + 3 ≤ D)
    (hB : heap.cells.val.length + D ≤ ledgerB w A N) :
    RulePremG w A LL ctx heap depths limit rr gs R place Φ x more D [] := by
  have hm : ∀ b, x ≠ .map l b := by
    intro b h; subst h; rcases hx with h | h | h <;> cases h
  have hew : ¬ EwX x l e := by
    rintro (h | ⟨_, h⟩ | ⟨_, h⟩ | h) <;> subst h <;> rcases hx with h | h | h <;> cases h
  have key : ∀ lI : Usize, ExprRep ctx.program.exprs.nodes.val lI.val l →
      ∃ Lm Lim Hb Sz, BodyRest w A LL ctx heap limit rr gs R place lI Φ x l e more Lm Lim Hb Sz ∧
        Hb ≤ D := fun lI _ =>
    ⟨searchEnv ctx heap w R gs ⟨Φ, x⟩ 0 0, 0, D, _,
      bodyRest_mk (Lm := searchEnv ctx heap w R gs ⟨Φ, x⟩ 0 0) (Lim := 0) E hplan hmax hB (fun _ => hdr)
        (fun h => (hm e h).elim) (fun h => (hew h).elim), le_rfl⟩
  rcases hx with rfl | rfl | rfl <;> exact key

/-- The internal fixed-list search contract used by `premG_ew`. At both public entries
`QueryAStep.ew_loop` constructs it from the planned room and machine word width. -/
def EwLoopPrem (ctx : eval.context.Ctx) (w : World) (A : Annotations) (N : Nat)
    (Dx : Place → Nat) : Prop :=
  ∀ (LL : Limits) (heap : eval.heap.Heap) (depths : eval.query.table.DepthTable) (limit : Usize)
    (reps : eval.query.astep.ReadReps) (gs : List Place) (R : Place → ARec)
    (p : eval.outcome.Place) (Φ : Ir.Frame) (x l e : Expr)
    (more : alloc.vec.Vec eval.outcome.Place),
    EwX x l e → OutcomeReach.Reached w A ⟨Φ, x⟩ →
    AStepEnv w A LL ctx heap depths limit reps gs R → (∀ ρ ∈ gs, Demands w ⟨Φ, x⟩ ρ) →
    PlaceRep ctx.program.exprs.nodes.val heap p ⟨Φ, x⟩ →
    heap.cells.val.length + Dx ⟨Φ, x⟩ ≤ ledgerB w A N →
    ledgerB w A N + more.val.length + Dx ⟨Φ, x⟩ + 2 ≤ Usize.max →
    ∀ lI : Usize, ExprRep ctx.program.exprs.nodes.val lI.val l →
    ∀ (vI : Usize) v ts, ValueRep ctx.program.exprs.nodes.val heap vI.val v →
      v.asList? = some ts → (∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) →
      EwPrem w A LL (atOf ctx { ctx, reps, limit } p lI) ctx.program.exprs.nodes.val heap
        gs R Φ x l e vI v ts more (Dx ⟨Φ, x⟩) (4 * (heap.cells.val.length + Dx ⟨Φ, x⟩))

/-- **`RulePremG` at `filter`, `sort`, `sum`, `product`** from `EwLoopPrem` at `D = Dx π`, with
four cells per element of the pinned operand and three more within `D`. -/
theorem premG_ew {w : World} {A : Annotations} {LL : Limits} {N : Nat}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {gs : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {Φ : Ir.Frame} {x l e : Expr}
    {more : alloc.vec.Vec eval.outcome.Place} {Dx : Place → Nat}
    (hX : EwX x l e) (E : AStepEnv w A LL ctx heap depths limit rr gs R)
    (hd : ∀ ρ ∈ gs, Demands w ⟨Φ, x⟩ ρ)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, x⟩)
    (hplan : w.ctx.prog.queryRoom A N ≤ Room.roomCap) (hmax : Usize.max = 2 ^ 64 - 1)
    (hre : OutcomeReach.Reached w A ⟨Φ, x⟩)
    (hdr : 4 * pinLen w ⟨Φ, l⟩ + 3 ≤ Dx ⟨Φ, x⟩)
    (hB : heap.cells.val.length + Dx ⟨Φ, x⟩ ≤ ledgerB w A N)
    (hroom : ledgerB w A N + more.val.length + Dx ⟨Φ, x⟩ + 2 ≤ Usize.max)
    (hEw : EwLoopPrem ctx w A N Dx) :
    ∀ lI : Usize, ExprRep ctx.program.exprs.nodes.val lI.val l →
      ∃ Lm Lim Hb Sz, BodyRest w A LL ctx heap limit rr gs R place lI Φ x l e more Lm Lim Hb Sz ∧
        Hb ≤ Dx ⟨Φ, x⟩ := fun lI hl =>
  ⟨searchEnv ctx heap w R gs ⟨Φ, x⟩ 0 0, 0, Dx ⟨Φ, x⟩, _,
    bodyRest_mk (Lm := searchEnv ctx heap w R gs ⟨Φ, x⟩ 0 0) (Lim := 0) E hplan hmax hB (fun _ => hdr)
      (fun h => (ewX_not_map hX e h).elim)
      (fun _ => hEw LL heap depths limit rr gs R place Φ x l e more hX hre E hd hp hB hroom lI hl),
    le_rfl⟩

/-! ## `OtherPrem` -/

/-- The project and end searches use at most two reads per step and seven cells per step
before the witness charge. Project also interns member places and the ends intern two cells
per operand witness. Map reads only its operand and pays the materializing step once.
The remaining operators use their pinned operand length and, for elementwise, `Db π`. -/
noncomputable def dxOf (w : World) (Cr Cost Db : Place → Nat) (π : Place) : Nat :=
  match π.expr with
  | .project e .. => searchDr w π .pass (min (Cr π) 2) 7 + asWit w ⟨π.frame, e⟩
  | .first l | .last l => endDr w π (min (Cr π) 2) 7 + 2 * asWit w ⟨π.frame, l⟩
  | .map _ _ => mapDr w π (min (Cr π) 1) (Cost π)
  | .filter l _ | .sort l _ _ | .sum l _ _ | .product l _ => Db π + (4 * pinLen w ⟨π.frame, l⟩ + 3)
  | .find l _ | .any l _ | .all l _ => 4 * pinLen w ⟨π.frame, l⟩ + 3
  | _ => 0

/-- At every done leaf the retained reads fit both the static count and the maximum
raw arity of a step. -/
theorem searchStatic_read_arity {w : World} {π : Place} {Cr Cost k : Nat}
    (S : SearchStatic w π Cr Cost) (hlen : ∀ M rs o, Step w.ctx M π rs o → rs.length ≤ k) :
    SearchStatic w π (min Cr k) Cost := by
  refine { S with hCr := ?_ }
  intro R gs ha hd fs rs o hr hk
  obtain ⟨M, -, -, hs, -⟩ := leaf_done_sound hr hk
  exact le_min (S.hCr R gs ha hd fs rs o hr hk) (rs.dedup_sublist.length_le.trans (hlen M rs o hs))

/-- The project and end search steps fit the seven-cell flat budget at every node. -/
theorem searchStatic_seven {w : World} {π : Place} {Cr Cost : Nat}
    (S : SearchStatic w π Cr Cost) (h : ∀ k, searchStepCost π k ≤ 7) :
    SearchStatic w π Cr 7 :=
  ⟨S.hfits, S.hx, S.hcost, fun _ _ _ _ _ _ _ _ _ _ => h _, ⟨fun _ => h _, le_rfl⟩, S.hCr⟩

theorem ProjectStatic.flat {w Φ e lab ds ty cr cost}
    (hSt : ProjectStatic w Φ e lab ds ty cr cost) :
    ProjectStatic w Φ e lab ds ty (min cr 2) 7 :=
  ⟨searchStatic_read_arity (searchStatic_seven hSt.S (fun k => (Nat.min_le_left 1 k).trans (by decide)))
    (fun _ _ _ hs => by obtain ⟨tl, rfl, ht⟩ := project_read_tail hs; simpa using ht), hSt.hmem⟩

/-- **`OtherPrem` at `dxOf`**: at `project`, `first`/`last` and `map` from the static premise
(`StepStatic`), at `find`, `any`, `all` from the ledger bound alone, at `filter`, `sort`, `sum`,
`product` from the loop of `elementwise` (`EwLoopPrem`). -/
theorem otherPrem_of {ctx : eval.context.Ctx} {w : World} {A : Annotations} {N : Nat}
    {Cr Cost Ck Db : Place → Nat} (F : AStepCtx ctx w)
    (hplan : w.ctx.prog.queryRoom A N ≤ Room.roomCap) (hmax : Usize.max = 2 ^ 64 - 1)
    (hS : ∀ π, OutcomeReach.Reached w A π → ¬ π.IsElement → StepStatic w A N Cr Cost Ck π)
    (hEw : EwLoopPrem ctx w A N (dxOf w Cr Cost Db)) :
    OtherPrem ctx w A N (dxOf w Cr Cost Db) := by
  intro LL heap depths limit reps gs R p π more hO hel hre E hd hp hB hroom
  have hgπ : GoodP w A π := OutcomeReach.reached_good hre
  obtain ⟨LL', -, DE, -⟩ := reached_hyp hre
  have hfin : {ρ | Demands w π ρ}.Finite := Demand.demands_finite DE hgπ
  have hSt := hS π hre hel
  obtain ⟨Φ, x⟩ := π
  cases x with
  | project e lab ds ty =>
    exact premG_project F E hfin hd hplan hmax
      hSt.flat
      hre hel le_rfl hB hroom
  | first l =>
    exact premG_end (first := true) E hfin hd hp hplan hmax
      (searchStatic_read_arity (searchStatic_seven hSt (fun k => (Nat.min_le_left 3 k).trans (by decide)))
        (fun _ _ _ hs => by obtain ⟨tl, rfl, ht⟩ := end_read_tail true hs; simpa using ht)) hre hel le_rfl hB hroom
  | last l =>
    exact premG_end (first := false) E hfin hd hp hplan hmax
      (searchStatic_read_arity (searchStatic_seven hSt (fun k => (Nat.min_le_left 3 k).trans (by decide)))
        (fun _ _ _ hs => by obtain ⟨tl, rfl, ht⟩ := end_read_tail false hs; simpa using ht)) hre hel le_rfl hB hroom
  | map l e =>
    exact premG_map E hfin hd hp hplan hmax
      (searchStatic_read_arity hSt (fun _ _ _ hs => by simp [map_read_eq hs])) hre hel le_rfl hB hroom
  | find l e => exact premG_findAnyAll (Or.inl rfl) E hplan hmax le_rfl hB
  | any l e => exact premG_findAnyAll (Or.inr (Or.inl rfl)) E hplan hmax le_rfl hB
  | all l e => exact premG_findAnyAll (Or.inr (Or.inr rfl)) E hplan hmax le_rfl hB
  | filter l e =>
    exact premG_ew (Or.inl rfl) E hd hp hplan hmax hre (Nat.le_add_left _ _) hB hroom hEw
  | sort l e d =>
    exact premG_ew (Or.inr (Or.inl ⟨d, rfl⟩)) E hd hp hplan hmax hre (Nat.le_add_left _ _) hB
      hroom hEw
  | sum l e ty =>
    exact premG_ew (Or.inr (Or.inr (Or.inl ⟨ty, rfl⟩))) E hd hp hplan hmax hre
      (Nat.le_add_left _ _) hB hroom hEw
  | product l e =>
    exact premG_ew (Or.inr (Or.inr (Or.inr rfl))) E hd hp hplan hmax hre (Nat.le_add_left _ _) hB
      hroom hEw
  | _ => exact hO.elim

/-- **`AbstractStepSpecG` at `drAS` with `Dx = dxOf`** (sl-run-21): from the facts of the context,
a plan within `roomCap`, the static premise of every reached place not an element (`StepStatic`,
which holds the premises of `project`, `first`/`last` and `map`), and the loop of `elementwise`
(`EwLoopPrem`). -/
theorem abstractStepSpecG_dx {ctx : eval.context.Ctx} {w : World} {A : Annotations} {N : Nat}
    {Cr Cost Ck Db : Place → Nat} (F : AStepCtx ctx w)
    (hplan : w.ctx.prog.queryRoom A N ≤ Room.roomCap) (hmax : Usize.max = 2 ^ 64 - 1)
    (hS : ∀ π, OutcomeReach.Reached w A π → ¬ π.IsElement → StepStatic w A N Cr Cost Ck π)
    (hEw : EwLoopPrem ctx w A N (dxOf w Cr Cost Db)) :
    AbstractStepSpecG ctx.program.exprs.nodes.val ctx w A N
      (drAS w Cr Cost (dxOf w Cr Cost Db) Ck) (givenOg w) :=
  abstractStepSpecG_of F hplan hmax hS (otherPrem_of F hplan hmax hS hEw)

end Lemma.Link.QueryAStep

namespace Lemma.Link.QueryTop

open Lemma.Link Lemma.Ir Lemma.Link.QueryAStep

/-- **`stepQ` against objects at `dxOf`**: `AbstractStepSpecG` in the world of `query`. -/
theorem abstractStepSpecG_queryDx {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {N : Nat}
    {Cr Cost Ck Db : Place → Nat} (F : CtxFacts ctx c)
    (hplan : (c.widening c.ann L).ctx.prog.queryRoom c.ann N ≤ Room.roomCap)
    (hmax : Usize.max = 2 ^ 64 - 1)
    (hS : ∀ π, OutcomeReach.Reached (c.widening c.ann L) c.ann π → ¬ π.IsElement →
      StepStatic (c.widening c.ann L) c.ann N Cr Cost Ck π)
    (hEw : EwLoopPrem ctx (c.widening c.ann L) c.ann N (dxOf (c.widening c.ann L) Cr Cost Db)) :
    AbstractStepSpecG ctx.program.exprs.nodes.val ctx (c.widening c.ann L) c.ann N
      (drAS (c.widening c.ann L) Cr Cost (dxOf (c.widening c.ann L) Cr Cost Db) Ck)
      (givenOg (c.widening c.ann L)) :=
  abstractStepSpecG_dx (aStepCtx_widening F c.ann L) hplan hmax hS hEw

/-- **`stepM` against objects at `dxOf`**: `AbstractStepSpecG` in the world of `must`. -/
theorem abstractStepSpecG_mustDx {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {N : Nat}
    {Cr Cost Ck Db : Place → Nat} (F : CtxFacts ctx c)
    (hplan : (c.accepting c.ann L).ctx.prog.queryRoom c.ann N ≤ Room.roomCap)
    (hmax : Usize.max = 2 ^ 64 - 1)
    (hS : ∀ π, OutcomeReach.Reached (c.accepting c.ann L) c.ann π → ¬ π.IsElement →
      StepStatic (c.accepting c.ann L) c.ann N Cr Cost Ck π)
    (hEw : EwLoopPrem (mustCtx ctx) (c.accepting c.ann L) c.ann N
      (dxOf (c.accepting c.ann L) Cr Cost Db)) :
    AbstractStepSpecG ctx.program.exprs.nodes.val (mustCtx ctx) (c.accepting c.ann L) c.ann N
      (drAS (c.accepting c.ann L) Cr Cost (dxOf (c.accepting c.ann L) Cr Cost Db) Ck)
      (givenOg (c.accepting c.ann L)) :=
  abstractStepSpecG_dx (aStepCtx_accepting F c.ann L) hplan hmax hS hEw

end Lemma.Link.QueryTop
