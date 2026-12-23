module
public import Proofs.Query.DirectOperators
public import Proofs.Machine.ReadsRoom

public import Proofs.Query.RustSearchLeavesF
public import Proofs.Query.RustSearchModes
public import Proofs.StepRefinesAll
public import Proofs.Steps.CursorFinal

/-! **`search` at a place of a world** (`SearchAt`): the context, the heap, the sets of outcomes given
(each standing for the exact record of its place), the place searched, the mode, and the entries
fixed in the memo, each a witness of the exact record of its place (`FixOk`).

- `node_witF`: the memo of a node is a memo of witnesses.
- `SearchAt.total`: every node has a step of the rule over an extension of its memo
  (`witnesses_ext_step`).
- `SearchAt.nodeOk`: what the node gives (`NodeOk`), from the refinement of every rule.
- `SearchAt.search`: `search` gives `SearchPost` of its tree.
- `SearchAt.ok`: an `Ok` is `SearchOkF`, and no leaf misses a place. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.Lists Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Machine
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Lemma.Link.WorldEnsure (Fit)
open Classical

variable {w : Late.World} {A : Annotations}

/-! ## The entries fixed -/

/-- The entries fixed in the memo of a search: one for each place, each a witness of the exact record
of a good place. -/
structure FixOk (w : Late.World) (A : Annotations) (R : Place → ARec) (m : Mode) (F : List Entry) :
    Prop where
  nodup : (F.map (·.place)).Nodup
  recs : ∀ e ∈ F, Late.ARec.Rep w e.place (R e.place)
  good : ∀ e ∈ F, Late.GoodP w A e.place
  wit : ∀ e ∈ F, e.outcome ∈ witnesses w.ctx e.place (R e.place).rep m

theorem fixOk_nil (w : Late.World) (A : Annotations) (R : Place → ARec) (m : Mode) : FixOk w A R m [] :=
  ⟨List.nodup_nil, by simp, by simp, by simp⟩

/-- **The memo of a node is a memo of witnesses** of the places fixed and of places of `ps`. -/
theorem node_witF {R : Place → ARec} {ps : List Place} {m : Mode} {F : List Entry}
    (hF : FixOk w A R m F) {S : List Entry → SRes} {fs : List LFrame}
    (hr : Reach (kindOf w.ctx R ps m S F) fs) :
    WitMemo w.ctx R m (F.map (·.place) ++ ps) (Memo.ofEntries (nodeEntries F fs)) ∧
      ∀ ρ x, Memo.ofEntries (nodeEntries F fs) ρ = some x → ρ ∈ F.map (·.place) ++ ps := by
  have hfr := reachFrom_frames hr
  have key : ∀ ρ x, Memo.ofEntries (nodeEntries F fs) ρ = some x →
      ρ ∈ F.map (·.place) ++ ps ∧ x ∈ witnesses w.ctx ρ (R ρ).rep m := by
    intro ρ x hx
    cases hn : Memo.ofEntries F ρ with
    | some y =>
      have hy : Memo.ofEntries (nodeEntries F fs) ρ = some y := ofEntries_append_some hn
      rw [hx] at hy
      cases hy
      obtain ⟨e, he, rfl, rfl⟩ := Lemma.Link.Lists.kd_ofEntries_exists hn
      exact ⟨List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩), hF.wit e he⟩
    | none =>
      obtain ⟨f, hf, rfl, hfx⟩ := ofEntries_chosen (ofEntries_append_none hn hx)
      refine ⟨List.mem_append_right _ (hfr f hf).1, ?_⟩
      rw [← (hfr f hf).2.1]
      exact List.mem_of_getElem? hfx
  exact ⟨fun ρ _ x hx => (key ρ x hx).2, fun ρ x hx => (key ρ x hx).1⟩

/-! ## The search -/

/-- The witnesses of a rep are the ids of its parts and at most three more. -/
theorem witnesses_len {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {r : eval.query.table.Rep} {C : ARep} (h : RepRep nodes heap r C) (c : Ctx) (ρ : Place)
    (m : Mode) : (witnesses c ρ C m).length ≤ 3 + repLen r := by
  have parts : ∀ {p : eval.query.table.Parts} {q : AParts}, PartsRep nodes heap p q →
      (partOuts q).length = partsLen p := by
    intro p q hp
    rw [← (parts_outcomes hp).length_eq]
    simp only [List.length_map, List.length_append, partsLen]
  cases r <;> cases C <;> simp only [RepRep] at h
  · have := parts h
    cases m <;> simp only [witnesses, List.length_cons, repLen] <;> omega
  · cases m <;> simp only [witnesses, List.length_singleton] <;> omega
  · have := parts h.2
    cases m <;> simp only [witnesses, List.length_append, repLen] <;> first
      | omega
      | (split <;> simp only [List.length_cons, List.length_nil] <;> omega)

/-- The loop of a search: at most half the indices there are for the witnesses of one place. -/
noncomputable def loopAt (nodes : List ir.program.Node) (heap : eval.heap.Heap) (c : Ctx)
    (R : Place → ARec) (ps : List Place) (π : Place) (m : Mode) (fixedR : List eval.outcome.Entry)
    (F : List Entry) : LoopEnv where
  nodes := nodes
  heap0 := heap
  c := c
  R := R
  ps := ps
  m := m
  S := stepRes c π
  fixedR := fixedR
  fixedL := F
  B := Usize.max / 2

/-- What is known of the paths that a value supplied for the `given` searched names, in the memo of
the entries fixed. -/
def GivenKnown (nodes : List ir.program.Node) (heap : eval.heap.Heap) (c : Ctx) (π : Place)
    (F : List Entry) (known : eval.given.KnownPaths) : Prop :=
  ∀ l fb rv, π.expr = .given l fb → π.frame.instance.argument l = none →
    c.req (π.frame.instance.path ++ [.label l]) = some rv → ReqStepRoom rv ∧
    ∀ D m, c.prog.definitions[π.frame.instance.definition]? = some D → D.member l = some m →
      KnownRep nodes heap c (Memo.ofEntries F) (Shape c π.frame.instance.definition l m.ty rv)
        known rv ∧ ReadBudget heap known rv

/-- **The world of a set of outcomes given**: the context and the heap, and the sets given, each
the rep of the exact record of a good place. -/
structure RepsAt (w : Late.World) (A : Annotations) (look : eval.query.astep.Look)
    (heap : eval.heap.Heap) (ps : List Place) (R : Place → ARec) : Prop where
  env : Follow.Env w A look.ctx heap
  rows : TS.RowsFixed w
  reps : ReadRepsRep look.ctx.program.exprs.nodes.val heap look.reps ps R
  recs : ∀ ρ ∈ ps, Late.ARec.Rep w ρ (R ρ)
  goods : ∀ ρ ∈ ps, Late.GoodP w A ρ
  repLen : ∀ x ∈ look.reps.reps.val, 3 + repLen x ≤ Usize.max / 2
  psLen : ps.length ≤ Usize.max / 4

/-- A place that `abstract_step` searches. -/
structure PlaceAt (w : Late.World) (A : Annotations) (nodes : List ir.program.Node)
    (heap : eval.heap.Heap) (place : eval.outcome.Place) (π : Place) : Prop where
  rep : PlaceRep nodes heap place π
  good : Late.GoodP w A π
  el : ¬ π.IsElement
  size : ∀ mm u, π.expr = .sizeOf mm u → π.frame = π.frame.instance.sizeFrame ∧
    ∃ (D : Definition) (e : Expr), w.ctx.prog.definitions[π.frame.instance.definition]? = some D ∧
      D.size mm u = some e

/-- **A search**: the sets given, the place, the mode in which its rule reads, and the entries fixed. -/
structure SearchAt (w : Late.World) (A : Annotations) (look : eval.query.astep.Look)
    (heap : eval.heap.Heap) (ps : List Place) (R : Place → ARec) (place : eval.outcome.Place)
    (π : Place) (mode : eval.query.astep.Mode) (fixedR : List eval.outcome.Entry)
    (F : List Entry) : Prop extends RepsAt w A look heap ps R,
      PlaceAt w A look.ctx.program.exprs.nodes.val heap place π where
  fam : TS.SearchFam π.expr
  step : TS.SearchStep (modeOf' mode) π
  fix : FixOk w A R (modeOf' mode) F
  fixRep : List.Forall₂ (EntryRep look.ctx.program.exprs.nodes.val heap) fixedR F
  fixLen : F.length ≤ heapRoom
  /-- The outcomes that a step of `unique` or `index` over witnesses reads have room. -/
  keyed : ∀ le, (π.expr = .unique le ∨ π.expr = .index le) → ∀ M, ExtOf F M →
    (∀ x, M ⟨π.frame, le⟩ = some x →
      x ∈ witnesses w.ctx ⟨π.frame, le⟩ (R ⟨π.frame, le⟩).rep (modeOf' mode)) →
    ∀ v ts rs os, M ⟨π.frame, le⟩ = some (.val v) → v.asList? = some ts →
      Keys w.ctx M ts rs os → os.length ≤ heapRoom
  known : GivenKnown look.ctx.program.exprs.nodes.val heap w.ctx π F look.reps.followed.known
  /-- A search for values only reads no place whose set is `Top`. -/
  values : mode = .Values → ∀ M rs o, ExtOf F M → Step w.ctx M π rs o → ∀ ρ ∈ rs,
    Memo.ofEntries F ρ = none → ρ ∈ ps → ∀ q, (R ρ).rep ≠ .top q

theorem RepsAt.mono {look : eval.query.astep.Look} {heap heap' : eval.heap.Heap} {ps : List Place}
    {R : Place → ARec} (h : RepsAt w A look heap ps R)
    (hk : Kept look.ctx.program.exprs.nodes.val heap heap') : RepsAt w A look heap' ps R :=
  ⟨h.env.mono hk.1 hk.2.1 hk.2.2, h.rows, readRepsRep_mono hk.1 h.reps, h.recs, h.goods, h.repLen,
    h.psLen⟩

theorem PlaceAt.mono {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {place : eval.outcome.Place} {π : Place} (h : PlaceAt w A nodes heap place π)
    (he : HeapExtends heap heap') : PlaceAt w A nodes heap' place π :=
  ⟨Lemma.Link.HeapSpec.heapExtends_place he h.rep, h.good, h.el, h.size⟩

/-- What is known of paths is kept when the heap and the memo grow. -/
theorem knownRep_mono {nodes : List ir.program.Node} {h h' : eval.heap.Heap} {c : Ctx} {M M' : Memo}
    {F : Prop} {known : eval.given.KnownPaths} {rv : ReqVal}
    (hk : KnownRep nodes h c M F known rv) (he : HeapExtends h h') (hM : M.Le M') :
    KnownRep nodes h' c M' F known rv := by
  intro k hn
  obtain ⟨q, i, kp, a1, a2, a3, a4, a5, a6, a7⟩ := hk k hn
  refine ⟨q, i, kp, Lemma.Link.HeapSpec.pathRep_mono he a1, a2, a3, Lemma.Link.HeapSpec.pathRep_mono he a4, PathsSpec.ClassRep.mono he a5, a6,
    fun hF => ?_⟩
  have a7 := a7 hF
  cases hc : kp.class with
  | Made =>
    rw [hc] at a7
    obtain ⟨j, I, rs, b1, b2, b3, b4⟩ := a7
    exact ⟨j, I, rs, b1, b2.mono hM, gv_instanceRep_ext he b3, placesMono he b4⟩
  | Pending b lb =>
    rw [hc] at a7
    obtain ⟨j, q', I, rs, b1, b0, b2, b3, b4⟩ := a7
    exact ⟨j, q', I, rs, b1, Lemma.Link.HeapSpec.pathRep_mono he b0, b2.mono hM, gv_instanceRep_ext he b3, placesMono he b4⟩
  | Wrong => trivial

theorem knownReadsRoom_mono {h h' : eval.heap.Heap} {known : eval.given.KnownPaths} {rv : ReqVal}
    (hk : ReadBudget h known rv) (he : HeapExtends h h') : ReadBudget h' known rv := by
  obtain ⟨ns, h8, h9⟩ := hk
  refine ⟨ns, h8.imp fun _ _ hx => ?_, h9⟩
  obtain ⟨q, kp, a1, a2, a3⟩ := hx
  exact ⟨q, kp, Lemma.Link.HeapSpec.pathRep_mono he a1, a2, a3⟩

theorem GivenKnown.mono {nodes : List ir.program.Node} {h h' : eval.heap.Heap} {c : Ctx} {π : Place}
    {F F' : List Entry} {known : eval.given.KnownPaths} (hk : GivenKnown nodes h c π F known)
    (he : HeapExtends h h') (hF : (Memo.ofEntries F).Le (Memo.ofEntries F')) :
    GivenKnown nodes h' c π F' known := fun l fb rv h1 h2 h3 =>
  ⟨(hk l fb rv h1 h2 h3).1, fun D m hD hm =>
    ⟨knownRep_mono ((hk l fb rv h1 h2 h3).2 D m hD hm).1 he hF,
      knownReadsRoom_mono ((hk l fb rv h1 h2 h3).2 D m hD hm).2 he⟩⟩

namespace SearchAt

variable {look : eval.query.astep.Look} {heap : eval.heap.Heap} {ps : List Place}
  {R : Place → ARec} {place : eval.outcome.Place} {π : Place} {mode : eval.query.astep.Mode}
  {fixedR : List eval.outcome.Entry} {F : List Entry}

/-- The loop of the search. -/
noncomputable abbrev loop (_ : SearchAt w A look heap ps R place π mode fixedR F) : LoopEnv :=
  loopAt look.ctx.program.exprs.nodes.val heap w.ctx R ps π (modeOf' mode) fixedR F

/-- The records of the places fixed and given are exact. -/
theorem allRecs (P : SearchAt w A look heap ps R place π mode fixedR F) :
    ∀ ρ ∈ F.map (·.place) ++ ps, Late.ARec.Rep w ρ (R ρ) := by
  intro ρ hρ
  rcases List.mem_append.mp hρ with h | h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact P.fix.recs e he
  · exact P.recs ρ h

theorem allGood (P : SearchAt w A look heap ps R place π mode fixedR F) :
    ∀ ρ ∈ F.map (·.place) ++ ps, Late.GoodP w A ρ := by
  intro ρ hρ
  rcases List.mem_append.mp hρ with h | h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact P.fix.good e he
  · exact P.goods ρ h

/-- **Every node has a step of the rule over an extension of its memo.** -/
theorem total (P : SearchAt w A look heap ps R place π mode fixedR F) :
    SearchTotal w.ctx π (SKF w.ctx R ps (modeOf' mode) π F) F := by
  intro fs hr
  obtain ⟨hW, hdom⟩ := node_witF P.fix hr
  obtain ⟨rs, o, h, hd⟩ := TS.witnesses_ext_step P.env.fam P.rows hW hdom P.allRecs P.allGood
    P.good P.el P.fam P.step P.size
  exact ⟨TS.extend w.ctx _, rs, o, fun x v hx => TS.extend_of w.ctx hx, h, hd⟩

/-- The places of the memo of a node are each there once. -/
theorem nodeLe (fs : List LFrame) : (Memo.ofEntries F).Le (Memo.ofEntries (nodeEntries F fs)) :=
  fun _ _ h => ofEntries_append_some h

/-- The parts of the expression of the place are within the items that a step can go through. -/
theorem parts (P : SearchAt w A look heap ps R place π mode fixedR F) :
    π.expr.parts.length ≤ stepRoom := by
  obtain ⟨d, Γ, a, hP⟩ := good_placeTyW P.good
  exact parts_room P.env.rep (occ_hasExpr hP.1)

/-- **What the rule needs at a node**, when `rule_room` has checked its room. -/
theorem nodeEnv (P : SearchAt w A look heap ps R place π mode fixedR F) {fs : List LFrame}
    {heap' : eval.heap.Heap} {memo : eval.outcome.Memo} (hre : Reach P.loop.K fs)
    (hk : Kept P.loop.nodes P.loop.heap0 heap')
    (hME : MemoEntriesRep P.loop.nodes heap' memo (nodeEntries P.loop.fixedL fs))
    (hnd : ((nodeEntries P.loop.fixedL fs).map (·.place)).Nodup)
    (hroom : RuleRoomOk (nodeEntries P.loop.fixedL fs) π heap') :
    StepEnv look.ctx heap' w.ctx memo (nodeEntries F fs) ∧
      StepSide w.ctx (Memo.ofEntries (nodeEntries F fs)) π ∧
      TS.SideCost w.ctx (Memo.ofEntries (nodeEntries F fs)) π := by
  have E' := P.env.mono hk.1 hk.2.1 hk.2.2
  obtain ⟨d, Γ, a, hP⟩ := good_placeTyW P.good
  obtain ⟨hW, hdom⟩ := node_witF P.fix hre
  have hcost : TS.SideCost w.ctx (Memo.ofEntries (nodeEntries F fs)) π :=
    cost_of_rule_room hME hk.2.2 P.env.rep hroom (occ_hasExpr hP.1)
  have hraw : TS.SideRaw w.ctx (Memo.ofEntries (nodeEntries F fs)) π := fun le hle =>
    P.keyed le hle _ (nodeLe fs) fun x hx => hW _ (hdom _ _ hx) _ hx
  obtain ⟨hEnv, hSide⟩ := TS.witnesses_stepReady P.env.fam P.env.ann E'.ctxRep E'.wf
    (.of_fits P.env.rep) P.env.delta hME hroom.1 hk.2.2 hnd hW hdom P.allRecs P.allGood
    P.good P.step hcost hraw
  exact ⟨hEnv, hSide, hcost⟩

/-- **The rule that runs at a node** refines the rule of the Lean, when `rule_room` has checked its
room. -/
theorem nodeBody (P : SearchAt w A look heap ps R place π mode fixedR F) {fs : List LFrame}
    {heap' : eval.heap.Heap} {memo : eval.outcome.Memo} (hre : Reach P.loop.K fs)
    (hk : Kept P.loop.nodes P.loop.heap0 heap')
    (hME : MemoEntriesRep P.loop.nodes heap' memo (nodeEntries P.loop.fixedL fs))
    (hnd : ((nodeEntries P.loop.fixedL fs).map (·.place)).Nodup) :
    RuleRoomOk (nodeEntries P.loop.fixedL fs) π heap' →
      Lists.StepBody P.loop.nodes P.loop.c (nodeEntries P.loop.fixedL fs) π
        (nodeRun look heap' memo place) heap' ∧
      TS.SideCost P.loop.c (Memo.ofEntries (nodeEntries P.loop.fixedL fs)) π := by
  have E' := P.env.mono hk.1 hk.2.1 hk.2.2
  have hp' : PlaceRep look.ctx.program.exprs.nodes.val heap' place π :=
    Lemma.Link.HeapSpec.heapExtends_place hk.1 P.rep
  obtain ⟨d, Γ, a, hP⟩ := good_placeTyW P.good
  have hhas := occ_hasExpr hP.1
  have hfits : ∀ q, π.expr = .number q → Fits q := by
    intro q hq
    obtain ⟨T, hT⟩ := infra.occTyped w.ctx A d Γ π.expr a P.env.fam.hyp.setup hP.1
      (by rw [hq]; simp [Expr.IsSizeOf])
    exact typed_number_fits hT q hq
  intro hroom
  obtain ⟨hEnv, hSide, hcost⟩ := nodeEnv P hre hk hME hnd hroom
  refine ⟨?_, hcost⟩
  obtain ⟨n, hn⟩ := Lemma.Link.ExprRep.node hp'.2
  by_cases hg : ∃ l fb, π.expr = .given l fb
  · obtain ⟨l, fb, hl⟩ := hg
    obtain ⟨lu, fbu, hgn⟩ : ∃ lu fbu, look.ctx.program.exprs.nodes.val[place.expr.val]? =
        some (.Given lu fbu) := by
      have := hp'.2
      rw [hl] at this
      cases this <;> exact ⟨_, _, by assumption⟩
    unfold nodeRun
    rw [hgn]
    exact stepRefines.2.2.2.2.1 look.ctx heap' w.ctx memo _ place π look.reps.followed.known l fb lu
      fbu ⟨hEnv, hp', hfits, hhas, hSide⟩ hl hgn
      fun rv h1 h2 => by
        obtain ⟨fit,known⟩ := (P.known.mono hk.1 (nodeLe fs)) l fb rv hl h1 h2
        refine ⟨fit,fun D m hD hm => ?_⟩
        obtain ⟨paths,budget⟩ := known D m hD hm
        exact ⟨paths,budget.room⟩
  · have hrun : nodeRun look heap' memo place =
        eval.steps.step look.ctx heap' memo place 0#usize := by
      unfold nodeRun
      split
      · rename_i l fb h
        obtain ⟨l', fb', h', -⟩ := exprRep_given_node hp'.2 h
        exact (hg ⟨l', fb', h'⟩).elim
      · rfl
    rw [hrun]
    exact stepAny stepRefines look.ctx heap' w.ctx memo _ place π hEnv hp'
      (fun h => hg (by cases hx : π.expr <;> rw [hx] at h <;> first | exact ⟨_, _, rfl⟩ | exact h.elim))
      hfits hhas hSide

/-- **The cursor of a step**: at a node that a step led to, the rule gives from the cursor of that step
what it gives from the start. -/
theorem cursor (P : SearchAt w A look heap ps R place π mode fixedR F) {fs : List LFrame}
    {heap' : eval.heap.Heap} {memo : eval.outcome.Memo} {k : Usize} (h : NodeAt P.loop fs heap' memo)
    (hc : Came P.loop look place heap' memo k) :
    eval.query.astep.concrete_step look heap' memo place k =
      eval.query.astep.concrete_step look heap' memo place 0#usize := by
  rcases hc with rfl | ⟨fs0, heap0, heap1, memo0, q, h0, hst, hx, hpre⟩
  · rfl
  have E' := P.env.mono h.kept.1 h.kept.2.1 h.kept.2.2
  have hp0 : PlaceRep look.ctx.program.exprs.nodes.val heap0 place π := Lemma.Link.HeapSpec.heapExtends_place h0.kept.1 P.rep
  have hp' : PlaceRep look.ctx.program.exprs.nodes.val heap' place π := Lemma.Link.HeapSpec.heapExtends_place h.kept.1 P.rep
  obtain ⟨n, hn⟩ := Lemma.Link.ExprRep.node hp'.2
  obtain ⟨⟨u0, hr0⟩, hrun⟩ := nodeRun_of_need hn hst
  have room : ∀ {fs heap' memo}, NodeAt P.loop fs heap' memo → ∀ u,
      eval.query.table.rule_room look.ctx heap' memo place = .ok (.Ok u) →
      RuleRoomOk (nodeEntries P.loop.fixedL fs) π heap' := by
    intro fs heap' memo h u hu
    have E := P.env.mono h.kept.1 h.kept.2.1 h.kept.2.2
    obtain ⟨r, hr, hrp⟩ := spec_imp_exists (table_rule_room_spec (ctx := look.ctx) E.wf.1.1 h.kept.2.1
      h.memo h.nodup (Lemma.Link.HeapSpec.heapExtends_place h.kept.1 P.rep) P.parts)
    rw [hu] at hr
    obtain rfl := Result.ok_injective hr
    exact hrp
  have hE0 := (nodeEnv P h0.reach h0.kept h0.memo h0.nodup (room h0 _ hr0)).1
  rw [concrete_step_from hn, concrete_step_from hn]
  obtain ⟨r, hr, -⟩ := spec_imp_exists (table_rule_room_spec (ctx := look.ctx) E'.wf.1.1 h.kept.2.1
    h.memo h.nodup hp' P.parts)
  rw [hr, bind_ok, bind_ok]
  cases r with
  | Err e => rfl
  | Ok u =>
  have hE := (nodeEnv P h.reach h.kept h.memo h.nodup (room h _ hr)).1
  dsimp only
  congr 1
  unfold nodeRun at hrun
  unfold nodeRunFrom
  split at hrun
  · rename_i l fb hg
    exact givenCursorAt_proof place l fb _ π q k hE0 hp0 hg hrun hx hpre hE
  · rename_i hg
    exact Cursor.cursor_core givenCursorAt_proof
      (.need (.start _ _) hE0 hp0 hrun hx hpre) _ hE

/-- **What a node of the search gives.** -/
theorem nodeOk (P : SearchAt w A look heap ps R place π mode fixedR F) :
    NodeOk P.loop look place := by
  intro fs heap' memo hre hk hME hnd
  have E' := P.env.mono hk.1 hk.2.1 hk.2.2
  exact nodeResult_of_body (π := π) rfl E'.wf.1.1 rfl hk.2.1 (Lemma.Link.HeapSpec.heapExtends_place hk.1 P.rep) hME hnd
    (P.total fs hre) hk.2.2 P.parts (P.nodeBody hre hk hME hnd)

/-- The witnesses of a place given are at most the ids of its rep and three more. -/
theorem witBound (P : SearchAt w A look heap ps R place π mode fixedR F) : WitBound P.loop := by
  refine wit_of_ps fun ρ hρ => ?_
  obtain ⟨r, hr, hrep⟩ := Lemma.Ir.FFold.forall₂_right_mem P.reps.2 hρ
  exact (witnesses_len hrep _ _ _).trans (P.repLen r hr)

theorem hyp (P : SearchAt w A look heap ps R place π mode fixedR F) :
    LoopHyp P.loop look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request place
      mode look.reps where
  nodes := rfl
  wfe := P.env.wf.1.1
  raise := ⟨P.env.ctxRep.1, P.env.wf.1, P.env.delta, P.env.wf.2.2.2.2⟩
  modeEq := rfl
  values := by
    intro hm fs πq hre hq hps
    obtain ⟨M', rs, o, hext, hs, hfm⟩ := stepRes_need hq (P.total fs hre)
    obtain ⟨hin, hnone⟩ := firstMissing_some hfm
    exact P.values hm M' rs o (extOf_prefix hext) hs πq hin (node_none_fixed hnone) hps
  repsRep := P.reps
  wit := P.witBound
  branching := le_rfl
  fixed := by
    have h1 := P.fixRep.length_eq
    have h2 := P.fixLen
    have h3 := P.psLen
    have : 4294967295 ≤ Usize.max := by scalar_tac
    show fixedR.length + ps.length + 2 ≤ Usize.max
    omega
  repLen := fun x hx => (P.repLen x hx).trans (Nat.div_le_self _ _)
  node := P.nodeOk
  cursor := P.cursor

/-- **`search`** over the tree of the place. -/
theorem search (P : SearchAt w A look heap ps R place π mode fixedR F)
    (fixed : Slice eval.outcome.Entry) (hfx : fixed.val = fixedR)
    (more : alloc.vec.Vec eval.outcome.Place) (hmore : more.val.length ≤ heapRoom) :
    Lemma.Link.QueryLists.directSearch heap look place mode fixed more ⦃ SearchPost P.loop more ⦄ :=
  search_spec P.hyp fixed more hfx P.env.wf.2.2.1 P.env.small P.fixRep P.fix.nodup hmore

/-- **An `Ok` of the search**: no leaf misses a place, and the outcomes and the reads gathered are
those of the steps over memos of witnesses that have the entries fixed. -/
theorem ok (P : SearchAt w A look heap ps R place π mode fixedR F)
    {more more' : alloc.vec.Vec eval.outcome.Place} {heap' : eval.heap.Heap}
    {g : eval.query.astep.Gathered} (h : SearchPost P.loop more (.Ok g, heap', more')) :
    Kept look.ctx.program.exprs.nodes.val heap heap' ∧ more' = more ∧
      SearchOkF look.ctx.program.exprs.nodes.val w R (modeOf' mode) F π heap' g ∧
      ∀ fs q, Reach (SKF w.ctx R ps (modeOf' mode) π F) fs →
        SKF w.ctx R ps (modeOf' mode) π F fs ≠ .leaf (.miss q) := by
  obtain ⟨hk, hm, hf, hnm, a, rs, any, hg, hex, hrd, hany⟩ := h
  have hnm' := no_miss_of_missed hnm
  have he : g.any = any := hg.2.2
  subst he
  refine ⟨hk, hm, ⟨hf, a, rs, hg, ?_, ?_, ?_⟩, hnm'⟩
  · exact exact_congr (clo_congr (leaves_witOutF P.recs P.el P.total hnm')) hex
  · intro ρ
    rw [hrd ρ]
    exact leaves_witReadF P.recs P.el P.total hnm' ρ
  · rw [hany]
    exact exists_congr (leaves_witOutF P.recs P.el P.total hnm')

end SearchAt

end Lemma.Link.QuerySearch
