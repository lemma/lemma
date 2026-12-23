module
public import Proofs.Query.DirectOperators

public import Proofs.Query.SizeRuns

/-! **The size of one step of the search** (`step_size`): what the refinement of the rule says of the
cells, for a rule that reads and gives at most `W` places and elements. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Link.QuerySearch Lemma.Ir Lemma.Ir.AbsStep Lemma.Machine Classical
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Lemma.Link.QueryTable Lemma.Link.HeapSpec Lemma.Link.MemoSpec

theorem listLen_of_asList {x : Value} {ts : List Thunk} (hx : x.asList? = some ts) : (Outcome.val x).listLen = ts.length := by
  cases x <;> simp only [Value.asList?, Option.some.injEq, reduceCtorEq] at hx <;> subst hx <;>
    simp [Outcome.listLen]

theorem outLen_le {ns : List ir.program.Node} {h : eval.heap.Heap} {o : eval.outcome.Outcome}
    {o' : Outcome} (ho : OutcomeRep ns h o o') : outLen h.cells.val o ≤ o'.listLen := by
  cases ho with
  | violation => exact Nat.zero_le _
  | @val v x hv =>
    obtain ⟨r, hr, hp⟩ := Lemma.Proofs.spec_imp_exists (Lists.list_len_spec h v x hv)
    have hn := (eval_cells_list_len h v).out hr
    cases hx : x.asList? with
    | some ts =>
      rw [hx] at hp
      cases r with
      | none => exact hp.elim
      | some n =>
        have := hn n rfl
        rw [listLen_of_asList hx]
        change listLen _ _ ≤ _
        have : n.val = ts.length := hp
        omega
    | none =>
      cases hv <;> simp only [Value.asList?, reduceCtorEq] at hx <;>
        simp_all [outLen, listLen, cellLen]

/-- **The size of a step.** -/
theorem step_size {ns : List ir.program.Node} {look : eval.query.astep.Look} {c : Ctx}
    {place : eval.outcome.Place} {π : Place} (hnodes : look.ctx.program.exprs.nodes.val = ns)
    (hwe : WfExprs ns) {es : List Entry} {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
    (hw : WfHeap ns heap) (hp : PlaceRep ns heap place π) (hME : MemoEntriesRep ns heap memo es)
    (hnd : (es.map (·.place)).Nodup) (hparts : π.expr.parts.length ≤ stepRoom)
    (hB : RuleRoomOk es π heap → Lists.StepBody ns c es π (nodeRun look heap memo place) heap)
    {k : Nat} (hW : ∀ rs o, Step c (Memo.ofEntries es) π rs o →
      16 + 4 * (rs.length + o.listLen) + (suppliedCost c π + shapeCost π) ≤ k)
    (ha : ∀ a b, π.expr = .append a b → operandLen es ⟨π.frame, a⟩ + operandLen es ⟨π.frame, b⟩ ≤ k)
    (hk : 16 + (suppliedCost c π + shapeCost π) ≤ k) :
    Post (eval.query.astep.concrete_step look heap memo place 0#usize) (StepSize heap memo k) := by
  subst hnodes
  obtain ⟨n, hn⟩ := Lemma.Link.ExprRep.node hp.2
  have hlen : memo.entries.val.length = es.length := hME.1.length_eq
  have h8 : stepRoom ≤ heapRoom := by omega
  rw [concrete_step_eq hn]
  refine post_bind (P := fun r => match r with
    | .Ok _ => RuleRoomOk es π heap
    | .Err h => Full (heap.cells.val.length + memo.entries.val.length + k)) ?_ ?_
  · unfold eval.query.table.rule_room
    refine post_bind (post_spec (rule_room_spec hwe hw hME hnd hp hparts)) ?_
    rintro (_ | s) hr
    · exact post_ok.mpr hr
    · refine post_ok.mpr ?_
      rcases hr.2 with h | h | ⟨a, b, he, h⟩
      · exact Full.mono (a := heap.cells.val.length) (by unfold Full; omega) (by omega)
      · exact Full.mono (a := es.length) h (by omega)
      · exact Full.mono (Full.mono (a := _) h (ha a b he)) (by omega)
  rintro (_ | e) hr
  swap
  · exact post_ok.mpr ⟨(Grew.refl _).mono (Nat.zero_le _), fun _ _ => hr, trivial⟩
  obtain ⟨hs, -⟩ := hB hr
  unfold nodeRoomed roomed
  refine post_bind (P := fun x => Grew heap k x.2 ∧ match x.1 with
    | .Done rs o => rs.val.length ≤ k ∧ outLen x.2.cells.val o ≤ k
    | .Need _ _ => True) ?_ ?_
  · rw [post_iff]
    rintro ⟨s, heap'⟩ e
    obtain ⟨h1, -, -, h4⟩ := hs s heap' e
    cases s with
    | Done rs o =>
      obtain ⟨⟨rs', o', hd⟩, h5⟩ := h4
      obtain ⟨h6, h7⟩ := h5 rs' o' hd
      have w1 := hW rs' o' h6
      have := (List.dedup_sublist rs').length_le
      have := hd.1.length_eq
      have := outLen_le hd.2
      exact ⟨⟨h1.1, by dsimp only; omega⟩, by omega, by dsimp only; omega⟩
    | Need q c => exact ⟨⟨h1.1, by have := h4.2; dsimp only; omega⟩, trivial⟩
  rintro ⟨s, heap'⟩ ⟨hg, hd⟩
  dsimp only at hg hd
  simp only [uncurry_apply_pair]
  unfold eval.query.table.room
  refine post_bind (P := fun r => OnStop r (Full (heap'.cells.val.length))) ?_ ?_
  · refine post_bind (post_spec (room_spec _)) ?_
    rintro (_ | s) hr
    · exact post_ok.mpr trivial
    · refine post_ok.mpr fun _ _ => ?_
      have : heapRoom < heap'.cells.val.length := hr.2
      unfold Full
      omega
  rintro (_ | e) hr
  · exact post_ok.mpr ⟨hg, trivial, hd⟩
  · exact post_ok.mpr ⟨hg, StopOf.mono hr fun h => h.mono (by have := hg.2; omega), trivial⟩

/-! ## A whole search -/

variable {w : Late.World} {w₀ : World} {A : Annotations} {S : Start}

/-- Bounds of what the rules of a world do: what the runs of a rule add together, what a rule reads and
gives in a run, the elements of a list that it is followed with, and what it makes by its size. -/
structure RuleBounds (w₀ : World) (A : Annotations) (S : Start) (N W L C : Nat) : Prop where
  runs : ∀ {π F}, MadeP w₀ A S π → Trial w₀ A S π F → {es | RuleRun w₀ A S π F es}.Finite ∧
    ∑ᶠ es ∈ {es | RuleRun w₀ A S π F es}, w₀.ctx.runCost π es ≤ N
  width : ∀ {π es rs o}, MadeP w₀ A S π → Trial w₀ A S π es →
    Step w₀.ctx (Memo.ofEntries es) π rs o → rs.length ≤ W ∧ o.listLen ≤ W
  list : ∀ {π q o}, MadeP w₀ A S q → w₀.Tries A S π q o → o.listLen ≤ L
  cost : ∀ {π}, MadeP w₀ A S π → suppliedCost w₀.ctx π + shapeCost π ≤ C

/-- The outcomes of a run are outcomes that the rule is followed with, at distinct places. -/
theorem run_trial {π : Place} {F es : List Entry} (hF : Trial w₀ A S π F)
    (h : RuleRun w₀ A S π F es) : Trial w₀ A S π es := by
  induction h with
  | start => exact hF
  | @next es q o _ hn hq ho ih =>
    have hq' : ∀ e ∈ es, e.place ≠ q := by
      intro e he hp
      have := hn.1
      unfold Memo.ofEntries at this
      rw [Option.map_eq_none_iff, List.find?_eq_none] at this
      exact this e he (by simp [hp])
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨ih.nodup, by simp, ?_⟩
      intro a ha b hb hab
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      exact hq' e he (hab.trans hb)
    all_goals
      intro e he
      rcases List.mem_append.mp he with he | he
    · exact ih.made e he
    · simp only [List.mem_singleton] at he; subst he; exact hq
    · exact ih.tries e he
    · simp only [List.mem_singleton] at he; subst he; exact ho
    · exact ih.reads e he
    · simp only [List.mem_singleton] at he; subst he; rfl

variable {look : eval.query.astep.Look} {heap : eval.heap.Heap} {ps : List Place}
  {R : Place → ARec} {place : eval.outcome.Place} {π : Place} {mode : eval.query.astep.Mode}
  {fixedR : List eval.outcome.Entry} {F : List Entry} {N W L C : Nat}

theorem runOperand_eq (es : List Entry) (q : Place) : runOperand es q = operandLen es q := by
  unfold runOperand operandLen
  cases Memo.ofEntries es q with
  | none => rfl
  | some o =>
    cases o with
    | val v => cases v <;> simp [Value.asList?, Outcome.listLen]
    | _ => simp [Outcome.listLen]

theorem runCost_done {c : Ctx} {es : List Entry} {rs : List Place} {o : Outcome}
    (h : Step c (Memo.ofEntries es) π rs o) :
    21 + (suppliedCost c π + shapeCost π) + 4 * (rs.length + o.listLen) ≤ c.runCost π es := by
  have : rs.length + o.listLen ≤
      sSup {n | ∃ rs o, Step c (Memo.ofEntries es) π rs o ∧ n = rs.length + o.listLen} := by
    refine le_csSup ⟨rs.length + o.listLen, ?_⟩ ⟨rs, o, h, rfl⟩
    rintro n ⟨rs', o', h', rfl⟩
    obtain ⟨rfl, rfl⟩ := Step.det (Lemma.Ir.Memo.Agree.refl' _) h h'
    exact Nat.le_refl _
  unfold Ctx.runCost
  omega

theorem runCost_least (c : Ctx) (π : Place) (es : List Entry) :
    21 + (suppliedCost c π + shapeCost π) ≤ c.runCost π es := by
  unfold Ctx.runCost
  omega

theorem runCost_append (c : Ctx) {π : Place} (es : List Entry) {a b : Expr} (h : π.expr = .append a b) :
    runOperand es ⟨π.frame, a⟩ + runOperand es ⟨π.frame, b⟩ + 21 ≤ c.runCost π es := by
  unfold Ctx.runCost
  rw [h]
  dsimp only
  omega

/-- What a node of a search adds. -/
noncomputable def nodeCost (c : Ctx) (π : Place) (F : List Entry) (gs : List LFrame) : Nat :=
  c.runCost π (nodeRun' F gs) - 5

theorem node_grow (P : SearchAt w A look heap ps R place π mode fixedR F)
    (hS : Searched w w₀ A S π (modeOf' mode) ps F) :
    NodeGrow P.loop look place (nodeCost w₀.ctx π F) := by
  intro fs heap' memo hre hk hME hnd
  have E' := P.env.mono hk.1 hk.2.1 hk.2.2
  have hT' : ∀ q, runOperand (nodeRun' F fs) q = operandLen (nodeEntries F fs) q := by
    intro q
    rw [runOperand_eq]
    unfold operandLen
    rw [ofEntries_node]
  have hc := runCost_least w₀.ctx π (nodeRun' F fs)
  rw [hS.seen.ctx] at hc
  refine step_size rfl E'.wf.1.1 hk.2.1 (Lemma.Link.HeapSpec.heapExtends_place hk.1 P.rep) hME hnd P.parts
    (fun h => (P.nodeBody hre hk hME hnd h).1) ?_ ?_ ?_
  · intro rs o h
    have h' : Step w₀.ctx (Memo.ofEntries (nodeRun' F fs)) π rs o := by
      rw [ofEntries_node, hS.seen.ctx]; exact h
    have := runCost_done h'
    rw [hS.seen.ctx] at this
    unfold nodeCost
    rw [hS.seen.ctx]
    change _ + _ + (suppliedCost w.ctx π + shapeCost π) ≤ _
    omega
  · intro a b he
    have := runCost_append w₀.ctx (nodeRun' F fs) he
    rw [hT', hT'] at this
    change operandLen (nodeEntries F fs) _ + operandLen (nodeEntries F fs) _ ≤ _
    unfold nodeCost
    omega
  · change 16 + (suppliedCost w.ctx π + shapeCost π) ≤ _
    unfold nodeCost
    rw [hS.seen.ctx]
    omega

/-- **What the nodes of a search add is at most what the runs of its rule add.** -/
theorem treeCost_le (P : SearchAt w A look heap ps R place π mode fixedR F)
    (hS : Searched w w₀ A S π (modeOf' mode) ps F)
    (hf : {es | RuleRun w₀ A S π (F.map unread) es}.Finite) :
    treeCost P.loop (nodeCost w₀.ctx π F) ≤
      ∑ᶠ es ∈ {es | RuleRun w₀ A S π (F.map unread) es}, w₀.ctx.runCost π es := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hf]
  unfold treeCost costOf
  have e : ∀ gs, nodeCost w₀.ctx π F gs + 5 = w₀.ctx.runCost π (nodeRun' F gs) := fun gs => by
    have := runCost_least w₀.ctx π (nodeRun' F gs)
    unfold nodeCost
    omega
  simp only [e]
  rw [← Finset.sum_image (f := fun es => w₀.ctx.runCost π es) (g := nodeRun' F) fun gs hg hs hh h =>
    node_inj P gs hs [] (by simpa using hg : gs ∈ nodes P.loop).1 (by simpa using hh : hs ∈ nodes P.loop).1
      (List.append_cancel_left h)]
  refine Finset.sum_le_sum_of_subset fun es he => ?_
  obtain ⟨gs, hg, rfl⟩ := Finset.mem_image.mp he
  have hg : gs ∈ nodes P.loop := by simpa using hg
  simpa using node_run P hS gs hg.1

theorem SearchSize.mono {h : eval.heap.Heap} {f m n n' : Nat} {x} (hs : SearchSize h f m n x)
    (hn : n ≤ n') : SearchSize h f m n' x := by
  refine ⟨hs.1.mono hn, hs.2.1.mono fun h => h.mono (by omega), ?_, hs.2.2.2.trans (by omega)⟩
  have := hs.2.2.1
  revert this
  cases x.1 with
  | Ok g => exact fun h => Nat.le_trans h hn
  | Err e => exact fun _ => trivial

/-- **The size of a search**: what the runs of the rule add. -/
theorem eval_query_astep_search (P : SearchAt w A look heap ps R place π mode fixedR F)
    (hS : Searched w w₀ A S π (modeOf' mode) ps F) (hm : Late.MadeP w A S π)
    (B : RuleBounds w₀ A S N W L C) (fixed : Slice eval.outcome.Entry) (hfx : fixed.val = fixedR)
    (more : alloc.vec.Vec eval.outcome.Place) (hmore : more.val.length ≤ heapRoom) :
    Post (Lemma.Link.QueryLists.directSearch heap look place mode fixed more)
      (SearchSize heap fixed.val.length more.val.length N) := by
  obtain ⟨hfin, hN⟩ := B.runs (hS.seen.made hm) (fixed_trial P hS)
  have H := P.hyp
  subst hfx
  obtain ⟨m0, hm0, hm0e, hm0o⟩ := Lemma.Proofs.spec_imp_exists new_ord_spec
  have hndR : (fixed.val.map (·.place)).Nodup :=
    nodup_of_forall₂ (fun e e' x x' he he' hee => Lemma.Link.Lists.placeFun (hee ▸ he.1) he'.1) P.fixRep P.fix.nodup
  obtain ⟨_, hm1, m1, rfl, hm1v⟩ := Lemma.Proofs.spec_imp_exists (search_memo_loop_spec fixed hndR
    (by have : fixed.val.length + P.loop.D + 2 ≤ Usize.max := H.fixed; omega) ⟨hm0e, hm0o⟩)
  obtain ⟨g0, hg0, hg0v⟩ := Lemma.Proofs.spec_imp_exists (gathered_new_spec P.loop.nodes heap)
  obtain ⟨k0, hk0, hk0e, hk0w⟩ := Lemma.Proofs.spec_imp_exists TableSpec.new_spec
  obtain ⟨c0, hc0e, hc0⟩ : ∃ c0, eval.query.astep.Choices.new = .ok c0 ∧ ChoicesRep c0 [] :=
    ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, fun i f hf => by simp at hf⟩
  refine post_mono ?_ fun x hx => SearchSize.mono hx ((treeCost_le P hS hfin).trans hN)
  have start := gathered_start hg0
  unfold Lemma.Link.QueryLists.directSearch eval.query.astep.try_search
  simp only [eval.query.astep.search_memo,
    plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepChoiceBuffer.begin,
    hm0,hm1,hc0e,bind_ok,start,hk0,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
    eval.query.astep.lists.allocated,plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.index]
  refine post_bind (search_loop H (node_grow P hS) hmore _ _ _ _ _ _ _ _
    ⟨Kept.refl P.env.wf.2.2.1 P.env.small, fun _ => ⟨[], [], ⟨hc0, hm1v, .nil, .nil _,
      (List.append_nil _).symm ▸ P.fix.nodup, P.fixRep⟩, accAt_root hg0v hk0e hk0w, .inl rfl⟩, fun h => absurd h (by simp)⟩
    ⟨0, Grew.refl _, ?_, by simp, Nat.zero_le _, fun _ => Nat.zero_le _⟩) ?_
  · have := hg0v.2.1.1.length_eq
    simp only [List.length_nil] at this
    omega
  · rintro ⟨res,h,rest,⟨⟩⟩ hs
    exact post_ok.mpr hs

end Lemma.Size
