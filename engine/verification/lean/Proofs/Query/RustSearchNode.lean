module

public import Proofs.Query.RustSearchRun
public import Proofs.Query.FollowAlone
public import Proofs.Machine.StepUse
public import Proofs.Steps.CursorBase

/-! The rule of the place searched at a node of the tree (`NodeResult`), from the refinement of the
rule (`StepBody`).

`stepRes c π es` is what the rule of `π` gives over the memo of the entries `es`, as the Lean: some
extension of the memo has a step of the rule (`Step`); if the memo has every place it reads, the
rule is done with them and its outcome; else it needs the first place it reads that the memo has
not. `StepBody` (complete, and its need clause) says the Rust gives exactly that.

Premise `SearchTotal`: at every node of the tree, some extension of the memo has a step of the rule
of the place (with its dimensions bounded). `StepBody` states the place a `Need` gives only through
such a step (its need clause is part of completeness), so without it a `Need` says nothing of the
place needed: not that the memo has no outcome of it. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Machine Lemma.Ir.QueryDepthW
open Lemma.Link.WorldEnsure (Fit table_room_spec from_halt)
open Classical

/-- `M'` extends the memo of the entries. -/
def ExtOf (es : List Entry) (M' : Memo) : Prop := ∀ x v, Memo.ofEntries es x = some v → M' x = some v

/-- The first place of `rs` that `M` has no outcome of. -/
def firstMissing (M : Memo) : List Place → Option Place
  | [] => none
  | r :: rs => if M r = none then some r else firstMissing M rs

theorem firstMissing_none {M : Memo} : ∀ {rs : List Place}, firstMissing M rs = none →
    ∀ r ∈ rs, M r ≠ none
  | [], _ => by simp
  | r :: rs, h => by
    simp only [firstMissing] at h
    by_cases hr : M r = none
    · simp [hr] at h
    · simp only [hr, ↓reduceIte] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hr
      · exact firstMissing_none h x hx

theorem firstMissing_eq {M : Memo} {q : Place} : ∀ {pre : List Place} (post : List Place),
    (∀ r ∈ pre, M r ≠ none) → M q = none → firstMissing M (pre ++ q :: post) = some q
  | [], _, _, hq => by simp [firstMissing, hq]
  | r :: pre, post, hp, hq => by
    simp only [List.cons_append, firstMissing, hp r List.mem_cons_self, ↓reduceIte]
    exact firstMissing_eq post (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hq

theorem firstMissing_none_iff {M : Memo} {rs : List Place} :
    firstMissing M rs = none ↔ ∀ r ∈ rs, M r ≠ none := by
  refine ⟨firstMissing_none, fun h => ?_⟩
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [firstMissing, h r List.mem_cons_self, ↓reduceIte]
    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- What the rule of `π` gives over the memo of `es`, as the Lean (a step of an extension of the
memo, chosen; `need π` where there is none, which `SearchTotal` excludes at the nodes). -/
noncomputable def stepRes (c : Ctx) (π : Place) (es : List Entry) : SRes :=
  if h : ∃ x : Memo × List Place × Outcome, ExtOf es x.1 ∧ Step c x.1 π x.2.1 x.2.2 ∧
      x.2.2.DimBounded then
    match firstMissing (Memo.ofEntries es) (Classical.choose h).2.1 with
    | none => .done (Classical.choose h).2.1 (Classical.choose h).2.2
    | some q => .need q
  else .need π

/-- At every node, an extension of its memo has a step of the rule of the place. -/
def SearchTotal (c : Ctx) (π : Place) (K : List LFrame → TNode Place Outcome Lbl)
    (fixedL : List Entry) : Prop :=
  ∀ fs, Reach K fs → ∃ M' rs o, ExtOf (nodeEntries fixedL fs) M' ∧ Step c M' π rs o ∧ o.DimBounded

/-- The rule that `concrete_step` runs at a place from a cursor: that of a `given` with what is known
of the paths that its value names, and `step` at every other place. -/
def nodeRunFrom (look : eval.query.astep.Look) (heap : eval.heap.Heap) (memo : eval.outcome.Memo)
    (place : eval.outcome.Place) (k : Usize) : Result (eval.outcome.Stepped × eval.heap.Heap) :=
  match look.ctx.program.exprs.nodes.val[place.expr.val]? with
  | some (.Given l fallback) =>
    eval.given.step_given look.ctx heap memo place (l, fallback) k look.reps.followed.known
  | _ => eval.steps.step look.ctx heap memo place k

/-- `nodeRunFrom` from the start. -/
def nodeRun (look : eval.query.astep.Look) (heap : eval.heap.Heap) (memo : eval.outcome.Memo)
    (place : eval.outcome.Place) : Result (eval.outcome.Stepped × eval.heap.Heap) :=
  match look.ctx.program.exprs.nodes.val[place.expr.val]? with
  | some (.Given l fallback) =>
    eval.given.step_given look.ctx heap memo place (l, fallback) 0#usize look.reps.followed.known
  | _ => eval.steps.step look.ctx heap memo place 0#usize

/-- A rule, with the room for the next one after. -/
def roomed (run : Result (eval.outcome.Stepped × eval.heap.Heap)) :
    Result ((core.result.Result eval.outcome.Stepped eval.query.table.Halt) × eval.heap.Heap) := do
  let (s, heap1) ← run
  let r1 ← eval.query.table.room (alloc.vec.Vec.len heap1.cells)
  match r1 with
  | .Err h => ok (.Err h, heap1)
  | .Ok _ => ok (.Ok s, heap1)

/-- The rule that `concrete_step` runs from the start, with the room for the next one after. -/
def nodeRoomed (look : eval.query.astep.Look) (heap : eval.heap.Heap) (memo : eval.outcome.Memo)
    (place : eval.outcome.Place) :
    Result ((core.result.Result eval.outcome.Stepped eval.query.table.Halt) × eval.heap.Heap) :=
  roomed (nodeRun look heap memo place)

theorem table_rule_room_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    (hn : WfExprs ctx.program.exprs.nodes.val) (hw : WfHeap ctx.program.exprs.nodes.val heap)
    {memo : eval.outcome.Memo} {es : List Entry}
    (hm : MemoEntriesRep ctx.program.exprs.nodes.val heap memo es)
    (hdup : (es.map (·.place)).Nodup) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p π)
    (hparts : π.expr.parts.length ≤ stepRoom) :
    eval.query.table.rule_room ctx heap memo p ⦃ r => match r with
      | .Ok _ => RuleRoomOk es π heap
      | .Err h => h = .Stop .Index ⦄ := by
  unfold eval.query.table.rule_room
  refine spec_bind (rule_room_spec hn hw hm hdup hp hparts) ?_
  intro r hr
  cases r with
  | Ok u => simpa only [spec_ok] using hr
  | Err s => simp only [spec_ok]; rw [hr.1]

/-- **`concrete_step`**: the rule of the place from the cursor, between the rooms. -/
theorem concrete_step_from {look : eval.query.astep.Look} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {place : eval.outcome.Place} {n : ir.program.Node}
    (hn : look.ctx.program.exprs.nodes.val[place.expr.val]? = some n) (k : Usize) :
    eval.query.astep.concrete_step look heap memo place k = (do
      let r ← eval.query.table.rule_room look.ctx heap memo place
      match r with
      | .Err h => ok (.Err h, heap)
      | .Ok _ => roomed (nodeRunFrom look heap memo place k)) := by
  unfold eval.query.astep.concrete_step
  congr 1
  funext r
  cases r with
  | Err h => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt]
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [HeapSpec.vec_index_ok hn, bind_ok]
    unfold roomed nodeRunFrom
    rw [hn]
    have key : ∀ run : Result (eval.outcome.Stepped × eval.heap.Heap), (do
        let (heap1, stepped) ← (do
          let (stepped1, heap2) ← run
          ok (heap2, stepped1))
        let r1 ← eval.query.table.room (alloc.vec.Vec.len heap1.cells)
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | .Continue _ => ok (core.result.Result.Ok stepped, heap1)
        | .Break residual =>
          let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            eval.outcome.Stepped (core.convert.FromSame eval.query.table.Halt) residual
          ok (r2, heap1)) = (do
        let (s, heap1) ← run
        let r1 ← eval.query.table.room (alloc.vec.Vec.len heap1.cells)
        match r1 with
        | .Err h => ok (.Err h, heap1)
        | .Ok _ => ok (.Ok s, heap1)) := by
      intro run
      simp only [bind_assoc_eq]
      congr 1
      funext x
      obtain ⟨s, h1⟩ := x
      simp only [uncurry_apply_pair]
      simp only [bind_tc_ok]
      congr 1
      funext r1
      cases r1 <;> simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, from_halt]
    cases n <;> exact key _

/-- `concrete_step` from the start. -/
theorem concrete_step_eq {look : eval.query.astep.Look} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {place : eval.outcome.Place} {n : ir.program.Node}
    (hn : look.ctx.program.exprs.nodes.val[place.expr.val]? = some n) :
    eval.query.astep.concrete_step look heap memo place 0#usize = (do
      let r ← eval.query.table.rule_room look.ctx heap memo place
      match r with
      | .Err h => ok (.Err h, heap)
      | .Ok _ => nodeRoomed look heap memo place) := concrete_step_from hn 0#usize

/-- **What a node gives, from the refinement of the rule**: a step at the node (`hTot`), and the rule
that runs there refined when `rule_room` has checked its room (`hBody`), with the places that a
step reads within a step's room (`hCost`). -/
theorem nodeResult_of_body {L : LoopEnv} {look : eval.query.astep.Look} {place : eval.outcome.Place}
    {π : Place} (hnodes : look.ctx.program.exprs.nodes.val = L.nodes) (hwe : WfExprs L.nodes)
    (hSdef : L.S = stepRes L.c π) {fs : List LFrame} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} (hw : WfHeap L.nodes heap)
    (hp : PlaceRep L.nodes heap place π)
    (hME : MemoEntriesRep L.nodes heap memo (nodeEntries L.fixedL fs))
    (hnd : ((nodeEntries L.fixedL fs).map (·.place)).Nodup)
    (hTot : ∃ M' rs o, ExtOf (nodeEntries L.fixedL fs) M' ∧ Step L.c M' π rs o ∧ o.DimBounded)
    (hcs : CellsSmall heap) (hparts : π.expr.parts.length ≤ stepRoom)
    (hBody : RuleRoomOk (nodeEntries L.fixedL fs) π heap →
      Lists.StepBody L.nodes L.c (nodeEntries L.fixedL fs) π (nodeRun look heap memo place) heap ∧
      TS.SideCost L.c (Memo.ofEntries (nodeEntries L.fixedL fs)) π) :
    NodeResult L look place fs heap memo := by
  unfold NodeResult
  obtain ⟨n, hn⟩ := Lemma.Link.ExprRep.node hp.2
  rw [← hnodes] at hn
  rw [concrete_step_eq hn]
  have hRS := table_rule_room_spec (ctx := look.ctx) (by rw [hnodes]; exact hwe)
    (by rw [hnodes]; exact hw) (by rw [hnodes]; exact hME) hnd (by rw [hnodes]; exact hp) hparts
  obtain ⟨r, hr, hrp⟩ := spec_imp_exists hRS
  rw [hr, bind_ok]
  cases r with
  | Err h => exact ⟨_, _, rfl, Kept.refl hw hcs, hrp⟩
  | Ok u =>
  obtain ⟨⟨hsound, hcomp⟩, hside⟩ := hBody hrp
  set es := nodeEntries L.fixedL fs with hes
  have hex : ∃ x : Memo × List Place × Outcome, ExtOf es x.1 ∧ Step L.c x.1 π x.2.1 x.2.2 ∧
      x.2.2.DimBounded := by
    obtain ⟨M', rs, o, h1, h2, h3⟩ := hTot
    exact ⟨(M', rs, o), h1, h2, h3⟩
  obtain ⟨hx1, hx2, hx3⟩ := Classical.choose_spec hex
  set y := Classical.choose hex with hy
  have hSes : L.S es = match firstMissing (Memo.ofEntries es) y.2.1 with
      | none => .done y.2.1 y.2.2
      | some q => .need q := by
    rw [hSdef]
    simp only [stepRes, hex, ↓reduceDIte]
    rfl
  -- what the node gives once the rule has run
  have finish : ∀ s heap', nodeRun look heap memo place = .ok (s, heap') →
      Kept L.nodes heap heap' →
      (match s with
        | .Done rs o => ∃ rs' o', DoneRep L.nodes heap' rs o rs' o' ∧
            L.S es = .done rs' o' ∧ rs'.dedup.length ≤ stepRoom
        | .Need q _ => ∃ πq, PlaceRep L.nodes heap' q πq ∧ L.S es = .need πq ∧
            Memo.ofEntries es πq = none) →
      ∃ r heap', nodeRoomed look heap memo place = .ok (r, heap') ∧ Kept L.nodes heap heap' ∧
        match r with
        | .Err h => h = eval.query.table.Halt.Stop .Index
        | .Ok (.Done rs o) => Fit heap' 0 ∧ ∃ rs' o', DoneRep L.nodes heap' rs o rs' o' ∧
            L.S es = .done rs' o' ∧ rs'.dedup.length ≤ stepRoom
        | .Ok (.Need q _) => Fit heap' 0 ∧ ∃ πq, PlaceRep L.nodes heap' q πq ∧
            L.S es = .need πq ∧ Memo.ofEntries es πq = none := by
    intro s heap' hrun hk hs
    unfold nodeRoomed roomed
    rw [hrun, bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨r1, hr1, hr1p⟩ := spec_imp_exists (table_room_spec (alloc.vec.Vec.len heap'.cells))
    rw [hr1, bind_ok]
    cases r1 with
    | Err h => exact ⟨_, _, rfl, hk, hr1p⟩
    | Ok u1 =>
      have hf : Fit heap' 0 := by simpa [Fit] using hr1p
      refine ⟨_, _, rfl, hk, ?_⟩
      cases s with
      | Done rs o => exact ⟨hf, hs⟩
      | Need q k => exact ⟨hf, hs⟩
  cases hfm : firstMissing (Memo.ofEntries es) y.2.1 with
  | none =>
    rw [hfm] at hSes
    have hall := firstMissing_none hfm
    obtain ⟨rs, o, heap', hst, hdr⟩ := (hcomp y.1 y.2.1 y.2.2 hx1 hx2 hx3).1 hall
    obtain ⟨hxt, hwf, hcs', -, hdone⟩ := hsound _ _ hst
    exact finish _ _ hst ⟨hxt, hwf, hcs'⟩ ⟨y.2.1, y.2.2, hdr, hSes,
      (hside _ _ (hdone _ _ hdr).1).1⟩
  | some q =>
    rw [hfm] at hSes
    have hnall : ¬ ∀ r ∈ y.2.1, Memo.ofEntries es r ≠ none := by
      intro h
      rw [firstMissing_none_iff.mpr h] at hfm
      cases hfm
    obtain ⟨q', k, heap', πq, hst, hq', pre, post, hrs, hnone, hpre⟩ :=
      (hcomp y.1 y.2.1 y.2.2 hx1 hx2 hx3).2 hnall
    obtain ⟨hxt, hwf, hcs', -⟩ := hsound _ _ hst
    have hfq : firstMissing (Memo.ofEntries es) y.2.1 = some πq := by
      rw [hrs]; exact firstMissing_eq post hpre hnone
    rw [hfm] at hfq
    cases hfq
    exact finish _ _ hst ⟨hxt, hwf, hcs'⟩ ⟨q, hq', hSes, hnone⟩

/-- A step that needs a place had room for its rule, and the rule gave the place and the cursor. -/
theorem nodeRun_of_need {look : eval.query.astep.Look} {heap heap1 : eval.heap.Heap}
    {memo : eval.outcome.Memo} {place q : eval.outcome.Place} {n : ir.program.Node} {k : Usize}
    (hn : look.ctx.program.exprs.nodes.val[place.expr.val]? = some n)
    (h : eval.query.astep.concrete_step look heap memo place 0#usize = .ok (.Ok (.Need q k), heap1)) :
    (∃ u, eval.query.table.rule_room look.ctx heap memo place = .ok (.Ok u)) ∧
      nodeRun look heap memo place = .ok (.Need q k, heap1) := by
  rw [concrete_step_eq hn] at h
  obtain ⟨r, hr, h⟩ := Lemma.Link.s1_bind_ok_inv h
  cases r with
  | Err e => simp at h
  | Ok u =>
    refine ⟨⟨u, hr⟩, ?_⟩
    unfold nodeRoomed roomed at h
    obtain ⟨⟨s, h1⟩, hs, h⟩ := Lemma.Link.s1_bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨r1, -, h⟩ := Lemma.Link.s1_bind_ok_inv h
    cases r1 with
    | Err e => simp at h
    | Ok v =>
      simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
      rw [hs, h.1, h.2]

end Lemma.Link.QuerySearch
