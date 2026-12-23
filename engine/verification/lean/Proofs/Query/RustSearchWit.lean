module
public import Proofs.Query.DirectKeyOps

public import Proofs.Query.RustSearch
public import Proofs.Query.RustRep
public import Proofs.Steps.ListsATop
public import Proofs.Steps.GivenPathReadAtBase

/-! The witnesses of `astep.rs`.

- `push_values_spec`: the values of the parts of a rep, instances, lists and other values, in order.
- `present_witness_spec`, `final_witness_spec`: `AbsStep.presentWitness`, `AbsStep.finalWitness`.
- `push_witnesses_spec`, `witnesses_spec`: the witnesses of a rep in a mode, exactly
  `AbsStep.witnesses`, in order; the heap grows by at most 5 cells. The mode `Values` of a `Top` rep
  panics in the Rust; the premise `hv` excludes it, as `strict_fold` does (it searches only when no
  operand is `Top`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep

/-! ## The values of the parts -/


open Lemma.plan.occurrences.Direct.Insts

abbrev witnessSlot := Lemma_irPlanTypingSlot eval.outcome.Outcome
abbrev witnessBuffer := Lemma_irEvalQueryAstepWitnessBuffer

theorem push_items_spec (ws : alloc.vec.Vec eval.outcome.Outcome) (items : Slice Usize)
    (hroom : ws.val.length + items.val.length ≤ Usize.max) :
    ∃ dst, eval.query.astep.push_items witnessSlot ws items () = ok (.Ok (),dst,()) ∧
      dst.val = ws.val ++ items.val.map eval.outcome.Outcome.Val := by
  suffices ∀ (v : alloc.vec.Vec eval.outcome.Outcome) (i : Usize),
      v.val.length = ws.val.length + i.val →
      ∃ dst, eval.query.astep.push_items_loop witnessSlot v items () i = ok (.Ok (),dst,()) ∧
        dst.val = v.val ++ (items.val.drop i.val).map eval.outcome.Outcome.Val by
    simpa [eval.query.astep.push_items] using this ws 0#usize (by simp)
  intro v i len
  induction i using WellFounded.induction (measure (fun i : Usize => items.val.length - i.val)).wf
    generalizing v with
  | h i ih =>
    unfold eval.query.astep.push_items_loop
    rw [loop.eq_1]
    dsimp only
    rw [eval.query.astep.push_items_loop.body]
    by_cases done : i ≥ Slice.len items
    · have ge : items.val.length ≤ i.val := by scalar_tac
      exact ⟨v,by simp [done],by simp [List.drop_eq_nil_of_le ge]⟩
    have lt : i.val < items.val.length := by scalar_tac
    obtain ⟨dst,push,eq⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v
      (eval.outcome.Outcome.Val items.val[i.val]) (by omega))
    obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have succ : j.val = i.val + 1 := by simpa using step
    obtain ⟨out,run,final⟩ := ih j (by change items.val.length - j.val < items.val.length - i.val; omega) dst
      (by rw [eq]; simp; omega)
    refine ⟨out,?_,?_⟩
    · simp only [done,ite_false,slice_index_ok (List.getElem?_eq_getElem lt),bind_ok,
        witnessSlot,Lemma_irPlanTypingSlot.store,push,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,inc]
      exact run
    · rw [final,eq,succ,List.append_assoc,List.singleton_append,List.drop_eq_getElem_cons lt,
        List.map_cons]

def partsLen (p : eval.query.table.Parts) : Nat :=
  p.insts.items.val.length + p.lists.items.val.length + p.other.items.val.length

/-- `push_values`: the instances, then the lists, then the other values of the parts. -/
theorem push_values_spec (ws : alloc.vec.Vec eval.outcome.Outcome) (parts : eval.query.table.Parts)
    (hroom : ws.val.length + partsLen parts ≤ Usize.max) :
    ∃ dst, eval.query.astep.push_values witnessSlot ws parts () = ok (.Ok (),dst,()) ∧
      dst.val = ws.val ++ (parts.insts.items.val ++ parts.lists.items.val ++
        parts.other.items.val).map eval.outcome.Outcome.Val := by
  unfold partsLen at hroom
  obtain ⟨w0,h0,hw0⟩ := push_items_spec ws (alloc.vec.Vec.deref parts.insts.items)
    (by rw [deref_val]; omega)
  obtain ⟨w1,h1,hw1⟩ := push_items_spec w0 (alloc.vec.Vec.deref parts.lists.items)
    (by rw [hw0]; simp [deref_val]; omega)
  obtain ⟨w2,h2,hw2⟩ := push_items_spec w1 (alloc.vec.Vec.deref parts.other.items)
    (by rw [hw1,hw0]; simp [deref_val]; omega)
  refine ⟨w2,?_,?_⟩
  · simp only [eval.query.astep.push_values,h0,h1,h2,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch]
  · simp [hw2,hw1,hw0,deref_val]

/-- The values of parts that stand for `q`, as outcomes, stand for `partOuts q`. -/
theorem parts_outcomes {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {p : eval.query.table.Parts} {q : AParts} (h : PartsRep nodes heap p q) :
    List.Forall₂ (OutcomeRep nodes heap)
      ((p.insts.items.val ++ p.lists.items.val ++ p.other.items.val).map eval.outcome.Outcome.Val)
      (partOuts q) := by
  obtain ⟨⟨ls, hls, hl⟩, ⟨is, his, hi⟩, ⟨os, hos, ho⟩⟩ := h
  have conv : ∀ {α : Type} {R : Nat → α → Prop} (items : List Usize) (xs : List Nat) (ys : List α)
      (f : α → Outcome), items.map (·.val) = xs → List.Forall₂ R xs ys →
      (∀ (u : Usize) (y : α), R u.val y → OutcomeRep nodes heap (.Val u) (f y)) →
      List.Forall₂ (OutcomeRep nodes heap) (items.map eval.outcome.Outcome.Val) (ys.map f) := by
    intro α R items xs ys f hm hr hf
    subst hm
    induction items generalizing ys with
    | nil => cases hr; exact .nil
    | cons u us ih =>
      cases hr with
      | cons h t => exact .cons (hf u _ h) (ih _ t)
  simp only [partOuts, List.map_append]
  exact List.rel_append (List.rel_append
    (conv _ _ _ _ his.1 hi (fun _ _ h => OutcomeRep.val h))
    (conv _ _ _ _ hls.1 hl (fun _ _ h => OutcomeRep.val h)))
    (conv _ _ _ _ hos.1 ho (fun _ _ h => OutcomeRep.val h))

/-! ## The witnesses -/

/-- The mode of the Rust as the mode of the Lean. -/
def modeOf' : eval.query.astep.Mode → Mode
  | .Pass => .pass
  | .Cond => .cond
  | .Values => .values

/-- What raising a violation in the frame of a place needs of the context. -/
def RaiseEnv (ctx : eval.context.Ctx) (c : Ctx) : Prop :=
  ProgramRep ctx.program c.prog ∧ WfProgram ctx.program ∧ c.δ = δRust ∧
    TablesRep ctx.program ctx.annotations ctx.tables

/-- The room of the heap for the witnesses: five cells (`present_witness`, `true`, `false`). -/
def WitRoom (heap : eval.heap.Heap) : Prop := heap.cells.val.length + 8 < Usize.max

theorem raise_one {ctx : eval.context.Ctx} {c : Ctx} {heap : eval.heap.Heap} (hE : RaiseEnv ctx c)
    (hwf : WfHeap ctx.program.exprs.nodes.val heap) (hsm : CellsSmall heap)
    (hroom : heap.cells.val.length + 3 < Usize.max) {frame : Usize} {Φ : Frame}
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ) {r : eval.heap.Requirement}
    {q : Requirement} (hq : Lists.RequirementRep ctx.program.exprs.nodes.val heap r q)
    (hqs : HeapSpec.ReqSmall q) :
    ∃ o heap', eval.outcomes.raise ctx heap frame r = .ok (o, heap') ∧ HeapExtends heap heap' ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 3 ∧ CellsSmall heap' ∧
      WfHeap ctx.program.exprs.nodes.val heap' ∧
      OutcomeRep ctx.program.exprs.nodes.val heap' o (c.raise Φ q) :=
  Lists.gvRaise_proof ctx heap c frame Φ r q ⟨hE.1, hE.2.1, hwf, hE.2.2.1, hE.2.2.2⟩ hΦ hq hqs hroom hsm

/-- The number of ids of the parts of a rep. -/
def repLen : eval.query.table.Rep → Nat
  | .Top p => partsLen p
  | .Single _ => 0
  | .Plain _ p => partsLen p

/-- `present_witness`: `AbsStep.presentWitness`. -/
theorem present_witness_spec {ctx : eval.context.Ctx} {c : Ctx} {heap : eval.heap.Heap}
    (hE : RaiseEnv ctx c) (hwf : WfHeap ctx.program.exprs.nodes.val heap) (hsm : CellsSmall heap)
    (hroom : heap.cells.val.length + 3 < Usize.max) {p : eval.outcome.Place} {ρ : Place}
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap p.frame.val ρ.frame) :
    ∃ o heap', eval.query.astep.present_witness ctx heap p = .ok (o, heap') ∧ HeapExtends heap heap' ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 3 ∧ CellsSmall heap' ∧
      WfHeap ctx.program.exprs.nodes.val heap' ∧
      OutcomeRep ctx.program.exprs.nodes.val heap' o (presentWitness c ρ) :=
  raise_one hE hwf hsm hroom hΦ (q := .present) trivial (by simp [HeapSpec.ReqSmall, HeapSpec.reqValueLens])

/-- `final_witness`: `AbsStep.finalWitness`. -/
theorem final_witness_spec {ctx : eval.context.Ctx} {c : Ctx} {heap : eval.heap.Heap}
    (hE : RaiseEnv ctx c) (hwf : WfHeap ctx.program.exprs.nodes.val heap) (hsm : CellsSmall heap)
    (hroom : heap.cells.val.length + 3 < Usize.max) {p : eval.outcome.Place} {ρ : Place}
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap p.frame.val ρ.frame) :
    ∃ o heap', eval.query.astep.final_witness ctx heap p = .ok (o, heap') ∧ HeapExtends heap heap' ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 3 ∧ CellsSmall heap' ∧
      WfHeap ctx.program.exprs.nodes.val heap' ∧
      OutcomeRep ctx.program.exprs.nodes.val heap' o (finalWitness c ρ) :=
  raise_one hE hwf hsm hroom hΦ (q := .listNotEmpty) trivial (by simp [HeapSpec.ReqSmall, HeapSpec.reqValueLens])

/-- What `push_witnesses` keeps of the heap and gives: the heap grows by at most five cells and the
witnesses pushed stand for `AbsStep.witnesses`. -/
def WitPost (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (ws : alloc.vec.Vec eval.outcome.Outcome) (W : List Outcome)
    (r : eval.heap.Heap × alloc.vec.Vec eval.outcome.Outcome) : Prop :=
  HeapExtends heap r.1 ∧ WfHeap nodes r.1 ∧ (CellsSmall heap → CellsSmall r.1) ∧
    r.1.cells.val.length ≤ heap.cells.val.length + 5 ∧
    ∃ xs, r.2.val = ws.val ++ xs ∧ List.Forall₂ (OutcomeRep nodes r.1) xs W

/-- `push_values` after the pushes of a mode, on a grown heap. -/
theorem push_after {nodes : List ir.program.Node} {heap heap1 : eval.heap.Heap}
    (hx : HeapExtends heap heap1) (hwf1 : WfHeap nodes heap1) (hsm1 : CellsSmall heap → CellsSmall heap1)
    (hlen : heap1.cells.val.length ≤ heap.cells.val.length + 5)
    {ws ws1 : alloc.vec.Vec eval.outcome.Outcome} {pre : List eval.outcome.Outcome} {W : List Outcome}
    (hws1 : ws1.val = ws.val ++ pre) (hpre : List.Forall₂ (OutcomeRep nodes heap1) pre W)
    {parts : eval.query.table.Parts} {q : AParts} (hp : PartsRep nodes heap parts q)
    (hroom : ws1.val.length + partsLen parts ≤ Usize.max) :
    (do
      let (r,ws2,next) ← eval.query.astep.push_values witnessSlot ws1 parts ()
      ok (r,heap1,ws2,next)) ⦃ r => r.1 = .Ok () ∧
        WitPost nodes heap ws (W ++ partOuts q) (r.2.1,r.2.2.1) ⦄ := by
  obtain ⟨ws2,h2,hv2⟩ := push_values_spec ws1 parts hroom
  simp only [h2,bind_ok,uncurry,spec_ok]
  refine ⟨trivial,hx, hwf1, hsm1, hlen, pre ++ _, by rw [hv2, hws1, List.append_assoc], ?_⟩
  exact List.rel_append hpre ((parts_outcomes hp).imp fun _ _ h => Lemma.Link.HeapSpec.heapExtends_outcome hx h)

/-- **`push_witnesses`**: the witnesses of a rep in a mode, exactly `AbsStep.witnesses`, in order. -/
theorem push_witnesses_spec {ctx : eval.context.Ctx} {c : Ctx} {heap : eval.heap.Heap}
    (hE : RaiseEnv ctx c) (hwf : WfHeap ctx.program.exprs.nodes.val heap) (hsm : CellsSmall heap)
    (hroom : WitRoom heap) {p : eval.outcome.Place} {ρ : Place}
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap p.frame.val ρ.frame)
    {rep : eval.query.table.Rep} {a : ARep} (hr : RepRep ctx.program.exprs.nodes.val heap rep a)
    (mode : eval.query.astep.Mode) (hv : mode = .Values → ∀ q, a ≠ .top q)
    (ws : alloc.vec.Vec eval.outcome.Outcome) (hwr : ws.val.length + 3 + repLen rep ≤ Usize.max) :
    eval.query.astep.push_witnesses witnessBuffer ctx heap p rep mode ws () ⦃ r =>
      r.1 = .Ok () ∧ WitPost ctx.program.exprs.nodes.val heap ws
        (witnesses c ρ a (modeOf' mode)) (r.2.1,r.2.2.1) ⦄ := by
  unfold WitRoom at hroom
  rcases rep with parts | r | ⟨f, parts⟩ <;> rcases a with q | r' | ⟨f', q⟩ <;>
    simp only [RepRep] at hr
  · simp only [repLen] at hwr
    cases mode with
    | Values => exact absurd rfl (hv rfl q)
    | Pass =>
      obtain ⟨o, heap2, ho, hx, hl, hsm2, hwf2, hor⟩ := present_witness_spec hE hwf hsm (by omega) hΦ
      obtain ⟨ws2, h2, hv2⟩ := Lemma.Link.gv_push_ok ws o (by omega)
      simp only [eval.query.astep.push_witnesses,Lemma_irPlanTypingSlot.store,
        Lemma_irEvalQueryAstepWitnessBuffer.missing,ho,h2,bind_ok,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch]
      have := push_after hx hwf2 (fun _ => hsm2) (by omega) hv2 (.cons hor .nil) hr
        (by rw [hv2]; simp; omega)
      simpa [witnesses, modeOf',witnessBuffer,witnessSlot] using this
    | Cond =>
      obtain ⟨o, heap2, ho, hx, hl, hsm2, hwf2, hor⟩ := present_witness_spec hE hwf hsm (by omega) hΦ
      obtain ⟨ws2, h2, hv2⟩ := Lemma.Link.gv_push_ok ws o (by omega)
      obtain ⟨⟨i, heap3⟩, h3, hg3, hi3⟩ := spec_imp_exists
        (Lists.value_bool_spec (nodes := ctx.program.exprs.nodes.val) heap2 true hwf2 (by omega))
      dsimp only at hg3 hi3
      obtain ⟨ws3, h3', hv3⟩ := Lemma.Link.gv_push_ok ws2 (eval.outcome.Outcome.Val i) (by rw [hv2]; simp; omega)
      obtain ⟨⟨i1, heap4⟩, h4, hg4, hi4⟩ := spec_imp_exists
        (Lists.value_bool_spec (nodes := ctx.program.exprs.nodes.val) heap3 false hg3.2.1
          (by have := hg3.2.2.1; omega))
      dsimp only at hg4 hi4
      obtain ⟨ws4, h4', hv4⟩ := Lemma.Link.gv_push_ok ws3 (eval.outcome.Outcome.Val i1)
        (by rw [hv3, hv2]; simp; omega)
      simp only [eval.query.astep.push_witnesses,Lemma_irPlanTypingSlot.store,
        Lemma_irEvalQueryAstepWitnessBuffer.missing,ho,h2,
        Lemma_irEvalCellsOperandBuffer.boolean,h3,h3',h4,h4',bind_ok,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch]
      have hx34 := heapExtends_trans hg3.1 hg4.1
      have := push_after (heapExtends_trans hx hx34) hg4.2.1
        (fun _ => hg4.2.2.2 (hg3.2.2.2 hsm2)) (by have := hg3.2.2.1; have := hg4.2.2.1; omega)
        (ws := ws) (ws1 := ws4) (pre := [o, .Val i, .Val i1]) (by rw [hv4, hv3, hv2]; simp)
        (.cons (Lemma.Link.HeapSpec.heapExtends_outcome hx34 hor) (.cons (.val (Lemma.Link.HeapSpec.heapExtends_value hg4.1 hi3)) (.cons (.val hi4) .nil)))
        hr (by rw [hv4, hv3, hv2]; simp; omega)
      simpa [witnesses, modeOf',witnessBuffer,witnessSlot] using this
  · obtain ⟨ws1, h1, hv1⟩ := Lemma.Link.gv_push_ok ws (eval.outcome.Outcome.Val r) (by omega)
    simp only [eval.query.astep.push_witnesses,Lemma_irPlanTypingSlot.store,
      h1,spec_ok,bind_ok,uncurry]
    refine ⟨trivial,heapExtends_refl heap, hwf, id, Nat.le_add_right _ _, [.Val r], hv1, ?_⟩
    cases mode <;> exact .cons (.val hr) .nil
  · obtain ⟨rfl, hp⟩ := hr
    simp only [repLen] at hwr
    cases mode with
    | Values =>
      simp only [eval.query.astep.push_witnesses, bind_ok]
      have := push_after (heapExtends_refl heap) hwf id (by omega) (ws := ws) (ws1 := ws) (pre := []) (W := [])
        (by simp) .nil hp (by omega)
      cases f <;> simpa [witnesses, modeOf',witnessBuffer,witnessSlot] using this
    | Pass =>
      cases f with
      | false =>
        simp only [eval.query.astep.push_witnesses, bind_ok, Bool.false_eq_true, ↓reduceIte]
        have := push_after (heapExtends_refl heap) hwf id (by omega) (ws := ws) (ws1 := ws) (pre := []) (W := [])
          (by simp) .nil hp (by omega)
        simpa [witnesses, modeOf',witnessBuffer,witnessSlot] using this
      | true =>
        obtain ⟨o, heap2, ho, hx, hl, hsm2, hwf2, hor⟩ :=
          final_witness_spec hE hwf hsm (by omega) hΦ
        obtain ⟨ws2, h2, hv2⟩ := Lemma.Link.gv_push_ok ws o (by omega)
        simp only [eval.query.astep.push_witnesses,Lemma_irPlanTypingSlot.store,
          Lemma_irEvalQueryAstepWitnessBuffer.failure,ho,h2,bind_ok,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,↓reduceIte]
        have := push_after hx hwf2 (fun _ => hsm2) (by omega) hv2 (.cons hor .nil) hp
          (by rw [hv2]; simp; omega)
        simpa [witnesses, modeOf',witnessBuffer,witnessSlot] using this
    | Cond =>
      cases f with
      | false =>
        simp only [eval.query.astep.push_witnesses, bind_ok, Bool.false_eq_true, ↓reduceIte]
        have := push_after (heapExtends_refl heap) hwf id (by omega) (ws := ws) (ws1 := ws) (pre := []) (W := [])
          (by simp) .nil hp (by omega)
        simpa [witnesses, modeOf',witnessBuffer,witnessSlot] using this
      | true =>
        obtain ⟨o, heap2, ho, hx, hl, hsm2, hwf2, hor⟩ :=
          final_witness_spec hE hwf hsm (by omega) hΦ
        obtain ⟨ws2, h2, hv2⟩ := Lemma.Link.gv_push_ok ws o (by omega)
        simp only [eval.query.astep.push_witnesses,Lemma_irPlanTypingSlot.store,
          Lemma_irEvalQueryAstepWitnessBuffer.failure,ho,h2,bind_ok,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,↓reduceIte]
        have := push_after hx hwf2 (fun _ => hsm2) (by omega) hv2 (.cons hor .nil) hp
          (by rw [hv2]; simp; omega)
        simpa [witnesses, modeOf',witnessBuffer,witnessSlot] using this

/-- **`witnesses`**: the witnesses of a rep in a mode, exactly `AbsStep.witnesses`, in order. -/
theorem witnesses_spec {ctx : eval.context.Ctx} {c : Ctx} {heap : eval.heap.Heap}
    (hE : RaiseEnv ctx c) (hwf : WfHeap ctx.program.exprs.nodes.val heap) (hsm : CellsSmall heap)
    (hroom : WitRoom heap) {p : eval.outcome.Place} {ρ : Place}
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap p.frame.val ρ.frame)
    {rep : eval.query.table.Rep} {a : ARep} (hr : RepRep ctx.program.exprs.nodes.val heap rep a)
    (mode : eval.query.astep.Mode) (hv : mode = .Values → ∀ q, a ≠ .top q)
    (hwr : 3 + repLen rep ≤ Usize.max) :
    ∃ ws heap', Lemma.Link.QueryLists.directWitnesses ctx heap p rep mode = .ok (ws, heap') ∧
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧ CellsSmall heap' ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 5 ∧
      List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap') ws.val
        (witnesses c ρ a (modeOf' mode)) := by
  unfold Lemma.Link.QueryLists.directWitnesses eval.query.astep.try_witnesses
  obtain ⟨⟨r,heap1,ws,⟨⟩⟩, h, eq, hx, hwf1, hsm1, hl, xs, hxs, hf⟩ := spec_imp_exists
    (push_witnesses_spec hE hwf hsm hroom hΦ hr mode hv (alloc.vec.Vec.new _) (by simp; omega))
  dsimp only at eq
  subst r
  refine ⟨ws, heap1, by simp [h,uncurry,plan.types.copied,
    core.result.Result.Insts.CoreOpsTry.branch], hx, hwf1, hsm1 hsm, hl, ?_⟩
  simpa [hxs] using hf

end Lemma.Link.QuerySearch
