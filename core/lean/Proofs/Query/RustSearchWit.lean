module

public import Proofs.Query.RustSearch
public import Proofs.Query.RustDepth
public import Proofs.Steps.ListsATop

/-! Part C7a of goal 5 (proof plan 2.5): the witnesses of `astep.rs` and the table of depths on a
grown heap.

- `depthRep_extend`: the table of depths of a heap holds for every heap that extends it
  (`HeapExtends`: the old cells keep their decodings, so their least depths), the transfer that
  `search` needs after each `step`.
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

/-! ## The table of depths on a grown heap -/

/-- The least depth of a cell that stands for something is kept when the heap is extended. -/
theorem cellDepth_extend {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    (hx : HeapExtends heap heap') {i n : Nat} (h : CellDepthLE nodes heap i n) (m : Nat) :
    CellDepthLE nodes heap' i m ↔ CellDepthLE nodes heap i m := by
  rcases h with ⟨v, hv, -⟩ | ⟨t, ht, -⟩ | ⟨I, hI, -⟩ | ⟨Φ, hΦ, -⟩
  · rw [cellDepth_value (Lists.repMono hx hv), cellDepth_value hv]
  · rw [cellDepth_thunk (Lists.thunkMono hx ht), cellDepth_thunk ht]
  · rw [cellDepth_instance (Lists.instanceMono hx hI), cellDepth_instance hI]
  · rw [cellDepth_frame (Lists.frameMono hx hΦ), cellDepth_frame hΦ]

/-- **`DepthRep` on a grown heap** (proof plan section 6): a table of depths of a heap is one of
every heap that extends it. -/
theorem depthRep_extend {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {d : eval.query.table.DepthTable} (hx : HeapExtends heap heap') (h : DepthRep nodes heap d) :
    DepthRep nodes heap' d := by
  intro i n hn
  obtain ⟨h1, h2⟩ := h i n hn
  exact ⟨(cellDepth_extend hx h1 n).mpr h1, fun m hm => h2 m ((cellDepth_extend hx h1 m).mp hm)⟩

/-! ## The values of the parts -/

theorem push_values_loop0_spec (parts : eval.query.table.Parts)
    (ws : alloc.vec.Vec eval.outcome.Outcome)
    (hroom : ws.val.length + parts.insts.items.val.length ≤ Usize.max) :
    eval.query.astep.push_values_loop0 ws parts 0#usize ⦃ r =>
      r.1.val = ws.val ++ parts.insts.items.val.map eval.outcome.Outcome.Val ∧
        r.2.1 = parts.lists ∧ r.2.2 = parts.other ⦄ := by
  unfold eval.query.astep.push_values_loop0
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec eval.outcome.Outcome × Usize =>
      parts.insts.items.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ parts.insts.items.val.length ∧
      q.1.val = ws.val ++ (parts.insts.items.val.take q.2.val).map eval.outcome.Outcome.Val)
  · rintro ⟨v, j⟩ ⟨hj, hv⟩
    dsimp only at hj hv ⊢
    unfold eval.query.astep.push_values_loop0.body
    by_cases hlt : j < alloc.vec.Vec.len parts.insts.items
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < parts.insts.items.val.length := by scalar_tac
      rw [vec_index_ok (List.getElem?_eq_getElem hlt'), bind_ok]
      obtain ⟨v1, hv1, hv1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v
        (eval.outcome.Outcome.Val parts.insts.items.val[j.val]) (by
          rw [hv]; simp [List.length_take]; omega))
      rw [hv1, bind_ok]
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
      rw [hj1, bind_ok, spec_ok]
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show j1.val ≤ _
        omega
      · show v1.val = _
        rw [hv1v, hv, hj1', List.take_succ_eq_append_getElem hlt']
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
      · show _ - j1.val < _ - j.val
        omega
    · simp only [hlt, ↓reduceIte, spec_ok, and_true]
      have hge : parts.insts.items.val.length ≤ j.val := by scalar_tac
      rw [hv, List.take_of_length_le hge]
  · exact ⟨by simp, by simp⟩

theorem push_values_loop1_spec (is : eval.query.table.IdSet)
    (ws : alloc.vec.Vec eval.outcome.Outcome)
    (hroom : ws.val.length + is.items.val.length ≤ Usize.max) :
    eval.query.astep.push_values_loop1 ws is 0#usize ⦃ r =>
      r.val = ws.val ++ is.items.val.map eval.outcome.Outcome.Val ⦄ := by
  unfold eval.query.astep.push_values_loop1
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec eval.outcome.Outcome × Usize => is.items.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ is.items.val.length ∧
      q.1.val = ws.val ++ (is.items.val.take q.2.val).map eval.outcome.Outcome.Val)
  · rintro ⟨v, j⟩ ⟨hj, hv⟩
    dsimp only at hj hv ⊢
    unfold eval.query.astep.push_values_loop1.body
    by_cases hlt : j < alloc.vec.Vec.len is.items
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < is.items.val.length := by scalar_tac
      rw [vec_index_ok (List.getElem?_eq_getElem hlt'), bind_ok]
      obtain ⟨v1, hv1, hv1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v
        (eval.outcome.Outcome.Val is.items.val[j.val]) (by
          rw [hv]; simp [List.length_take]; omega))
      rw [hv1, bind_ok]
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
      rw [hj1, bind_ok, spec_ok]
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show j1.val ≤ _
        omega
      · show v1.val = _
        rw [hv1v, hv, hj1', List.take_succ_eq_append_getElem hlt']
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
      · show _ - j1.val < _ - j.val
        omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : is.items.val.length ≤ j.val := by scalar_tac
      rw [hv, List.take_of_length_le hge]
  · exact ⟨by simp, by simp⟩

theorem push_values_loop2_spec (is : eval.query.table.IdSet)
    (ws : alloc.vec.Vec eval.outcome.Outcome)
    (hroom : ws.val.length + is.items.val.length ≤ Usize.max) :
    eval.query.astep.push_values_loop2 ws is 0#usize ⦃ r =>
      r.val = ws.val ++ is.items.val.map eval.outcome.Outcome.Val ⦄ := by
  unfold eval.query.astep.push_values_loop2
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec eval.outcome.Outcome × Usize => is.items.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ is.items.val.length ∧
      q.1.val = ws.val ++ (is.items.val.take q.2.val).map eval.outcome.Outcome.Val)
  · rintro ⟨v, j⟩ ⟨hj, hv⟩
    dsimp only at hj hv ⊢
    unfold eval.query.astep.push_values_loop2.body
    by_cases hlt : j < alloc.vec.Vec.len is.items
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < is.items.val.length := by scalar_tac
      rw [vec_index_ok (List.getElem?_eq_getElem hlt'), bind_ok]
      obtain ⟨v1, hv1, hv1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v
        (eval.outcome.Outcome.Val is.items.val[j.val]) (by
          rw [hv]; simp [List.length_take]; omega))
      rw [hv1, bind_ok]
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
      rw [hj1, bind_ok, spec_ok]
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show j1.val ≤ _
        omega
      · show v1.val = _
        rw [hv1v, hv, hj1', List.take_succ_eq_append_getElem hlt']
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
      · show _ - j1.val < _ - j.val
        omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : is.items.val.length ≤ j.val := by scalar_tac
      rw [hv, List.take_of_length_le hge]
  · exact ⟨by simp, by simp⟩

/-- The number of ids of the parts. -/
def partsLen (p : eval.query.table.Parts) : Nat :=
  p.insts.items.val.length + p.lists.items.val.length + p.other.items.val.length

/-- `push_values`: the instances, then the lists, then the other values of the parts. -/
theorem push_values_spec (ws : alloc.vec.Vec eval.outcome.Outcome) (parts : eval.query.table.Parts)
    (hroom : ws.val.length + partsLen parts ≤ Usize.max) :
    eval.query.astep.push_values ws parts ⦃ r =>
      r.val = ws.val ++ (parts.insts.items.val ++ parts.lists.items.val ++ parts.other.items.val).map
        eval.outcome.Outcome.Val ⦄ := by
  unfold eval.query.astep.push_values
  unfold partsLen at hroom
  obtain ⟨⟨w0, l0, o0⟩, h0, hw0, hl0, ho0⟩ :=
    spec_imp_exists (push_values_loop0_spec parts ws (by omega))
  dsimp only at hw0 hl0 ho0
  subst hl0 ho0
  rw [h0, bind_ok]
  show (do
    let ws2 ← eval.query.astep.push_values_loop1 w0 parts.lists 0#usize
    eval.query.astep.push_values_loop2 ws2 parts.other 0#usize) ⦃ _ ⦄
  obtain ⟨w1, h1, hw1⟩ := spec_imp_exists (push_values_loop1_spec parts.lists w0 (by
    rw [hw0]; simp; omega))
  rw [h1, bind_ok]
  apply spec_mono (push_values_loop2_spec parts.other w1 (by rw [hw1, hw0]; simp; omega))
  intro r hr
  rw [hr, hw1, hw0]
  simp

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

theorem vpush_ok {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < Usize.max) :
    ∃ w : alloc.vec.Vec α, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] := by
  obtain ⟨w, hw, hv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v x h)
  exact ⟨w, hw, hv⟩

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
      let ws2 ← eval.query.astep.push_values ws1 parts
      ok (heap1, ws2)) ⦃ WitPost nodes heap ws (W ++ partOuts q) ⦄ := by
  obtain ⟨ws2, h2, hv2⟩ := spec_imp_exists (push_values_spec ws1 parts hroom)
  rw [h2, bind_ok, spec_ok]
  refine ⟨hx, hwf1, hsm1, hlen, pre ++ _, by rw [hv2, hws1, List.append_assoc], ?_⟩
  exact List.rel_append hpre ((parts_outcomes hp).imp fun _ _ h => Lists.outcomeMono hx h)

/-- **`push_witnesses`**: the witnesses of a rep in a mode, exactly `AbsStep.witnesses`, in order. -/
theorem push_witnesses_spec {ctx : eval.context.Ctx} {c : Ctx} {heap : eval.heap.Heap}
    (hE : RaiseEnv ctx c) (hwf : WfHeap ctx.program.exprs.nodes.val heap) (hsm : CellsSmall heap)
    (hroom : WitRoom heap) {p : eval.outcome.Place} {ρ : Place}
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap p.frame.val ρ.frame)
    {rep : eval.query.table.Rep} {a : ARep} (hr : RepRep ctx.program.exprs.nodes.val heap rep a)
    (mode : eval.query.astep.Mode) (hv : mode = .Values → ∀ q, a ≠ .top q)
    (ws : alloc.vec.Vec eval.outcome.Outcome) (hwr : ws.val.length + 3 + repLen rep ≤ Usize.max) :
    eval.query.astep.push_witnesses ctx heap p rep mode ws ⦃
      WitPost ctx.program.exprs.nodes.val heap ws (witnesses c ρ a (modeOf' mode)) ⦄ := by
  unfold WitRoom at hroom
  rcases rep with parts | r | ⟨f, parts⟩ <;> rcases a with q | r' | ⟨f', q⟩ <;>
    simp only [RepRep] at hr
  · simp only [repLen] at hwr
    cases mode with
    | Values => exact absurd rfl (hv rfl q)
    | Pass =>
      obtain ⟨o, heap2, ho, hx, hl, hsm2, hwf2, hor⟩ := present_witness_spec hE hwf hsm (by omega) hΦ
      obtain ⟨ws2, h2, hv2⟩ := vpush_ok ws o (by omega)
      simp only [eval.query.astep.push_witnesses, ho, bind_ok]
      show (do
        let (heap1, ws1) ← (do let ws2 ← ws.push o; ok (heap2, ws2))
        let ws3 ← eval.query.astep.push_values ws1 parts
        ok (heap1, ws3)) ⦃ _ ⦄
      rw [h2, bind_ok, bind_ok]
      have := push_after hx hwf2 (fun _ => hsm2) (by omega) hv2 (.cons hor .nil) hr
        (by rw [hv2]; simp; omega)
      simpa [witnesses, modeOf'] using this
    | Cond =>
      obtain ⟨o, heap2, ho, hx, hl, hsm2, hwf2, hor⟩ := present_witness_spec hE hwf hsm (by omega) hΦ
      obtain ⟨ws2, h2, hv2⟩ := vpush_ok ws o (by omega)
      obtain ⟨⟨i, heap3⟩, h3, hg3, hi3⟩ := spec_imp_exists
        (Lists.value_bool_spec (nodes := ctx.program.exprs.nodes.val) heap2 true hwf2 (by omega))
      dsimp only at hg3 hi3
      obtain ⟨ws3, h3', hv3⟩ := vpush_ok ws2 (eval.outcome.Outcome.Val i) (by rw [hv2]; simp; omega)
      obtain ⟨⟨i1, heap4⟩, h4, hg4, hi4⟩ := spec_imp_exists
        (Lists.value_bool_spec (nodes := ctx.program.exprs.nodes.val) heap3 false hg3.2.1
          (by have := hg3.2.2.1; omega))
      dsimp only at hg4 hi4
      obtain ⟨ws4, h4', hv4⟩ := vpush_ok ws3 (eval.outcome.Outcome.Val i1)
        (by rw [hv3, hv2]; simp; omega)
      simp only [eval.query.astep.push_witnesses, ho, bind_ok]
      show (do
        let (heap1, ws1) ← (do
          let ws2 ← ws.push o
          let (i, heap3) ← eval.cells.value_bool heap2 true
          let ws3 ← ws2.push (eval.outcome.Outcome.Val i)
          let (i1, heap4) ← eval.cells.value_bool heap3 false
          let ws4 ← ws3.push (eval.outcome.Outcome.Val i1)
          ok (heap4, ws4))
        let ws5 ← eval.query.astep.push_values ws1 parts
        ok (heap1, ws5)) ⦃ _ ⦄
      rw [h2, bind_ok, h3, bind_ok]
      show (do
        let (heap1, ws1) ← (do
          let ws3 ← ws2.push (eval.outcome.Outcome.Val i)
          let (i1, heap4) ← eval.cells.value_bool heap3 false
          let ws4 ← ws3.push (eval.outcome.Outcome.Val i1)
          ok (heap4, ws4))
        let ws5 ← eval.query.astep.push_values ws1 parts
        ok (heap1, ws5)) ⦃ _ ⦄
      rw [h3', bind_ok, h4, bind_ok]
      show (do
        let (heap1, ws1) ← (do
          let ws4 ← ws3.push (eval.outcome.Outcome.Val i1)
          ok (heap4, ws4))
        let ws5 ← eval.query.astep.push_values ws1 parts
        ok (heap1, ws5)) ⦃ _ ⦄
      rw [h4', bind_ok, bind_ok]
      have hx34 := heapExtends_trans hg3.1 hg4.1
      have := push_after (heapExtends_trans hx hx34) hg4.2.1
        (fun _ => hg4.2.2.2 (hg3.2.2.2 hsm2)) (by have := hg3.2.2.1; have := hg4.2.2.1; omega)
        (ws := ws) (ws1 := ws4) (pre := [o, .Val i, .Val i1]) (by rw [hv4, hv3, hv2]; simp)
        (.cons (Lists.outcomeMono hx34 hor) (.cons (.val (Lists.repMono hg4.1 hi3)) (.cons (.val hi4) .nil)))
        hr (by rw [hv4, hv3, hv2]; simp; omega)
      simpa [witnesses, modeOf'] using this
  · obtain ⟨ws1, h1, hv1⟩ := vpush_ok ws (eval.outcome.Outcome.Val r) (by omega)
    simp only [eval.query.astep.push_witnesses, h1, bind_ok, spec_ok]
    refine ⟨heapExtends_refl heap, hwf, id, Nat.le_add_right _ _, [.Val r], hv1, ?_⟩
    cases mode <;> exact .cons (.val hr) .nil
  · obtain ⟨rfl, hp⟩ := hr
    simp only [repLen] at hwr
    cases mode with
    | Values =>
      simp only [eval.query.astep.push_witnesses, bind_ok]
      have := push_after (heapExtends_refl heap) hwf id (by omega) (ws := ws) (ws1 := ws) (pre := []) (W := [])
        (by simp) .nil hp (by omega)
      cases f <;> simpa [witnesses, modeOf'] using this
    | Pass =>
      cases f with
      | false =>
        simp only [eval.query.astep.push_witnesses, bind_ok, Bool.false_eq_true, ↓reduceIte]
        have := push_after (heapExtends_refl heap) hwf id (by omega) (ws := ws) (ws1 := ws) (pre := []) (W := [])
          (by simp) .nil hp (by omega)
        simpa [witnesses, modeOf'] using this
      | true =>
        obtain ⟨o, heap2, ho, hx, hl, hsm2, hwf2, hor⟩ :=
          final_witness_spec hE hwf hsm (by omega) hΦ
        obtain ⟨ws2, h2, hv2⟩ := vpush_ok ws o (by omega)
        simp only [eval.query.astep.push_witnesses, ↓reduceIte, ho, bind_ok]
        show (do
          let (heap1, ws1) ← (do let ws2 ← ws.push o; ok (heap2, ws2))
          let ws3 ← eval.query.astep.push_values ws1 parts
          ok (heap1, ws3)) ⦃ _ ⦄
        rw [h2, bind_ok, bind_ok]
        have := push_after hx hwf2 (fun _ => hsm2) (by omega) hv2 (.cons hor .nil) hp
          (by rw [hv2]; simp; omega)
        simpa [witnesses, modeOf'] using this
    | Cond =>
      cases f with
      | false =>
        simp only [eval.query.astep.push_witnesses, bind_ok, Bool.false_eq_true, ↓reduceIte]
        have := push_after (heapExtends_refl heap) hwf id (by omega) (ws := ws) (ws1 := ws) (pre := []) (W := [])
          (by simp) .nil hp (by omega)
        simpa [witnesses, modeOf'] using this
      | true =>
        obtain ⟨o, heap2, ho, hx, hl, hsm2, hwf2, hor⟩ :=
          final_witness_spec hE hwf hsm (by omega) hΦ
        obtain ⟨ws2, h2, hv2⟩ := vpush_ok ws o (by omega)
        simp only [eval.query.astep.push_witnesses, ↓reduceIte, ho, bind_ok]
        show (do
          let (heap1, ws1) ← (do let ws2 ← ws.push o; ok (heap2, ws2))
          let ws3 ← eval.query.astep.push_values ws1 parts
          ok (heap1, ws3)) ⦃ _ ⦄
        rw [h2, bind_ok, bind_ok]
        have := push_after hx hwf2 (fun _ => hsm2) (by omega) hv2 (.cons hor .nil) hp
          (by rw [hv2]; simp; omega)
        simpa [witnesses, modeOf'] using this

/-- **`witnesses`**: the witnesses of a rep in a mode, exactly `AbsStep.witnesses`, in order. -/
theorem witnesses_spec {ctx : eval.context.Ctx} {c : Ctx} {heap : eval.heap.Heap}
    (hE : RaiseEnv ctx c) (hwf : WfHeap ctx.program.exprs.nodes.val heap) (hsm : CellsSmall heap)
    (hroom : WitRoom heap) {p : eval.outcome.Place} {ρ : Place}
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap p.frame.val ρ.frame)
    {rep : eval.query.table.Rep} {a : ARep} (hr : RepRep ctx.program.exprs.nodes.val heap rep a)
    (mode : eval.query.astep.Mode) (hv : mode = .Values → ∀ q, a ≠ .top q)
    (hwr : 3 + repLen rep ≤ Usize.max) :
    ∃ ws heap', eval.query.astep.witnesses ctx heap p rep mode = .ok (ws, heap') ∧
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧ CellsSmall heap' ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 5 ∧
      List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap') ws.val
        (witnesses c ρ a (modeOf' mode)) := by
  unfold eval.query.astep.witnesses
  obtain ⟨⟨heap1, ws⟩, h, hx, hwf1, hsm1, hl, xs, hxs, hf⟩ := spec_imp_exists
    (push_witnesses_spec hE hwf hsm hroom hΦ hr mode hv (alloc.vec.Vec.new _) (by simp; omega))
  rw [h, bind_ok]
  refine ⟨ws, heap1, rfl, hx, hwf1, hsm1 hsm, hl, ?_⟩
  simpa [hxs] using hf

end Lemma.Link.QuerySearch
