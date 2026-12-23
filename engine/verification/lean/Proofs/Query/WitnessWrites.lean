module
public import Proofs.Query.WitnessItems
public import Proofs.ExecutionStated

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom QuerySearch Lemma.eval Lemma.eval.query.astep Lemma.plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {stride : Usize} {ctx : context.Ctx} {c : Ctx}
    {p : outcome.Place} {ρ : Place} {h : heap.Heap} {parts : query.table.Parts}

private abbrev WitnessPushResult (M : Type) := Result (core.result.Result Unit storage.Stop ×
  heap.Heap × alloc.vec.Vec outcome.Outcome × M)

private def WitnessRun (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (checked : WitnessPushResult M) (ordinary : WitnessPushResult Unit) : Prop :=
  ∃ writes, Addressable m.bits writes ∧ ∃ next dst heap,
    (checked = ok (core.result.Result.Ok (),heap,dst,next) ∧ live next (prior ++ writes) ∧
      Passed m (prior ++ writes) ∧ ordinary = ok (core.result.Result.Ok (),heap,dst,())) ∨
    ∃ reason, checked = ok (core.result.Result.Err reason,heap,dst,next) ∧
      GrowthStop m (prior ++ writes) reason

namespace WitnessRun

private theorem extend {checked : WitnessPushResult M} {ordinary : WitnessPushResult Unit}
    {writes : List Event} (fits : Addressable m.bits writes)
    (rest : WitnessRun m live (prior ++ writes) checked ordinary) :
    WitnessRun m live prior checked ordinary := by
  obtain ⟨ys,bill,tail⟩ := rest
  exact ⟨_,fits.append bill,by rwa [← List.append_assoc]⟩

private theorem stop {checked : WitnessPushResult M} {ordinary : WitnessPushResult Unit}
    {writes : List Event} {v : alloc.vec.Vec outcome.Outcome} {reason : storage.Stop} (fits : Addressable m.bits writes)
    (denied : GrowthStop m (prior ++ writes) reason)
    (halt : checked = ok (core.result.Result.Err reason,h,v,state)) :
    WitnessRun m live prior checked ordinary :=
  ⟨_,fits,state,v,h,.inr ⟨_,halt,denied⟩⟩

private theorem store {checked : WitnessPushResult M} {ordinary : WitnessPushResult Unit}
    {v : alloc.vec.Vec outcome.Outcome} {x : outcome.Outcome}
    (slots : SlotsAt outcome.Outcome host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (small : v.val.length < Usize.max) (bytes : (v.val.length + 1) * stride.val < 2 ^ (m.bits - 1))
    (halt : ∀ s reason, plan.typing.Slot.Blanket.store host state v x = ok (core.result.Result.Err reason,s,v) →
      checked = ok (core.result.Result.Err reason,h,v,s))
    (resume : ∀ ys s dst, plan.typing.Slot.Blanket.store host state v x = ok (core.result.Result.Ok (),s,dst) →
      v.push x = ok dst → live s (prior ++ ys) → Passed m (prior ++ ys) →
      WitnessRun m live (prior ++ ys) checked ordinary) :
    WitnessRun m live prior checked ordinary := by
  obtain ⟨g,s,⟨dst,write,push,active,pass⟩ | ⟨reason,write,refused⟩⟩ :=
    slots.write width here paid x small
  · exact extend (Growth.push_layout g bytes) (resume _ s dst write push active pass)
  · exact stop (Growth.push_layout g bytes) refused (halt s reason write)

private theorem values (slots : SlotsAt outcome.Outcome host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (small : v.val.length + partsLen parts ≤ Usize.max)
    (bytes : (v.val.length + partsLen parts) * stride.val < 2 ^ (m.bits - 1)) :
    WitnessRun m live prior (do
      let (r,out,next) ← push_values (plan.typing.Slot.Blanket outcome.Outcome host) v parts state
      ok (r,h,out,next)) (do
      let (r,out,next) ← push_values witnessSlot v parts ()
      ok (r,h,out,next)) := by
  obtain ⟨dst,direct,eq⟩ := push_values_spec v parts small
  have fit : dst.val.length * stride.val < 2 ^ (m.bits - 1) := by
    simpa [eq,partsLen,Nat.add_assoc] using bytes
  obtain ⟨xs,cost,s,⟨call,active,pass⟩ | ⟨reason,partialRow,call,denied⟩⟩ :=
    slots.witness_values width here paid eq fit
  · exact ⟨_,cost,s,dst,h,.inl ⟨by simp [call,uncurry],active,pass,by simp [direct,uncurry]⟩⟩
  · exact stop (state := s) (h := h) (v := partialRow) cost denied (by simp [call,uncurry])

end WitnessRun

def WitnessCell {T : Type} (m : Machine) (live : M → List Event → Prop)
    (prior : List Event) (call : Result (core.result.Result T storage.Stop × M × heap.Heap))
    (x : T) (out : heap.Heap) : Prop :=
  ∃ writes, Addressable m.bits writes ∧ ∃ next,
    (call = ok (core.result.Result.Ok x,next,out) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
    ∃ reason partialHeap, call = ok (core.result.Result.Err reason,next,partialHeap) ∧
      GrowthStop m (prior ++ writes) reason

theorem StrictHost.witness_boolean (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {t : Bool} {id : Usize} {out : heap.Heap}
    (room : h.cells.val.length + 2 ≤ Usize.max)
    (cells : (h.cells.val.length + 1) * 96 < 2 ^ (m.bits - 1))
    (items : 65536 * 4 < 2 ^ (m.bits - 1))
    (ordinary : Lemma.eval.cells.value_bool h t = ok (id,out)) :
    WitnessCell m live prior (Lemma.eval.cells.OperandBuffer.Blanket.boolean host state h t) id out := by
  obtain ⟨_,cost,next,run⟩ := b.magnitudes.single (bound := h.cells.val.length)
    (length := 0) (d := .Bool t) width here paid trivial room le_rfl ordinary
  refine ⟨_,cost.layout cells (by simpa using items),next,?_⟩
  rcases run with ⟨call,active,granted⟩ | ⟨reason,call,stop⟩
  · exact .inl ⟨by simp [Lemma.eval.cells.OperandBuffer.Blanket.boolean,heap.Heap.try_bool,call,uncurry],
      active,granted⟩
  · exact .inr ⟨reason,h,by simp [Lemma.eval.cells.OperandBuffer.Blanket.boolean,heap.Heap.try_bool,
      call,uncurry],stop⟩

private theorem StrictHost.witness_missing (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h)
    (frame : FrameRep ctx.program.exprs.nodes.val h p.frame.val ρ.frame)
    (room : h.cells.val.length + 4 ≤ Usize.max)
    (cells : (h.cells.val.length + 3) * 96 < 2 ^ (m.bits - 1))
    (items : max 65536 h.cells.val.length * 16 < 2 ^ (m.bits - 1))
    {answer : outcome.Outcome} {out : heap.Heap}
    (ordinary : present_witness ctx h p = ok (answer,out)) :
    WitnessCell m live prior (WitnessBuffer.Blanket.missing host state ctx h p) answer out := by
  obtain ⟨_,cost,next,run⟩ := b.raise_single width here paid env wf frame room .present ordinary
  refine ⟨_,cost.layout le_rfl (by have := Nat.le_max_left 65536 h.cells.val.length; omega) cells items,next,?_⟩
  rcases run with ⟨call,active,granted⟩ | ⟨reason,partialHeap,call,_,_,stop⟩
  · exact .inl ⟨by simp [WitnessBuffer.Blanket.missing,call,uncurry],active,granted⟩
  · exact .inr ⟨reason,partialHeap,by simp [WitnessBuffer.Blanket.missing,call,uncurry],stop⟩

private theorem StrictHost.witness_failure (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h)
    (frame : FrameRep ctx.program.exprs.nodes.val h p.frame.val ρ.frame)
    (room : h.cells.val.length + 4 ≤ Usize.max)
    (cells : (h.cells.val.length + 3) * 96 < 2 ^ (m.bits - 1))
    (items : max 65536 h.cells.val.length * 16 < 2 ^ (m.bits - 1))
    {answer : outcome.Outcome} {out : heap.Heap}
    (ordinary : final_witness ctx h p = ok (answer,out)) :
    WitnessCell m live prior (WitnessBuffer.Blanket.failure host state ctx h p) answer out := by
  obtain ⟨_,cost,next,run⟩ := b.raise_single width here paid env wf frame room .empty ordinary
  have fit : 2 * 16 < 2 ^ (m.bits - 1) := lt_of_le_of_lt
    (Nat.mul_le_mul_right 16 ((by decide : 2 ≤ 65536).trans (Nat.le_max_left ..))) items
  refine ⟨_,cost.layout le_rfl fit cells items,next,?_⟩
  rcases run with ⟨call,active,granted⟩ | ⟨reason,partialHeap,call,_,_,stop⟩
  · exact .inl ⟨by simp [WitnessBuffer.Blanket.failure,call,uncurry],active,granted⟩
  · exact .inr ⟨reason,partialHeap,by simp [WitnessBuffer.Blanket.failure,call,uncurry],stop⟩

private theorem WitnessRun.cell {T : Type} {x : T} {out : heap.Heap} {call}
    {checked : WitnessPushResult M} {ordinary : WitnessPushResult Unit} {v : alloc.vec.Vec outcome.Outcome}
    (result : WitnessCell m live prior call x out)
    (halt : ∀ s reason heap, call = ok (core.result.Result.Err reason,s,heap) →
      checked = ok (core.result.Result.Err reason,heap,v,s))
    (resume : ∀ ys s, call = ok (core.result.Result.Ok x,s,out) → live s (prior ++ ys) → Passed m (prior ++ ys) →
      WitnessRun m live (prior ++ ys) checked ordinary) :
    WitnessRun m live prior checked ordinary := by
  obtain ⟨_,cost,next,⟨run,active,granted⟩ | ⟨reason,heap,run,denied⟩⟩ := result
  · exact extend cost (resume _ next run active granted)
  · exact stop cost denied (halt next reason heap run)

/-- The values of a top condition include two Boolean witnesses. Each
is interned before the corresponding outcome slot becomes visible. -/
private theorem StrictHost.push_checked (b : StrictHost host m live)
    (slots : SlotsAt outcome.Outcome host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h) (prec : c.δ = δRust)
    (frame : FrameRep ctx.program.exprs.nodes.val h p.frame.val ρ.frame)
    (small : CellsSmall h) (room : WitRoom h)
    (cells : (h.cells.val.length + 5) * 96 < 2 ^ (m.bits - 1))
    (items : max 65536 h.cells.val.length * 16 < 2 ^ (m.bits - 1))
    (rep : query.table.Rep) (mode : Mode)
    (safe : mode = .Values → ∀ parts, rep ≠ .Top parts)
    (count : 3 + repLen rep ≤ Usize.max)
    (bytes : (3 + repLen rep) * stride.val < 2 ^ (m.bits - 1)) :
    WitnessRun m live prior
      (push_witnesses (WitnessBuffer.Blanket host) ctx h p rep mode (alloc.vec.Vec.new _) state)
      (push_witnesses witnessBuffer ctx h p rep mode (alloc.vec.Vec.new _) ()) := by
  have he : RaiseEnv ctx c := ⟨env.1,wf.1,prec,wf.2.2.2.2⟩
  have valid := wf.2.2.1
  unfold WitRoom at room
  let ws := alloc.vec.Vec.new outcome.Outcome
  have zero : ws.val.length = 0 := by simp [ws]
  cases rep with
  | Single id =>
    simp only [push_witnesses]
    apply WitnessRun.store (h := h) (v := ws) (x := .Val id) slots width here paid
      (by omega) (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) bytes)
    · intro s reason write
      simp [ws] at write
      simp [write,uncurry,ws]
    intro ys s dst write pushed active pass
    refine ⟨[],by simp [Addressable],s,dst,h,.inl ⟨?_,by simpa using active,
      by simpa using pass,?_⟩⟩
    · simp [ws] at write
      simp [write,uncurry]
    · unfold ws at pushed
      simp [Lemma_irPlanTypingSlot.store,pushed,uncurry]
  | Plain f parts =>
    simp only [repLen] at count bytes
    cases mode <;> cases f <;> simp only [push_witnesses,bind_ok,Bool.false_eq_true,↓reduceIte]
    any_goals
      exact WitnessRun.values (v := ws) (parts := parts) (h := h) slots width here paid
          (by omega) (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) bytes)
    all_goals
      obtain ⟨o,h1,ordinary,_⟩ := final_witness_spec (p := p) (ρ := ρ) he valid small (by omega) frame
      apply WitnessRun.cell (v := ws) (b.witness_failure (ρ := ρ) width here paid env wf frame
        (by omega) (by omega) items ordinary)
      · intro s reason partialHeap fail
        simp [fail,uncurry,ws,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      intro ys s created active pass
      simp only [created,uncurry,bind_ok,Lemma_irEvalQueryAstepWitnessBuffer.failure,
        ordinary,core.result.Result.Insts.CoreOpsTry.branch]
      apply WitnessRun.store (h := h1) (v := ws) (x := o) slots width active pass (by omega)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) bytes)
      · intro t reason fail
        unfold ws at fail
        simp [plan.typing.Slot.Blanket,fail,uncurry,ws,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      intro zs t dst write push still accepted
      have len := alloc.vec.Vec.push_spec ws o (by omega)
      rw [push,spec_ok] at len
      have one : dst.val.length = 1 := by rw [len]; simp [ws]
      unfold ws at write push
      simp only [plan.typing.Slot.Blanket,write,Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok]
      exact WitnessRun.values (v := dst) (parts := parts) (h := h1) slots width still accepted
        (by omega) (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) bytes)
  | Top parts =>
    simp only [repLen] at count bytes
    obtain ⟨o,h1,ordinary,_,size,_,wf1,_⟩ :=
      present_witness_spec (p := p) (ρ := ρ) he valid small (by omega) frame
    cases mode
    case Values => exact absurd rfl (safe rfl parts)
    all_goals
      simp only [push_witnesses]
      apply WitnessRun.cell (v := ws) (b.witness_missing (ρ := ρ) width here paid env wf frame
        (by omega) (by omega) items ordinary)
      · intro s reason partialHeap fail
        simp [fail,uncurry,ws,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      intro ys s created active pass
      simp only [created,uncurry,bind_ok,Lemma_irEvalQueryAstepWitnessBuffer.missing,
        ordinary,core.result.Result.Insts.CoreOpsTry.branch]
      apply WitnessRun.store (h := h1) (v := ws) (x := o) slots width active pass (by omega)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) bytes)
      · intro t reason fail
        unfold ws at fail
        simp [plan.typing.Slot.Blanket,fail,uncurry,ws,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      intro zs t dst write push still accepted
      have len := alloc.vec.Vec.push_spec ws o (by omega)
      rw [push,spec_ok] at len
      have one : dst.val.length = 1 := by rw [len]; simp [ws]
      unfold ws at write push
      simp only [plan.typing.Slot.Blanket,write,Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok]
    · exact WitnessRun.values (v := dst) (parts := parts) (h := h1) slots width still accepted
        (by omega) (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) bytes)
    obtain ⟨⟨id2,h2⟩,create2,growth2,_⟩ := spec_imp_exists
      (Lists.value_bool_spec (nodes := ctx.program.exprs.nodes.val) h1 true wf1 (by omega))
    dsimp only at create2 growth2
    have size2 := growth2.2.2.1
    have wf2 := growth2.2.1
    apply WitnessRun.cell (v := dst) (b.witness_boolean width still accepted
      (by omega) (by omega) (by omega) create2)
    · intro s reason partialHeap fail
      simp [fail,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    intro xs2 s2 returned2 active2 granted2
    simp only [returned2,uncurry,bind_ok,Lemma_irEvalCellsOperandBuffer.boolean,
      create2]
    apply WitnessRun.store (h := h2) (v := dst) (x := .Val id2) slots width active2 granted2
      (by omega) (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) bytes)
    · intro next reason fail
      simp [fail,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    intro ts2 next2 row2 written2 push2 live2 pass2
    have add2 := alloc.vec.Vec.push_spec dst (.Val id2) (by omega)
    rw [push2,spec_ok] at add2
    have len2 : row2.val.length = 2 := by rw [add2]; simp [one]
    simp only [written2,push2,uncurry,
      bind_ok]
    obtain ⟨⟨id3,h3⟩,create3,growth3,_⟩ := spec_imp_exists
      (Lists.value_bool_spec (nodes := ctx.program.exprs.nodes.val) h2 false wf2 (by omega))
    dsimp only at create3 growth3
    have size3 := growth3.2.2.1
    have wf3 := growth3.2.1
    apply WitnessRun.cell (v := row2) (b.witness_boolean width live2 pass2
      (by omega) (by omega) (by omega) create3)
    · intro s reason partialHeap fail
      simp [fail,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    intro xs3 s3 returned3 active3 granted3
    simp only [returned3,uncurry,bind_ok,
      create3]
    apply WitnessRun.store (h := h3) (v := row2) (x := .Val id3) slots width active3 granted3
      (by omega) (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) bytes)
    · intro next reason fail
      simp [fail,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    intro ts3 next3 row3 written3 push3 live3 pass3
    have add3 := alloc.vec.Vec.push_spec row2 (.Val id3) (by omega)
    rw [push3,spec_ok] at add3
    have len3 : row3.val.length = 3 := by rw [add3]; simp [len2]
    simp only [written3,push3,uncurry,
      bind_ok]
    exact WitnessRun.values (v := row3) (parts := parts) (h := h3) slots width live3 pass3
      (by omega) (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) bytes)

/-- Every granted search obtains exactly the ordered abstract witnesses.
A declined cell or a declined vector leaves a prefix ending at the first
refused request, including the host history before the search. -/
theorem StrictHost.witnesses_checked (b : StrictHost host m live)
    (slots : SlotsAt outcome.Outcome host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h) (prec : c.δ = δRust)
    (frame : FrameRep ctx.program.exprs.nodes.val h p.frame.val ρ.frame)
    (small : CellsSmall h) (room : WitRoom h)
    (cells : (h.cells.val.length + 5) * 96 < 2 ^ (m.bits - 1))
    (items : max 65536 h.cells.val.length * 16 < 2 ^ (m.bits - 1))
    {rep : query.table.Rep} {a : ARep}
    (hr : RepRep ctx.program.exprs.nodes.val h rep a)
    (mode : Mode) (safe : mode = .Values → ∀ q, a ≠ .top q)
    (count : 3 + repLen rep ≤ Usize.max)
    (bytes : (3 + repLen rep) * stride.val < 2 ^ (m.bits - 1)) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      try_witnesses (WitnessBuffer.Blanket host) ctx h p rep mode state ⦃ r => r.2.2 = next ∧
        match r.1 with
        | .Ok xs => live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
            Lemma.Link.QueryLists.directWitnesses ctx h p rep mode = ok (xs,r.2.1) ∧ HeapExtends h r.2.1 ∧
            WfHeap ctx.program.exprs.nodes.val r.2.1 ∧ CellsSmall r.2.1 ∧
            r.2.1.cells.val.length ≤ h.cells.val.length + 5 ∧
            List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val r.2.1) xs.val
              (AbsStep.witnesses c ρ a (modeOf' mode))
        | .Err reason => reason = .Refused ∧ GrowthStop m (prior ++ writes) reason ∧
            ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
              m.grants (prior ++ before) bytes = false ⦄ := by
  have allowed : mode = .Values → ∀ parts, rep ≠ .Top parts := by
    rintro eq parts rfl
    cases a with
    | top q => exact safe eq q rfl
    | _ => simp [RepRep] at hr
  obtain ⟨writes,space,next,dst,out,⟨call,active,granted,ordinary⟩ | ⟨reason,call,stop⟩⟩ :=
    b.push_checked slots width here paid env wf prec frame small room cells items rep mode
      allowed count bytes
  all_goals
    refine ⟨writes,space,next,?_⟩
    unfold try_witnesses
  · have direct : Lemma.Link.QueryLists.directWitnesses ctx h p rep mode = ok (dst,out) := by
      unfold Lemma.Link.QueryLists.directWitnesses try_witnesses
      simp only [ordinary,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied]
    obtain ⟨xs,h1,run,post⟩ := witnesses_spec (ρ := ρ) (p := p) (c := c)
      ⟨env.1,wf.1,prec,wf.2.2.2.2⟩ wf.2.2.1 small room frame hr mode safe count
    rw [direct,ok.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
    exact ⟨trivial,active,granted,direct,post⟩
  · obtain ⟨refused,witnessed⟩ := stop.denied paid space
    have denial : try_witnesses (WitnessBuffer.Blanket host) ctx h p rep mode state =
        ok (.Err reason,out,next) := by
      simp [try_witnesses,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    rw [try_witnesses] at denial
    rw [denial,spec_ok]
    exact ⟨rfl,refused,stop,witnessed⟩

end Lemma.Ir.Execution
