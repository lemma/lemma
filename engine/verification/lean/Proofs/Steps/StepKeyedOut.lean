module
public import Proofs.Steps.KeyedOut
public import Proofs.Steps.KeyedInputs
public import Proofs.Steps.StepKeyedElement

/-! `keyed_rows` and `keyed_out` with the cells that they add counted by the distinct
sources that they raise: one for the subject and one for each source (a requirement that is raised
twice makes one source). The weaker count by requirements does not give the growth
of the rule of a place (`StepAt`), which counts the distinct places read. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Link.Lists

namespace Lemma.Proofs

open Lemma.Ir

theorem kd2_keyed_rows_spec (hraise : KdRaiseAllR) (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (c : Ctx) (frame : Usize) (Φ : Frame) (index : Bool) (rows : alloc.vec.Vec eval.heap.Row)
    (vs : Slice Usize) (rl : List (Instance × List Value)) (hpe : PureEnvR ctx heap c)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hrows : RowsRep ctx.program.exprs.nodes.val heap (vs.val.map (·.val)) rows.val rl)
    (hlay : KeyedLayout heap 0 rows.val (vs.val.map (·.val)))
    (hl30 : rows.val.length ≤ stepRoom) (hvl : vs.val.length ≤ heapRoom)
    (fit : (rl.map fun r => r.2.length + 1).sum ≤ vs.val.length)
    (hroom : heap.cells.val.length + Kd2Growth c Φ index rl + 1 < Usize.max)
    (hreqcap : (KdReqs index rl).length < Usize.max)
    (hlast : Lemma.Link.RowsKeyParts rl) :
    ∃ o out, eval.keyed.try_keyed_rows directSources directLimbs
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer Usize)
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer Bool) directIds
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot _)
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot _)
      plan.occurrences.Direct.Insts.Lemma_irEvalKeyedIssueBuffer
      plan.occurrences.Direct.Insts.Lemma_irEvalCellsOperandBuffer
      plan.occurrences.Direct.Insts.Lemma_irEvalKeyedTableWriter
      ctx heap frame index rows vs () = ok (.Ok o,out,()) ∧
      Grew ctx.program.exprs.nodes.val heap out (Kd2Growth c Φ index rl) ∧
        OptOutcomeRep ctx.program.exprs.nodes.val out (some o) (KdRows c Φ index rl) := by
  have hparts := (kd_flat_le_sum rl).trans (fit.trans (Slice.length_ineq vs))
  have hp51 := (kd_flat_le_sum rl).trans (fit.trans hvl)
  have hd1 : (alloc.vec.Vec.deref rows).val = rows.val := deref_val _
  have hrows' : RowsRep ctx.program.exprs.nodes.val heap (vs.val.map (·.val))
      (alloc.vec.Vec.deref rows).val rl := by
    rw [hd1]; exact hrows
  obtain ⟨empties,emptyRun,hE⟩ :=
    kd_empty_parts_spec heap rows.deref vs rl hrows' (by simpa using hparts)
  obtain ⟨conflicting,conflictRun,hconf⟩ := kd_conflict_rows_spec heap rows.deref vs rl hrows'
    (by rw [hd1]; have : 4294967295 ≤ Usize.max := (by scalar_tac); omega) fit
  simp only [Merge.GroupHost.direct,Merge.KeyHost.direct,Merge.SortHost.direct] at conflictRun
  simp only [eval.keyed.try_keyed_rows,emptyRun,bind_ok,uncurry,
    core.result.Result.Insts.CoreOpsTry.branch,directSources,conflictRun]
  have hkeys : conflictKeys rl = (conflicting.val.map (·.val)).map (kdKeyOf rl) := by
    rw [hconf, kd_conflictKeys_eq]
  obtain ⟨distinct,dc,hdist⟩ := spec_imp_exists (alloc.vec.Vec.is_empty.spec conflicting)
  obtain ⟨b,bc,hb⟩ := spec_imp_exists (alloc.vec.Vec.is_empty.spec empties)
  rw [dc,bind_ok,bc,bind_ok]
  have hwf : WfHeap ctx.program.exprs.nodes.val heap := hpe.2.2.1
  have hlE : empties.val.length = (emptyParts rl).length := by simpa [ids] using hE.length_eq
  have hbt : b = true ↔ emptyParts rl = [] := by
    rw [hb]; simp [hlE]
  have hdt : distinct = true ↔ Distinct rl := by
    rw [hdist, kd_distinct_iff, hkeys]; simp
  have hgrow : 1 ≤ Kd2Growth c Φ index rl := by unfold Kd2Growth; omega
  have hlen : heap.cells.val.length + 2 ≤ Usize.max := by omega
  -- the leaves
  have leafBool : ∀ x : Bool, eval.cells.value_bool heap x ⦃ r =>
      Grew ctx.program.exprs.nodes.val heap r.2 (Kd2Growth c Φ index rl) ∧
        OptOutcomeRep ctx.program.exprs.nodes.val r.2 (some (eval.outcome.Outcome.Val r.1))
          (some (.val (.bool x))) ⦄ := by
    intro x
    apply spec_mono (value_bool_spec heap x hwf hlen)
    intro r ⟨hg, hv⟩
    exact ⟨hg.mono hgrow, .val hv⟩
  let failures := keyFailures index rows vs empties conflicting
  have leafRaise (cond : emptyParts rl ≠ [] ∨ (index = true ∧ ¬ Distinct rl)) :
      ∃ o out, eval.keyed.try_key_issues directSources
          plan.occurrences.Direct.Insts.Lemma_irEvalKeyedIssueBuffer ctx heap frame failures () =
            ok (.Ok o,out,()) ∧ Grew ctx.program.exprs.nodes.val heap out (Kd2Growth c Φ index rl) ∧
            OptOutcomeRep ctx.program.exprs.nodes.val out (some o) (KdRows c Φ index rl) := by
    obtain ⟨nonempty,input⟩ := kd_failure_inputs (vs := vs) hrows hE hconf cond
    rw [kd_rows_raise c Φ index rl cond]
    simpa [Kd2Growth,Kd2Srcs,KrD,KrSources] using
      hraise ctx heap c frame Φ failures (KdReqs index rl) hpe hΦ input (kd_reqs_small hp51)
        nonempty hreqcap.le (by simp [KrD,KrSources,Kd2Growth,Kd2Srcs] at hroom ⊢; omega)
  cases index with
  | false =>
    cases hbc : b with
    | true =>
      have hE0 : emptyParts rl = [] := hbt.mp hbc
      cases hdc : distinct with
      | true =>
        have hD : Distinct rl := hdt.mp hdc
        simp only [↓reduceIte, Bool.false_eq_true]
        obtain ⟨⟨i,heap1⟩,call,hg,hv⟩ := spec_imp_exists (leafBool true)
        rw [kd_rows_true c Φ rl hE0 hD]
        refine ⟨_,_,?_,hg,hv⟩
        simp [plan.occurrences.Direct.Insts.Lemma_irEvalCellsOperandBuffer.boolean,
          call,uncurry]
      | false =>
        have hD : ¬ Distinct rl := fun h => by simpa using hdt.mpr h |>.symm.trans hdc
        simp only [↓reduceIte, Bool.false_eq_true]
        obtain ⟨⟨i,heap1⟩,call,hg,hv⟩ := spec_imp_exists (leafBool false)
        rw [kd_rows_false c Φ rl hE0 hD]
        refine ⟨_,_,?_,hg,hv⟩
        simp [plan.occurrences.Direct.Insts.Lemma_irEvalCellsOperandBuffer.boolean,
          call,uncurry]
    | false =>
      have hE1 : emptyParts rl ≠ [] := fun h => by simpa [hbc] using hbt.mpr h
      simp only [↓reduceIte, Bool.false_eq_true]
      obtain ⟨o,out,call,post⟩ := leafRaise (Or.inl hE1)
      simp only [failures,keyFailures,↓reduceIte,Bool.false_eq_true] at call
      exact ⟨o,out,by rw [bind_ok]; exact call,post⟩
  | true =>
    cases hbc : b with
    | true =>
      have hE0 : emptyParts rl = [] := hbt.mp hbc
      cases hdc : distinct with
      | true =>
        have hD : Distinct rl := hdt.mp hdc
        simp only [↓reduceIte]
        rw [kd_rows_keyed c Φ rl hE0 hD]
        obtain ⟨⟨id,out⟩,intern,hg,hv,-⟩ := spec_imp_exists
          (kd_keyed_cell_spec heap rows vs rl hwf hlen hl30 hvl hlay hrows hlast)
        refine ⟨.Val id,out,?_,hg.mono hgrow,.val hv⟩
        simp [plan.occurrences.Direct.Insts.Lemma_irEvalKeyedTableWriter.table,
          intern,uncurry]
      | false =>
        have hD : ¬ Distinct rl := fun h => by simpa using hdt.mpr h |>.symm.trans hdc
        simp only [↓reduceIte, Bool.false_eq_true]
        obtain ⟨o,out,call,post⟩ := leafRaise (Or.inr ⟨rfl,hD⟩)
        simp only [failures,keyFailures,↓reduceIte] at call
        exact ⟨o,out,by rw [bind_ok]; exact call,post⟩
    | false =>
      have hE1 : emptyParts rl ≠ [] := fun h => by simpa [hbc] using hbt.mpr h
      simp only [↓reduceIte, Bool.false_eq_true]
      obtain ⟨o,out,call,post⟩ := leafRaise (Or.inl hE1)
      simp only [failures,keyFailures,↓reduceIte] at call
      exact ⟨o,out,by rw [bind_ok]; exact call,post⟩

/-- The number of new cells that `keyed_out` makes at most. -/
noncomputable def Kd2OutGrowth (c : Ctx) (Φ : Frame) (index : Bool) (xs : List Value) : Nat :=
  match c.prog.parseRows xs.length xs with
  | some rl => Kd2Growth c Φ index rl
  | none => 0

theorem kd2_keyed_out_spec (hraise : KdRaiseAllR) (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (c : Ctx) (frame : Usize) (Φ : Frame) (index : Bool) (vs : Slice Usize) (xs : List Value)
    (hpe : PureEnvR ctx heap c)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs) (hx51 : xs.length ≤ heapRoom)
    (hrl : ∀ rl, c.prog.parseRows xs.length xs = some rl → rl.length ≤ stepRoom)
    (hcap : ∀ rl, c.prog.parseRows xs.length xs = some rl → (KdReqs index rl).length < Usize.max)
    (hroom : heap.cells.val.length + Kd2OutGrowth c Φ index xs + 1 < Usize.max)
    (hlast : ∀ rl, c.prog.parseRows xs.length xs = some rl → Lemma.Link.RowsKeyParts rl) :
    eval.keyed.keyed_out ctx heap frame index vs ⦃ r =>
      Grew ctx.program.exprs.nodes.val heap r.2 (Kd2OutGrowth c Φ index xs) ∧
        OptOutcomeRep ctx.program.exprs.nodes.val r.2 r.1 (keyedOut c Φ index xs) ⦄ := by
  unfold eval.keyed.keyed_out
  have hlen : xs.length = vs.val.length := by simpa using hvs.length_eq.symm
  have hmax := Slice.length_ineq vs
  obtain ⟨o,parse,ho⟩ := kd_parse_rows_spec ctx heap c.prog hpe.1 vs xs hvs
  simp only [eval.keyed.try_keyed_out,parse,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rw [kd_keyedOut_eq]
  cases hpr : c.prog.parseRows xs.length xs with
  | none =>
    rw [hpr] at ho
    cases o with
    | none =>
      simp only [plan.types.copied,uncurry,bind_ok,spec_ok]
      exact ⟨Grew.refl hpe.2.2.1 |>.mono (by omega), trivial⟩
    | some rows => exact ho.elim
  | some rl =>
    rw [hpr] at ho
    cases o with
    | none => exact ho.elim
    | some rows =>
      simp only [Option.bind_some]
      have hpl := kd_pr_length c.prog xs.length xs rl le_rfl hpr
      have hrlen : rows.val.length = rl.length := kd_rowsRep_length ho.1
      have hrl30 : rl.length ≤ stepRoom := hrl rl hpr
      have hroom' : heap.cells.val.length + Kd2Growth c Φ index rl + 1 < Usize.max := by
        unfold Kd2OutGrowth at hroom; rw [hpr] at hroom; exact hroom
      obtain ⟨o,out,run,post⟩ := kd2_keyed_rows_spec hraise ctx heap c frame Φ index rows vs rl hpe hΦ ho.1 ho.2
        (by rw [hrlen]; exact hrl30) (by omega) (hpl.trans_le hlen.le) hroom' (hcap rl hpr)
        (hlast rl hpr)
      simp only [run,uncurry,bind_ok,
        plan.types.copied,spec_ok,Kd2OutGrowth,hpr]
      exact post

end Lemma.Proofs
