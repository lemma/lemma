module
public import Proofs.ExecutionKeyResult
public import Proofs.Steps.KeyedCell

/-! A keyed step replays the scans in order, then either raises the
same causes, interns a Boolean or publishes the table. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec Lemma.Link.Merge

namespace Lemma.Ir.Execution
open Lemma.eval PlanRoom Lemma.Link.Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {ctx : context.Ctx} {h out : heap.Heap} {f : Usize} {index : Bool}
    {vs : Slice Usize} {c : Ctx} {Φ : Frame} {state : M} {prior : List Event}

abbrev checkedRows (host : storage.Storage M) :=
  keyed.try_keyed_rows (table.IndexBuffer.Blanket host)
    (plan.premises.TableBuffer.Blanket U32 host) (plan.premises.TableBuffer.Blanket Usize host)
    (plan.premises.TableBuffer.Blanket Bool host) (plan.typing.Slot.Blanket Usize host)
    (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
    (keyed.IssueBuffer.Blanket host) (cells.OperandBuffer.Blanket host)
    (keyed.TableWriter.Blanket host)

abbrev KeyReturn {T : Type} (m : Machine) (live : M → List Event → Prop)
    (prior : List Event) (nodes : List ir.program.Node) (h out : heap.Heap)
    (result : T) (cost : List Event → Prop)
    (run : Result (core.result.Result T storage.Stop × heap.Heap × M)) :=
  ∃ writes, cost writes ∧ ∃ next,
    (run = ok (.Ok result,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
    ∃ reason partialHeap, run = ok (.Err reason,partialHeap,next) ∧
      HeapExtends h partialHeap ∧ WfHeap nodes partialHeap ∧ GrowthStop m (prior ++ writes) reason

theorem TableHost.rows {rows : alloc.vec.Vec heap.Row} {rl : List (Instance × List Value)}
    {a : List Event} {o : outcome.Outcome}
    (b : TableHost host m live) (buf : KeyRowsHost host m live)
    (width : m.bits = Usize.numBits) (here : live state (prior ++ a)) (paid : Passed m (prior ++ a))
    (parse : KeyRowsCost vs.val.length a)
    (env : PureEnvR ctx h c) (frame : FrameRep ctx.program.exprs.nodes.val h f.val Φ)
    (rel : RowsRep ctx.program.exprs.nodes.val h (vs.val.map (·.val)) rows.val rl)
    (layout : KeyedLayout h 0 rows.val (vs.val.map (·.val)))
    (small : rows.val.length ≤ stepRoom) (values : vs.val.length ≤ heapRoom)
    (fit : (rl.map fun r => r.2.length + 1).sum ≤ vs.val.length)
    (space : h.cells.val.length + Kd2Growth c Φ index rl + 1 < Usize.max)
    (count : (KdReqs index rl).length < Usize.max)
    (last : RowsKeyParts rl)
    (plain : keyed.try_keyed_rows directSources directLimbs
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer Usize)
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer Bool) directIds
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot _)
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot _)
      plan.occurrences.Direct.Insts.Lemma_irEvalKeyedIssueBuffer
      plan.occurrences.Direct.Insts.Lemma_irEvalCellsOperandBuffer
      plan.occurrences.Direct.Insts.Lemma_irEvalKeyedTableWriter
      ctx h f index rows vs () = ok (.Ok o,out,())) :
    KeyReturn m live prior ctx.program.exprs.nodes.val h out o
      (KeyResultCost h.cells.val.length rows.val.length vs.val.length
        (Kd2Srcs c Φ index rl) (KdReqs index rl).length b.word.val)
      (checkedRows host ctx h f index rows vs state) := by
  have parts := (kd_flat_le_sum rl).trans fit
  have wf := env.2.2.1
  have room : h.cells.val.length + 2 ≤ Usize.max := by unfold Kd2Growth at space; omega
  have size : rows.deref.val.length + 2 ≤ Usize.max := by
    have : 4294967295 ≤ Usize.max := by scalar_tac
    rw [deref_val]; omega
  have rep : RowsRep ctx.program.exprs.nodes.val h (vs.val.map (·.val)) rows.deref.val rl := by
    rwa [deref_val]
  obtain ⟨empties,d1,emptyRep⟩ :=
    kd_empty_parts_spec h rows.deref vs rl rep (parts.trans (Slice.length_ineq vs))
  obtain ⟨xs,scan,s1,ok1 | ⟨reason,fail,stop⟩⟩ :=
    buf.empty_parts width here paid rep parts d1
  case inr =>
    refine ⟨_,.emptyParts parse scan,s1,.inr ⟨reason,h,?_,heapExtends_refl _,wf,?_⟩⟩
    · simp [checkedRows,keyed.try_keyed_rows,fail,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · rwa [← List.append_assoc]
  obtain ⟨call1,live1,paid1⟩ := ok1
  obtain ⟨conflicts,d2,numbered⟩ := kd_conflict_rows_spec h rows.deref vs rl rep (by omega) fit
  obtain ⟨ys,marks,s2,ok2 | ⟨reason,fail,bytes,denied⟩⟩ :=
    b.toConflictHost.conflicts width live1 paid1 rows.deref vs rl rep fit (by omega)
  all_goals rw [deref_val] at marks
  case inr =>
    refine ⟨_,.check parse scan marks,s2,.inr ⟨reason,h,?_,heapExtends_refl _,wf,?_⟩⟩
    · simp [checkedRows,keyed.try_keyed_rows,call1,fail,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · simp only [← List.append_assoc]
      rcases denied with ⟨rfl,rejected⟩ | ⟨rfl,rejected⟩ <;> exact ⟨bytes,rejected⟩
  obtain ⟨other,call2,live2,paid2,equal⟩ := ok2
  have eq := alloc.vec.Vec.ext other conflicts (rr_ids_inj (equal.trans numbered.symm))
  subst other
  simp only [GroupHost.direct,KeyHost.direct,SortHost.direct] at d2
  simp only [keyed.try_keyed_rows,d1,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    directSources,d2] at plain
  simp only [checkedRows,keyed.try_keyed_rows,call1,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,call2]
  obtain ⟨distinct,dc,hdist⟩ := spec_imp_exists (alloc.vec.Vec.is_empty.spec conflicts)
  obtain ⟨clear,ec,hempty⟩ := spec_imp_exists (alloc.vec.Vec.is_empty.spec empties)
  rw [dc,bind_ok,ec,bind_ok] at plain ⊢
  have good : clear = true ↔ emptyParts rl = [] := by
    have length : empties.val.length = (emptyParts rl).length := by simpa [ids] using emptyRep.length_eq
    rw [hempty]; simp [length]
  have apart : distinct = true ↔ Distinct rl := by
    have keys : conflictKeys rl = (conflicts.val.map (·.val)).map (kdKeyOf rl) := by
      rw [numbered,kd_conflictKeys_eq]
    rw [hdist,kd_distinct_iff,keys]; simp
  let data := keyFailures index rows vs empties conflicts
  have report (bad : emptyParts rl ≠ [] ∨ (index = true ∧ ¬ Distinct rl))
      (call : keyed.try_key_issues directSources
        plan.occurrences.Direct.Insts.Lemma_irEvalKeyedIssueBuffer ctx h f data () =
          ok (.Ok o,out,())) :
      KeyReturn m live prior ctx.program.exprs.nodes.val h out o
        (KeyResultCost h.cells.val.length rows.val.length vs.val.length
          (Kd2Srcs c Φ index rl) (KdReqs index rl).length b.word.val)
        (keyed.try_key_issues (table.IndexBuffer.Blanket host)
          (keyed.IssueBuffer.Blanket host) ctx h f data s2) := by
    obtain ⟨ne,inputs⟩ := kd_failure_inputs (vs := vs) rel emptyRep numbered bad
    obtain ⟨zs,charge,next,dst,finished⟩ :=
      buf.key_issues width live2 paid2 env frame inputs (kd_reqs_small (parts.trans values))
        ne count.le (by simpa [Kd2Growth,Kd2Srcs,KrD,KrSources] using space)
    have len : KrD c Φ (KdReqs index rl) (KdReqs index rl).length = Kd2Srcs c Φ index rl := by
      simp [KrD,KrSources,Kd2Srcs]
    rw [len] at charge
    refine ⟨_,.finish parse scan marks (.inl charge),next,?_⟩
    simp only [← List.append_assoc]
    rcases finished with ⟨v,run,alive,grants,direct,-⟩ | ⟨reason,run,stop,ext,valid⟩
    · rw [call,ok.injEq,Prod.mk.injEq,Prod.mk.injEq] at direct
      obtain ⟨eq,rfl,-⟩ := direct
      cases eq
      exact .inl ⟨run,alive,grants⟩
    · exact .inr ⟨reason,dst,run,ext,valid,stop⟩
  cases clear with
  | false =>
    have bad : emptyParts rl ≠ [] := by simpa using mt good.mpr (by decide)
    cases index <;> simp only [↓reduceIte,Bool.false_eq_true,bind_ok] at plain ⊢
    all_goals exact report (.inl bad) plain
  | true =>
    cases index with
    | false =>
      obtain ⟨⟨id,dst⟩,create,-⟩ := spec_imp_exists (value_bool_spec h distinct wf room)
      simp [plan.occurrences.Direct.Insts.Lemma_irEvalCellsOperandBuffer.boolean,
        create,uncurry] at plain
      obtain ⟨rfl,rfl⟩ := plain
      obtain ⟨_,cost,next,granted | ⟨reason,denied,stop⟩⟩ :=
        buf.collect.single (length := 0) (d := .Bool distinct)
          width live2 paid2 trivial room le_rfl create
      all_goals
        refine ⟨_,.finish parse scan marks (.inr (.inl cost)),next,?_⟩
        simp only [← List.append_assoc,↓reduceIte,Bool.false_eq_true]
      · obtain ⟨call,active,grants⟩ := granted
        refine .inl ⟨?_,active,grants⟩
        simp [cells.OperandBuffer.Blanket.boolean,heap.Heap.try_bool,call,uncurry]
      · refine .inr ⟨reason,h,?_,heapExtends_refl _,wf,stop⟩
        simp [cells.OperandBuffer.Blanket.boolean,heap.Heap.try_bool,denied,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
    | true =>
      cases distinct with
      | false =>
        have bad : ¬ Distinct rl := mt apart.mpr (by decide)
        simp only [↓reduceIte,Bool.false_eq_true,bind_ok] at plain ⊢
        exact report (.inr ⟨rfl,bad⟩) plain
      | true =>
        obtain ⟨⟨id,dst⟩,create,-⟩ := spec_imp_exists
          (kd_keyed_cell_spec h rows vs rl wf room small values layout rel last)
        simp [plan.occurrences.Direct.Insts.Lemma_irEvalKeyedTableWriter.table,
          create,uncurry] at plain
        obtain ⟨rfl,rfl⟩ := plain
        obtain ⟨zs,cost,next,finish⟩ := b.publish buf.toStrictHost width live2 paid2 wf room
          (by simpa [DraftValid,deref_val] using layout)
          (kd_table_parts (rows := rows) (vs := vs) layout rel) rl rep last size create
        rw [deref_val] at cost
        refine ⟨_,.finish parse scan marks (.inr (.inr cost)),next,?_⟩
        simp only [← List.append_assoc,↓reduceIte]
        rcases finish with ⟨call,active,grants⟩ | ⟨reason,denied,stop⟩
        · refine .inl ⟨?_,active,grants⟩
          simp [keyed.TableWriter.Blanket.table,call,uncurry]
        · refine .inr ⟨reason,h,?_,heapExtends_refl _,wf,stop⟩
          simp [keyed.TableWriter.Blanket.table,denied,uncurry,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]

end Lemma.Ir.Execution
