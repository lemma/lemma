module
public import Proofs.Reasons.ScopeTraversal
import Proofs.Heap.Slots

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

open plan.scope_reasons

variable {M : Type} {w : Writer M} {rp : ir.program.Program} {ra : ir.annotations.Annotations}

private theorem rows_unfold (inst : plan.reports.ReportBuffer M)
    (sh : plan.Shared) (place : plan.reports.Spot × Usize) (state : M)
    (out : ReportsVec) (d t u : Usize) (ann : plan.AnnRef) (fit : Bool) (i : Usize) :
    row_reasons_loop inst rp ra sh place state out d t u ann fit i = (do
      let action ← row_reasons_loop.body inst rp ra sh place d t u ann fit state out i
      match action with
      | .cont q => row_reasons_loop inst rp ra sh place q.1 q.2.1 d t u ann fit q.2.2
      | .done x => ok x) := by
  unfold row_reasons_loop
  rw [loop.eq_def]
  congr 1
  funext action
  cases action <;> rfl

theorem tracks_rows (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits) (sh : plan.Shared)
    (spot : plan.reports.Spot) (start : Usize) (out : ReportsVec)
    (d t u : Usize) (ann : plan.AnnRef) (fit : Bool) (i : Usize)
    (valid : ∀ (rd : ir.program.Definition) (rt : ir.program.Table) (row : ir.program.UnitRow),
      rp.definitions.val[d.val]? = some rd → rd.tables.val[t.val]? = some rt → row ∈ rt.rows.val → row.name = u →
      w.Allows rp ra row.size ann ∧ CheckedPaths sh.members rp ra d row.size ann fit) :
    w.Tracks out (row_reasons_loop directReports rp ra sh (spot,start) () out d t u ann fit i)
      (fun s => row_reasons_loop (plan.reports.ReportBuffer.Blanket w.host)
        rp ra sh (spot,start) s out d t u ann fit i) := by
  rw [rows_unfold]
  conv => arg -1; ext s; rw [rows_unfold]
  simp only [row_reasons_loop.body,Std.bind_assoc]
  apply Tracks.read
  intro defn definitionAt
  apply Tracks.read
  intro table tableAt
  by_cases more : i < table.rows.len
  · obtain ⟨j,inc,step⟩ := HeapSpec.usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    simp only [more,ite_true,Std.bind_assoc,inc,bind_ok,tableAt]
    apply Tracks.read
    intro row rowAt
    by_cases matched : row.name = u
    · simp only [matched,ite_true,Std.bind_assoc,rowAt,bind_ok]
      have allowed : w.Allows rp ra row.size ann ∧ CheckedPaths sh.members rp ra d row.size ann fit := by
        simp only [alloc.vec.Vec.index_slice_index,HeapSpec.vec_index_usize_eq_ok_iff] at definitionAt tableAt rowAt
        exact valid defn table row definitionAt tableAt (List.mem_of_getElem? rowAt) matched
      apply Tracks.bind (tracks_expression physical width sh spot start fit out d row.size ann allowed.1 allowed.2)
      · intro reason s
        simp [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      intro next written
      simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      exact tracks_rows physical width sh spot start next d t u ann fit j valid
    · simp only [matched,ite_false,bind_ok]
      exact tracks_rows physical width sh spot start out d t u ann fit j valid
  · simp only [more,ite_false,bind_ok]
    exact w.tracks_stay out
termination_by Usize.max - i.val
decreasing_by all_goals scalar_tac

private theorem tables_unfold (inst : plan.reports.ReportBuffer M)
    (sh : plan.Shared) (place : plan.reports.Spot × Usize) (state : M)
    (out : ReportsVec) (d m u : Usize) (ann : plan.AnnRef) (fit : Bool) (i : Usize) :
    size_reasons_of_loop inst rp ra sh place state out d m u ann fit i = (do
      let action ← size_reasons_of_loop.body inst rp ra sh place d m u ann fit state out i
      match action with
      | .cont q => size_reasons_of_loop inst rp ra sh place q.1 q.2.1 d m u ann fit q.2.2
      | .done x => ok x) := by
  unfold size_reasons_of_loop
  rw [loop.eq_def]
  congr 1
  funext action
  cases action <;> rfl

theorem tracks_tables (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits) (sh : plan.Shared)
    (spot : plan.reports.Spot) (start : Usize) (out : ReportsVec)
    (d m u : Usize) (ann : plan.AnnRef) (fit : Bool) (i : Usize)
    (valid : ∀ (rd : ir.program.Definition) (rt : ir.program.Table) (row : ir.program.UnitRow),
      rp.definitions.val[d.val]? = some rd → rt ∈ rd.tables.val → rt.measure = m → row ∈ rt.rows.val → row.name = u →
      w.Allows rp ra row.size ann ∧ CheckedPaths sh.members rp ra d row.size ann fit) :
    w.Tracks out (size_reasons_of_loop directReports rp ra sh (spot,start) () out d m u ann fit i)
      (fun s => size_reasons_of_loop (plan.reports.ReportBuffer.Blanket w.host)
        rp ra sh (spot,start) s out d m u ann fit i) := by
  rw [tables_unfold]
  conv => arg -1; ext s; rw [tables_unfold]
  simp only [size_reasons_of_loop.body,Std.bind_assoc]
  apply Tracks.read
  intro defn definitionAt
  by_cases more : i < defn.tables.len
  · obtain ⟨j,inc,step⟩ := HeapSpec.usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    simp only [more,ite_true,Std.bind_assoc,inc,bind_ok]
    apply Tracks.read
    intro table tableAt
    by_cases matched : table.measure = m
    · simp only [matched,ite_true,Std.bind_assoc,row_reasons,uncurry]
      apply Tracks.bind (tracks_rows physical width sh spot start out d i u ann fit 0#usize (by
        intro rd rt row hdef htable
        simp only [alloc.vec.Vec.index_slice_index,HeapSpec.vec_index_usize_eq_ok_iff] at definitionAt tableAt
        rw [hdef,Option.some.injEq] at definitionAt
        subst defn
        rw [htable,Option.some.injEq] at tableAt
        subst table
        exact valid rd rt row hdef (List.mem_of_getElem? htable) matched))
      · intro reason s
        simp [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      intro next written
      simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      exact tracks_tables physical width sh spot start next d m u ann fit j valid
    · simp only [matched,ite_false,bind_ok]
      exact tracks_tables physical width sh spot start out d m u ann fit j valid
  · simp only [more,ite_false,bind_ok]
    exact w.tracks_stay out
termination_by Usize.max - i.val
decreasing_by all_goals scalar_tac

end Lemma.Link.SC.Writer
