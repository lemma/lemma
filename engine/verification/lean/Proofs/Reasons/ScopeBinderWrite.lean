module
public import Proofs.Reasons.InferenceWrite
public import Proofs.Reasons.BodyBinder
public import Proofs.Reasons.RankMergeWrite

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

open plan.scope_reasons plan.reports

variable {M : Type} {w : Writer M} {out : ReportsVec}

abbrev ReadScope (M : Type) := core.result.Result (Option plan.typing.Scope) eval.storage.Stop × M

def Within (scope : Option plan.typing.Scope) (depth : Nat) : Prop :=
  ∀ s, scope = some s → s.binders.val.length ≤ depth

/-- Only the path traversed so far can contribute binders. -/
theorem Within.weaken {scope : Option plan.typing.Scope} {depth next : Nat}
    (h : Within scope depth) (le : depth ≤ next) : Within scope next :=
  fun s someScope => (h s someScope).trans le

variable {left : ReadScope Unit → Emission Unit} {right : ReadScope M → Emission M}

theorem Tracks.step (width : w.machine.bits = Usize.numBits) (invalid : w.invalid)
    (members : eval.table.KeyTable) (rp : ir.program.Program) (s : plan.typing.Scope)
    (node : ir.program.Node) (index : Usize) (depth : Nat) (len : s.binders.val.length ≤ depth)
    (short : depth < nodeLimit) (calls : BodyWrites members rp s node)
    (stop : ∀ reason mid, right (.Err reason,mid) = ok (.Err reason,mid))
    (tail : ∀ next, step_scope directReports () members rp s node index = ok (.Ok next,()) →
      Within next (depth + 1) →
      w.Tracks out (left (.Ok next,())) (fun mid => right (.Ok next,mid))) :
    w.Tracks out (Std.bind (step_scope directReports () members rp s node index) left)
      (fun state => Std.bind (step_scope (ReportBuffer.Blanket w.host) state members rp s node index) right) := by
  have stay : Within (some s) (depth + 1) := by
    rintro t eq
    cases eq
    omega
  simp only [step_scope,Std.bind_assoc]
  apply Tracks.read
  intro body read
  cases body with
  | none => simp only [bind_ok]; exact tail _ (by simp [step_scope,read]) stay
  | some pair =>
    rcases pair with ⟨l,b⟩
    by_cases inBody : index = 1#usize
    · simp only [uncurry,inBody,ite_true,Std.bind_assoc]
      obtain ⟨operand,typed,writes⟩ := calls l b read
      apply Tracks.infer typed writes
      · intro reason mid
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,stop]
      change plan.typing.least_in (some members) rp s none l = ok operand at typed
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Std.bind_assoc]
      apply Tracks.read
      intro elem base
      cases elem with
      | none =>
        simp only [bind_ok]
        refine tail _ ?_ (by simp [Within])
        simp [step_scope,read,inBody,directReports,
          plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.infer,typed,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,base]
      | some elem =>
        obtain ⟨bs,carry,move,order,length⟩ := shift_binders s (.Elem elem)
        have space : bs.val.length < Usize.max := by have := nodeLimit_room; omega
        simp only [enter_body,move,bind_ok,uncurry,Std.bind_assoc]
        apply Tracks.slot .binder width invalid bs carry (show bs.val.length < nodeLimit by omega) space
        · intro reason mid
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from,stop]
        · intro v pushed
          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
          apply tail
          · change alloc.vec.Vec ir.syntax.Ty at v
            change bs.push carry = ok v at pushed
            simp [step_scope,read,inBody,
              plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.infer,typed,uncurry,
              core.result.Result.Insts.CoreOpsTry.branch,base,enter_body,move,
              plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.binder,pushed]
          rintro t eq
          cases eq
          have size := congrArg List.length (Replay.vec_push_ok_val pushed)
          simp only [List.length_append] at size
          exact size.trans_le (Nat.add_le_add_right (length.trans_le len) 1)
    · simp only [uncurry,inBody,ite_false,bind_ok]
      exact tail _ (by simp [step_scope,read,inBody,uncurry]) stay

private theorem walk_unfold (inst : ReportBuffer M) (state : M)
    (members : eval.table.KeyTable) (rp : ir.program.Program) (path : Slice Usize)
    (sc : Option plan.typing.Scope) (e i : Usize) :
    scope_at_loop inst state members rp path sc e i = (do
      let action ← scope_at_loop.body inst members rp path state sc e i
      match action with
      | .cont t => scope_at_loop inst t.1 members rp path t.2.1 t.2.2.1 t.2.2.2
      | .done result => ok result) := by
  unfold scope_at_loop
  rw [loop.eq_def]
  congr 1
  funext a
  cases a <;> rfl

theorem Tracks.scope_loop {destination : Usize} (width : w.machine.bits = Usize.numBits) (invalid : w.invalid)
    (members : eval.table.KeyTable) (rp : ir.program.Program) (path : Slice Usize)
    (short : path.val.length < nodeLimit) (sc : Option plan.typing.Scope) (e i : Usize)
    (len : Within sc i.val) (safe : ScopePath members rp path sc e i destination)
    (stop : ∀ reason mid, right (.Err reason,mid) = ok (.Err reason,mid))
    (tail : ∀ next, NamesAt members rp next destination → w.Tracks out (left (.Ok next,())) (fun mid => right (.Ok next,mid))) :
    w.Tracks out (Std.bind (scope_at_loop directReports () members rp path sc e i) left)
      (fun state => Std.bind (scope_at_loop (ReportBuffer.Blanket w.host) state members rp path sc e i) right) := by
  rw [walk_unfold]
  conv => arg -1; ext state; rw [walk_unfold]
  by_cases more : i < Slice.len path
  · have lt := (Lemma.Link.slice_len_lt path i).mp more
    obtain ⟨j,inc,step⟩ := HeapSpec.usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have succ : j.val = i.val + 1 := by scalar_tac
    simp only [scope_at_loop.body,more,ite_true,Std.bind_assoc,inc,bind_ok]
    apply Tracks.read
    intro node read
    cases sc with
    | none =>
      simp only [Std.bind_assoc]
      apply Tracks.read
      intro index get
      apply Tracks.read
      intro child part
      simp only [bind_ok]
      exact Tracks.scope_loop width invalid members rp path short none child j (by simp [Within]) (by simp [ScopePath]) stop tail
    | some s =>
      simp only [Std.bind_assoc]
      apply Tracks.read
      intro index get
      simp only [alloc.vec.Vec.index_slice_index,HeapSpec.vec_index_usize_eq_ok_iff] at read
      obtain ⟨calls,advance⟩ := safe.advance lt succ read get
      apply Tracks.step width invalid members rp s node index i.val (len _ rfl) (by omega) calls
      · intro reason state
        simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,stop]
      · intro next stepAt bound
        simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Std.bind_assoc]
        apply Tracks.read
        intro child part
        exact Tracks.scope_loop width invalid members rp path short next child j (succ ▸ bound)
          (advance next child stepAt part (fun t ht => by have := bound t ht; omega)) stop tail
  · simp only [scope_at_loop.body,more,ite_false,bind_ok]
    exact tail sc (safe.arrived more)
termination_by path.val.length - i.val
decreasing_by all_goals omega

theorem Tracks.scope_at {destination : Usize} (width : w.machine.bits = Usize.numBits) (invalid : w.invalid)
    (members : eval.table.KeyTable) (rp : ir.program.Program) (d expr : Usize)
    (path : Slice Usize) (short : path.val.length < nodeLimit)
    (safe : ScopePath members rp path (some ⟨d,alloc.vec.Vec.new _⟩) expr 0#usize destination)
    (stop : ∀ reason mid, right (.Err reason,mid) = ok (.Err reason,mid))
    (tail : ∀ next, NamesAt members rp next destination → w.Tracks out (left (.Ok next,())) (fun mid => right (.Ok next,mid))) :
    w.Tracks out (Std.bind (plan.scope_reasons.scope_at directReports () members rp d expr path) left)
      (fun state => Std.bind (plan.scope_reasons.scope_at (ReportBuffer.Blanket w.host) state members rp d expr path) right) := by
  exact Tracks.scope_loop width invalid members rp path short
    (some ⟨d,alloc.vec.Vec.new _⟩) expr 0#usize (by simp [Within,alloc.vec.Vec.new]) safe stop tail

end Lemma.Link.SC.Writer
