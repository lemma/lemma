module
public import Proofs.Reasons.TypingDelivery
public import Proofs.Reasons.InferenceWrite
public import Proofs.Reasons.TypingBranches
public import Proofs.Reasons.TypingSizeSpot

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

open plan.typing_reasons

variable {M : Type} {w : Writer M}

variable {members : eval.table.KeyTable} {rp : ir.program.Program} {spot : plan.reports.Spot}
    {d : Usize} {rows : RowCursor} {start : Usize}

private theorem size_unfold (inst : plan.reports.ReportBuffer M)
    (state : M) (out : ReportsVec) (i : RowCursor) :
    size_no_type_loop inst members rp spot d rows start state out d (alloc.vec.Vec.new _) i.1 i.2 = (do
      let action ← size_no_type_loop.body inst members rp spot d rows start d
        (alloc.vec.Vec.new _) state out i.1 i.2
      match action with
      | .cont t => size_no_type_loop inst members rp spot d rows start t.1 t.2.1 d (alloc.vec.Vec.new _) t.2.2.1 t.2.2.2
      | .done result => ok result) := by
  unfold size_no_type_loop
  rw [loop.eq_def]
  congr 1
  funext a
  cases a <;> rfl

private theorem row_inference {D : Definition} {m u : Nat}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations} {dl : Nat}
    (hin : PlanInputs rp ra P A)
    (index : KeyTableRep members (onTwo (memberAt rp))) (hd : NatRep d dl)
    (hD : P.definitions[dl]? = some D)
    (fits : ∀ t ∈ D.tables, t.measure = m → ∀ r ∈ t.rows, r.name = u → Ann.Fits (A.size dl m u) r.size)
    {tb : Table} {row : UnitRow} {t r : Usize}
    (tableAt : D.tables[t.val]? = some tb) (measure : tb.measure = m)
    (rowAt : tb.rows[r.val]? = some row) (rowName : row.name = u) :
    ∃ rd rt rr o, rp.definitions.val[d.val]? = some rd ∧ rd.tables.val[t.val]? = some rt ∧
      rt.rows.val[r.val]? = some rr ∧ ExprRep rp.exprs.nodes.val rr.size.val row.size ∧
      (A.size dl m u).size < nodeLimit ∧
      plan.typing.least_with (some members) rp ⟨d,alloc.vec.Vec.new _⟩ rr.size = ok o ∧
      PlanRoom.InputWrites (some members) rp ⟨d,alloc.vec.Vec.new _⟩ none rr.size o := by
    obtain ⟨rd,defAt,defRep⟩ := forall₂_getElem?' hin.1.1 hD
    rw [← hd.1] at defAt
    obtain ⟨rt,tAt,tRep⟩ := forall₂_getElem?' defRep.2.2 tableAt
    obtain ⟨rr,rAt,rRep⟩ := forall₂_getElem?' tRep.2 rowAt
    have tableMem := List.mem_of_getElem? tableAt
    have rowMem := List.mem_of_getElem? rowAt
    have size := size_tree_lt hin.2.2.2.2.2.1 hD tableMem rowMem
    rw [measure,rowName] at size
    have hwf : Scope.WF P ⟨dl, []⟩ := fun T hT => nomatch hT
    have scope : ScopeRep { definition := d, binders := alloc.vec.Vec.new ir.syntax.Ty } ⟨dl, []⟩ :=
      ⟨hd, by simp [alloc.vec.Vec.new]⟩
    obtain ⟨o,least,writes,_⟩ := tm_least_type_checked tyDec_tmNeeds hin
      (index := some members) (by intro t eq; cases eq; exact index) _ _ hwf scope rRep.2
      ⟨A.size dl m u,fits tb tableMem measure row rowMem rowName,size⟩
      (by have hnl := nodeLimit_large; simp; omega)
    exact ⟨rd,rt,rr,o,defAt,tAt,rAt,rRep.2,size,least,writes⟩

theorem tracks_size_rows (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits)
    {D : Definition} {m u : Nat} (scan : RowsRead rp d rows D m u)
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations} {dl : Nat}
    (hin : PlanInputs rp ra P A) (ready : w.Covers rp ra P A)
    (index : KeyTableRep members (onTwo (memberAt rp))) (hd : NatRep d dl)
    (hD : P.definitions[dl]? = some D)
    (fits : ∀ t ∈ D.tables, t.measure = m → ∀ r ∈ t.rows, r.name = u → Ann.Fits (A.size dl m u) r.size)
    (out : ReportsVec) (i : RowCursor) (k : Nat) (valid : RowCursorAt D m u i k) :
    w.Tracks out (size_no_type_loop directReports members rp spot d rows start () out d
      (alloc.vec.Vec.new _) i.1 i.2)
      (fun state => size_no_type_loop (plan.reports.ReportBuffer.Blanket w.host)
        members rp spot d rows start state out d (alloc.vec.Vec.new _) i.1 i.2) := by
  rw [size_unfold]
  conv => arg -1; ext state; rw [size_unfold]
  obtain ⟨result,call,post⟩ := scan i k valid
  cases result with
  | none =>
    simp only [size_no_type_loop.body,call,bind_ok]
    exact w.tracks_stay out
  | some pair =>
    rcases pair with ⟨t,r⟩
    obtain ⟨hit,j,inc,step⟩ := post
    have progress := (List.getElem?_eq_some_iff.mp hit).1
    obtain ⟨tb,row,tableAt,measure,rowAt,rowName⟩ :=
      (mem_rowPairsIn ..).mp (List.mem_of_getElem? hit)
    obtain ⟨rd,rt,rr,o,defAt,tAt,rAt,expr,size,least,writes⟩ :=
      row_inference hin index hd hD fits tableAt measure rowAt rowName
    simp only [size_no_type_loop.body,size_failures,uncurry,call,Std.bind_assoc,inc,bind_ok,
      vecIndexOk _ _ defAt,vecIndexOk _ _ tAt,vecIndexOk _ _ rAt]
    apply Tracks.infer least writes
    · typing_stop
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    cases o with
    | some ty =>
      simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,ite_false,bind_ok]
      exact tracks_size_rows physical width scan hin ready index hd hD fits out (t,j) (k+1) step
    | none =>
      have tableMem := List.mem_of_getElem? tableAt
      have rowMem := List.mem_of_getElem? rowAt
      have allowed : w.Discovers members rp d rr.size :=
        discovers_of hin ready index hd (List.getElem?_eq_some_iff.mp hD).1 expr
          (fits tb tableMem measure row rowMem rowName) size
          (fun accepted => ⟨_,((accepted.htyped.2.2 dl D hD).2.2 tb tableMem row rowMem).1⟩)
          least
      simp only [core.option.Option.is_none,Option.isNone_none,ite_true,Std.bind_assoc]
      apply Tracks.discovery physical width allowed
      · typing_stop
      intro failures
      simp only [uncurry,bind_ok,Std.bind_assoc]
      apply Tracks.bind (tracks_size_failures width spot start failures out 0#usize)
      · typing_stop
      intro next wrote
      simp only [bind_ok]
      exact tracks_size_rows physical width scan hin ready index hd hD fits next (t,j) (k+1) step
termination_by (rowPairsIn D m u).length - k
decreasing_by all_goals omega

private theorem mismatch_unfold (inst : plan.reports.ReportBuffer M)
    (state : M) (want : ir.syntax.Ty) (flag : Bool) (i : RowCursor) :
    size_mismatch_loop inst state members rp d want rows d (alloc.vec.Vec.new _) flag i.1 i.2 = (do
      let action ← size_mismatch_loop.body inst members rp d want rows d
        (alloc.vec.Vec.new _) state flag i.1 i.2
      match action with
      | .cont t => size_mismatch_loop inst t.1 members rp d want rows d (alloc.vec.Vec.new _) t.2.1 t.2.2.1 t.2.2.2
      | .done result => ok result) := by
  unfold size_mismatch_loop
  rw [loop.eq_def]
  congr 1
  funext a
  cases a <;> rfl

theorem tracks_mismatch_rows
    {D : Definition} {m u : Nat} (scan : RowsRead rp d rows D m u)
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations} {dl : Nat}
    (hin : PlanInputs rp ra P A)
    (index : KeyTableRep members (onTwo (memberAt rp))) (hd : NatRep d dl)
    (hD : P.definitions[dl]? = some D)
    (fits : ∀ t ∈ D.tables, t.measure = m → ∀ r ∈ t.rows, r.name = u → Ann.Fits (A.size dl m u) r.size)
    (out : ReportsVec) (want : ir.syntax.Ty) (flag : Bool) (i : RowCursor)
    (k : Nat) (valid : RowCursorAt D m u i k)
    {left : core.result.Result Bool eval.storage.Stop × Unit → Emission Unit}
    {right : core.result.Result Bool eval.storage.Stop × M → Emission M}
    (stops : ∀ reason mid, right (.Err reason,mid) = ok (.Err reason,mid))
    (tail : ∀ b, w.Tracks out (left (.Ok b,())) (fun state => right (.Ok b,state))) :
    w.Tracks out (Std.bind (size_mismatch_loop directReports () members rp d want rows d
      (alloc.vec.Vec.new _) flag i.1 i.2) left)
      (fun state => Std.bind (size_mismatch_loop (plan.reports.ReportBuffer.Blanket w.host)
        state members rp d want rows d (alloc.vec.Vec.new _) flag i.1 i.2) right) := by
  rw [mismatch_unfold]
  conv => arg -1; ext state; rw [mismatch_unfold]
  obtain ⟨result,call,post⟩ := scan i k valid
  cases result with
  | none =>
    simp only [size_mismatch_loop.body,call,bind_ok]
    exact tail flag
  | some pair =>
    rcases pair with ⟨t,r⟩
    obtain ⟨hit,j,inc,step⟩ := post
    have progress := (List.getElem?_eq_some_iff.mp hit).1
    obtain ⟨tb,row,tableAt,measure,rowAt,rowName⟩ :=
      (mem_rowPairsIn ..).mp (List.mem_of_getElem? hit)
    obtain ⟨rd,rt,rr,o,defAt,tAt,rAt,expr,size,least,writes⟩ :=
      row_inference hin index hd hD fits tableAt measure rowAt rowName
    simp only [size_mismatch_loop.body,uncurry,call,Std.bind_assoc,inc,bind_ok,
      vecIndexOk _ _ defAt,vecIndexOk _ _ tAt,vecIndexOk _ _ rAt]
    apply Tracks.infer least writes
    · intros
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,stops]
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Std.bind_assoc]
    cases o with
    | none =>
      simp only [bind_ok]
      exact tracks_mismatch_rows scan hin index hd hD fits out want flag (t,j) (k+1) step stops tail
    | some ty =>
      simp only [Std.bind_assoc]
      apply Tracks.read
      intro b checked
      apply Tracks.read
      intro next updated
      simp only [bind_ok]
      exact tracks_mismatch_rows scan hin index hd hD fits out want next (t,j) (k+1) step stops tail
termination_by (rowPairsIn D m u).length - k
decreasing_by all_goals omega

end Lemma.Link.SC.Writer
