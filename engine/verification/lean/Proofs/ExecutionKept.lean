module
public import Proofs.ExecutionConflict
public import Proofs.Steps.KeyedMarks

/-! A kept row contributes one position and a mark per range position.
Failures include the entire incoming history, even on an index rebuild. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Link Lemma.Proofs Lemma.Link.Merge

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom TableSpec

theorem MergeHost.kept {M : Type} {host : storage.Storage M} {m : Machine}
    {live : M → List Event → Prop} {word entry : Usize} {state : M} {prior : List Event}
    {h : heap.Heap} {nodes : List ir.program.Node}
    (b : MergeHost host m live word entry) (width : m.bits = Usize.numBits)
    (limbs : FreshHost U32 host m live 4#usize)
    (here : live state prior) (paid : Passed m prior)
    (rows : Slice heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes h (vs.val.map (·.val)) rows.val rl)
    (fit : (rl.map fun r => r.2.length + 1).sum ≤ vs.val.length)
    (room : rows.val.length + 1 ≤ Usize.max) :
    ∃ writes, ConflictCost (max rows.val.length vs.val.length) word.val writes ∧ ∃ next,
      (∃ kept marks, keyed.kept_rows (table.IndexBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket U32 host) h rows vs state =
          ok (.Ok (kept,marks),next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        kept.val.map (·.val) = (List.range rows.val.length).filter (kdKeptB rl) ∧
        WfKeyTable marks ∧ KdMarksOk rl marks rows.val.length ∧
        marks.slots.val.length ≤ max 16 (4 * marks.entries.val.length)) ∨
      ∃ reason, keyed.kept_rows (table.IndexBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket U32 host) h rows vs state =
          ok (.Err reason,next) ∧ SC.WriteStop m (prior ++ writes) reason := by
  let c := b.keys width limbs
  obtain ⟨⟨res,t⟩,call,post⟩ := spec_imp_exists
    (kd_keep_spec (host := c) h rows vs rl hrows fit room
      (KeyHost.begin_call (prior := prior) (s := state) ⟨here,paid⟩))
  cases res with
  | Err reason =>
    obtain ⟨writes,charge,denied⟩ := post
    exact ⟨writes,charge,t,.inr ⟨reason,call,denied⟩⟩
  | Ok pair =>
    obtain ⟨kept,marks⟩ := pair
    obtain ⟨⟨writes,charge,active,passed⟩,result⟩ := post
    exact ⟨writes,charge,t,.inl ⟨kept,marks,call,active,passed,result⟩⟩

theorem ConflictHost.conflicts {M : Type} {host : storage.Storage M} {m : Machine}
    {live : M → List Event → Prop} {state : M} {prior : List Event}
    {h : heap.Heap} {nodes : List ir.program.Node}
    (b : ConflictHost host m live) (width : m.bits = Usize.numBits)
    (here : live state prior) (paid : Passed m prior)
    (rows : Slice heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes h (vs.val.map (·.val)) rows.val rl)
    (fit : (rl.map fun r => r.2.length + 1).sum ≤ vs.val.length)
    (room : rows.val.length + 1 ≤ Usize.max) :
    ∃ writes, ConflictCost (max rows.val.length vs.val.length) b.word.val writes ∧ ∃ next,
      (∃ indices, keyed.try_conflict_rows (table.IndexBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket U32 host) (plan.premises.TableBuffer.Blanket Usize host)
        (plan.premises.TableBuffer.Blanket Bool host) (plan.typing.Slot.Blanket _ host)
        (plan.typing.Slot.Blanket _ host) h rows vs state =
          ok (.Ok indices,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        indices.val.map (·.val) = kdConflicting rl) ∨
      ∃ reason, keyed.try_conflict_rows (table.IndexBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket U32 host) (plan.premises.TableBuffer.Blanket Usize host)
        (plan.premises.TableBuffer.Blanket Bool host) (plan.typing.Slot.Blanket _ host)
        (plan.typing.Slot.Blanket _ host) h rows vs state =
          ok (.Err reason,next) ∧ SC.WriteStop m (prior ++ writes) reason := by
  let c := b.runner width
  obtain ⟨⟨res,t⟩,call,post⟩ := spec_imp_exists
    (kd_conflict_checked (c := c) h rows vs rl hrows room fit
      (KeyHost.begin_call (c := c.toKeyHost) (prior := prior) (s := state) ⟨here,paid⟩))
  cases res with
  | Err reason =>
    obtain ⟨writes,charge,denied⟩ := post
    exact ⟨writes,charge,t,.inr ⟨reason,call,denied⟩⟩
  | Ok indices =>
    obtain ⟨⟨writes,charge,active,passed⟩,result⟩ := post
    exact ⟨writes,charge,t,.inl ⟨indices,call,active,passed,result⟩⟩

end Lemma.Ir.Execution
