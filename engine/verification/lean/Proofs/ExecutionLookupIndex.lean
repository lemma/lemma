module
public import Proofs.ExecutionConflict
public import Proofs.Steps.KeyedIndex

/-! The two lookup tables share the caller’s allocation history.
Failures include the entire incoming history, even on an index rebuild. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Link Lemma.Proofs Lemma.Link.Merge

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom TableSpec

theorem ConflictHost.index {M : Type} {host : storage.Storage M} {m : Machine}
    {live : M → List Event → Prop} {state : M} {prior : List Event}
    {h : heap.Heap} {nodes : List ir.program.Node}
    (b : ConflictHost host m live) (width : m.bits = Usize.numBits)
    {stride : Usize} (pairs : SlotsAt (Usize × Usize) host m live stride) (size : stride.val ≤ 16)
    (here : live state prior) (paid : Passed m prior)
    (rows : Slice heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes h (vs.val.map (·.val)) rows.val rl)
    (hlast : RowsKeyParts rl)
    (room : rows.val.length + 2 ≤ Usize.max) :
    ∃ writes, ConflictCost (max rows.val.length vs.val.length) b.word.val writes ∧ ∃ next,
      (∃ indices, keyed.try_keyed_index (table.IndexBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket U32 host) (plan.premises.TableBuffer.Blanket Usize host)
        (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
        (plan.typing.Slot.Blanket _ host) h rows vs state =
          ok (.Ok indices,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        KdIdx nodes h rows.val.length rl indices ∧ keyed.keyed_index h rows vs = ok indices) ∨
      ∃ reason, keyed.try_keyed_index (table.IndexBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket U32 host) (plan.premises.TableBuffer.Blanket Usize host)
        (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
        (plan.typing.Slot.Blanket _ host) h rows vs state =
          ok (.Err reason,next) ∧ SC.WriteStop m (prior ++ writes) reason := by
  let c : LookupHost M := ⟨b.runner width,plan.typing.Slot.Blanket _ host,
    b.pushes width pairs (by omega)⟩
  obtain ⟨⟨res,t⟩,call,post⟩ := spec_imp_exists
    (kd_keyed_index_checked (c := c) h rows vs rl hrows hlast room
      (KeyHost.begin_call (c := c.toKeyHost) (prior := prior) (s := state) ⟨here,paid⟩))
  cases res with
  | Err reason =>
    obtain ⟨writes,charge,denied⟩ := post
    exact ⟨writes,charge,t,.inr ⟨reason,call,denied⟩⟩
  | Ok indices =>
    obtain ⟨⟨writes,charge,active,passed⟩,result⟩ := post
    exact ⟨writes,charge,t,.inl ⟨indices,call,active,passed,result⟩⟩

end Lemma.Ir.Execution
