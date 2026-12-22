module
public import Proofs.ExecutionStrict
public import Proofs.Plan.BinderRoom
public import Proofs.Machine.PlaceRoom
public import Proofs.Reasons.BinderHost

/-! A malformed request retains the type from the admitted member. Each
key part refers to a distinct member, so the member count already charged
by planning covers the largest buffer of a copied key. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom CopyTrace

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h : heap.Heap} {cells limit : Nat}
    {c : Ctx} {t : Ty} {raw : ir.syntax.Ty} {d : Nat}

theorem expected_buffers (s : BinderLayout) (setup : Setup c c.ann)
    (room : planWork c.prog c.ann ≤ limit) :
    BinderLayout.BufferRule c.prog s (ExpectedTypeWrites cells (6 * limit * 16)) := by
  unfold planWork Program.size at room
  refine ⟨.empty, .append, ?_, ?_, ?_⟩
  · intro n ids
    exact .buffer (le_trans (Nat.mul_le_mul_left n s.word) (by omega))
  · intro n measures
    exact .buffer (le_trans (Nat.mul_le_mul_left n s.dimension) (by omega))
  · intro i D n atD length
    have := Lemma.Machine.key_count setup.planned.htyped atD
    exact .buffer (le_trans (Nat.mul_le_mul_left n s.key) (by omega))

theorem StrictHost.expected_copy (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (setup : Setup c c.ann) (room : planWork c.prog c.ann ≤ limit)
    (rep : TyRep raw t) (valid : t.WF c.prog d) (cells : Nat) :
    ∃ writes, StrictWrites cells (6 * limit) writes ∧ ∃ next,
      let call := plan.types.try_ty (plan.premises.TableBuffer.Blanket Usize host)
        (plan.premises.TableBuffer.Blanket (Usize × I64) host)
        (plan.premises.TableBuffer.Blanket ir.syntax.KeyPart host) raw state
      (call = ok (.Ok raw,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, call = ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨layout,_,planner⟩ := b.dimension.planner
  obtain ⟨_,i,ids⟩ := planner.copies.ids
  obtain ⟨_,j,dimensions⟩ := planner.copies.dimensions
  obtain ⟨_,k,keys⟩ := planner.copies.keys
  have bounded : ExpectedTypeWrites cells (6 * limit * 16) (layout.copies.sizes.typeCopy raw) := by
    rw [layout.copies.sizes.type_eq rep]
    exact (expected_buffers layout.copies setup room).typeCopy valid
  refine ⟨_,.expected bounded,?_⟩
  obtain ⟨next,pass | ⟨reason,call,bytes,failure⟩⟩ :=
    CopyTrace.typeCopy (c := checked m live) (state := state) (prior := prior)
      (s := layout.copies.sizes) (by rw [← j]; exact checked_fresh dimensions width)
      (by rw [← i]; exact checked_fresh ids width)
      (by rw [← k]; exact checked_fresh keys width) ⟨here,paid⟩ raw
  · exact ⟨next,.inl pass⟩
  · refine ⟨next,.inr ⟨reason,call,?_⟩⟩
    rcases failure with ⟨rfl,stop⟩ | ⟨rfl,stop⟩ <;> exact ⟨_,stop⟩

end Lemma.Ir.Execution
