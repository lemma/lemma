module
public import Proofs.Query.StableWidePush
public import Proofs.Query.StableWideCost

/-! A projection consults the widening record in place. The same
potential pays for this and all later calls of the closure. -/

@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
namespace Lemma.Size
open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.WorldEnsure

variable {C : Caps} {ctx : eval.context.Ctx} {S : Start} {P b gl : Nat} {rt : Rate}
  {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
  {heap : eval.heap.Heap} {ps : List Place}

theorem viability_record (V : WideEnv C ctx nodes c S P rt b) (R : Rest C ctx nodes c S W heap ps)
    {p : eval.outcome.Place} {π : Place} (rep : PlaceRep nodes heap p π)
    (made : Late.MadeP (wide c) c.ann S π) :
    Post (eval.query.world.World.record W heap p) fun r =>
      OnErr r.1 (Full (owes c S P rt b gl W heap ps)) ∧
      ∀ rc, r.1 = .Ok rc → ∃ ps', Goes C ctx nodes c S P rt b gl 0 W heap ps r.2.1 r.2.2 ps' ∧
        RecCap C r.2.2.cells.val rc := by
  rw [record_eq]
  refine post_bind (ensure_owed V R rep made) ?_
  rintro ⟨r,W1,h1⟩ ⟨err,done⟩
  dsimp only at err done ⊢
  refine post_branch (fun id hr => ?_) (fun e hr => ?_) <;> subst hr
  · obtain ⟨ps1,R1,size,step,_⟩ := done id rfl
    refine post_bind (eval_query_table_PlaceTable_record _ _) fun t ht => ?_
    refine post_bind (Link_WorldStorage_material R1.held t (R1.held.records t ht)) fun full hf => ?_
    refine post_bind (eval_query_table_Record_copy full hf) fun t' ht' => ?_
    refine post_ok.mpr ⟨trivial,fun rc eq => ?_⟩
    cases eq
    exact ⟨ps1,step.goes R1 size,ht'⟩
  · exact post_residual (post_ok.mpr ⟨Full.mono err (Nat.le_add_right _ _),fun _ h => by cases h⟩)

/-- The only visit allocations outside record construction are a member
frame, or the projected member frames, and the IDs of missing operands. -/
def Visit (C : Caps) (ctx : eval.context.Ctx) (nodes : List ir.program.Node)
    (c : Ctx) (S : Start) (P : Nat) (rt : Rate) (b gl : Nat)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    {α : Type} (r : core.result.Result α eval.query.table.Halt)
    (W' : eval.query.world.World) (heap' : eval.heap.Heap)
    (wanted : alloc.vec.Vec eval.outcome.Place) : Prop :=
  OnStop r (Full (owes c S P rt b gl W heap ps + (C.insts + 1))) ∧
  ((∀ s, r ≠ .Err (.Stop s)) →
    (∃ ps', Goes C ctx nodes c S P rt b gl (C.insts + 1) W heap ps W' heap' ps') ∧
      wanted.val.length ≤ C.insts)

end Lemma.Size
