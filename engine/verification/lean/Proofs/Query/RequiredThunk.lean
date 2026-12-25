module
public import Proofs.Query.RequiredRulesChecked
public import Proofs.Query.RequiredFormInputs
public import Proofs.Query.DecisionWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table QueryTable RequiredLoop
open query.machine plan.occurrences.Direct.Insts WorldStorage
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.RequiredRule Lemma.Ir.Possible

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row stride : Usize}
    {bound : Nat} {ms : Requireds} {Z : Option Sizes} {nodes : List ir.program.Node}
    {c : Ctx} {dp : Option Nat} {S : Place → Set Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

open Lemma.Ir.QueryDepthW.Family Lemma.Link.Lists WorldEnsure


variable {wanted : alloc.vec.Vec eval.outcome.Place}

theorem RequiredHost.pending_rule (b : RequiredHost host m live word entry place flag record row stride bound)
    (T : St Z nodes c dp S ms W heap ps) {t : Usize} {τ : Thunk} (ht : ThunkRep nodes heap t.val τ)
    (hw : ∀ e Φ, τ = .pending e Φ → Wait ms ps ⟨Φ,e⟩ → AtRow ⟨Φ,e⟩)
    (places : ps.length ≤ bound) (cells : 2 * heap.cells.val.length ≤ bound)
    (active : live state prior) (pass : Passed m prior) :
    (do
      let o ← pending_place heap t
      match o with
      | none => emptyRule (table.IndexBuffer.Blanket host) ms W heap wanted state
      | some q =>
        let (r,t,s) ← ms.try_get (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
          (plan.typing.Slot.Blanket _ host) W q state
        ok (r,t,W,heap,wanted,s)) ⦃ RuleEnded m live prior
    (do
      let o ← pending_place heap t
      match o with
      | none => emptyRule QueryTable.directIds ms W heap wanted ()
      | some q =>
        let (r,t,s) ← ms.try_get QueryTable.directIds (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) W q ()
        ok (r,t,W,heap,wanted,s)) ⦄ := by
  obtain ⟨o,call,h⟩ := spec_imp_exists (RequiredLoop.pending_place_spec ht)
  rw [call,bind_ok,bind_ok]
  cases τ with
  | ready v =>
    dsimp only at h
    subst o
    exact b.empty_rule active pass
  | pending e Φ =>
    obtain ⟨q,rfl,hq⟩ := h
    exact b.get_rule T hq (hw e Φ rfl) places cells active pass

theorem RequiredHost.fresh_places (b : RequiredHost host m live word entry place flag record row stride bound)
    (fresh : FreshHost eval.outcome.Place host m live place)
    {frame : Usize} {Φ : Frame} {v : alloc.vec.Vec Usize} {es : List Expr}
    (hΦ : FrameRep nodes heap frame.val Φ)
    (he : List.Forall₂ (ExprRep nodes) (v.val.map (·.val)) es)
    (small : v.val.length ≤ bound) (active : live state prior) (pass : Passed m prior) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (plan.premises.TableBuffer.Blanket.fresh eval.outcome.Place host state (alloc.vec.Vec.len v) =
        ok (.Ok (alloc.vec.Vec.new _),next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        ∃ qs, eval.reads.fill_places frame (alloc.vec.Vec.deref v) (alloc.vec.Vec.new _) = ok qs ∧
          List.Forall₂ (PlaceRep nodes heap) (alloc.vec.Vec.deref qs).val (Parts Φ es)) ∨
      ∃ reason, plan.premises.TableBuffer.Blanket.fresh eval.outcome.Place host state (alloc.vec.Vec.len v) =
        ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  have fit := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ small) b.layout.places
  have space : Addressable m.bits (freshEvents v.val.length place.val) := by
    by_cases zero : v.val.length = 0 <;> simp [Addressable,freshEvents,zero,fit]
  obtain ⟨s,run⟩ := fresh_column fresh b.records.width active pass (alloc.vec.Vec.len v)
  refine ⟨_,space,s,?_⟩
  rcases run with ⟨start,here,paid⟩ | stop
  · obtain ⟨qs,hq,hqr⟩ := spec_imp_exists (places_of_rep frame Φ (alloc.vec.Vec.deref v) es hΦ
      (by rw [deref_val]; exact he))
    exact .inl ⟨start,here,paid,qs,hq,by rw [deref_val]; exact hqr⟩
  · exact .inr stop

end Lemma.Ir.Execution
