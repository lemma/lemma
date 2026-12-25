module
public import Proofs.Query.SizeClose
public import Proofs.Query.RequiredLoop
import all Aeneas.Data.List.List

/-! Scheduling a missing operand or a batch of projected members keeps
the widening world's outstanding work, including any earlier records. -/

@[expose] public section
open Lemma.plan.occurrences.Direct.Insts
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
namespace Lemma.Size
open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.WorldEnsure

variable {C : Caps} {ctx : eval.context.Ctx} {S : Start} {P b gl : Nat} {rt : Rate}
  {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
  {heap : eval.heap.Heap} {ps : List Place}

theorem push_needs_goes (R : Rest C ctx nodes c S W heap ps)
    {q : eval.outcome.Place} {more : Slice eval.outcome.Place}
    (rep : ∀ p ∈ q :: more.val, ∃ π, PlaceRep nodes heap p π)
    (stack : alloc.vec.Vec Usize) :
    Post (eval.query.machine.try_push_needs Lemma_irEvalQueryMachineRequiredBuffer W q more stack ()) fun r =>
      OnErr r.1 (Full (owes c S P rt b gl W heap ps + (more.val.length + 1))) ∧
      ∀ u, r.1 = .Ok u → ∃ ps', Goes C ctx nodes c S P rt b gl (more.val.length + 1)
        W heap ps r.2.1 heap ps' ∧ r.2.2.1.val.length ≤ stack.val.length + (more.val.length + 1) := by
  unfold eval.query.machine.try_push_needs eval.query.machine.try_push_needs_loop
  refine post_loop (fun x => ∃ j ps1, j + x.2.2.2.val = more.val.length ∧
    Goes C ctx nodes c S P rt b gl j W heap ps x.1 heap ps1 ∧
    x.2.1.val.length ≤ stack.val.length + j) ⟨0,ps,by simp,.refl R,Nat.le_refl _⟩ ?_
  rintro ⟨W1,st1,⟨⟩,k⟩ ⟨j,ps1,hj,g,hs⟩
  dsimp only at hj g hs ⊢
  have bound := g.size
  simp only [eval.query.machine.try_push_needs_loop.body,WorldStorage.try_id_eq,Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,bind_ok]
  split
  · have pos : 0 < k.val := by scalar_tac
    obtain ⟨i,sub,hi⟩ := spec_imp_exists (Usize.sub_spec (x := k) (y := 1#usize) (by scalar_tac))
    have index : i.val + 1 = k.val := by
      have : i.val = k.val - 1 := by simpa using hi.1
      omega
    have lt : i.val < more.val.length := by omega
    obtain ⟨π,hπ⟩ := rep _ (List.mem_cons_of_mem _ (List.getElem_mem lt))
    rw [sub,bind_ok,slice_index_ok (List.getElem?_eq_getElem lt),bind_ok]
    refine post_bind (id_goes (P := P) (rt := rt) (b := b) (gl := gl) g.rest hπ) ?_
    rintro ⟨r,W2⟩ ⟨err,done⟩
    dsimp only at err done ⊢
    refine post_branch (fun id hr => ?_) (fun s hr => ?_) <;> subst hr
    · obtain ⟨ps2,g2,_⟩ := done id rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      refine post_bind (Aeneas_Std_alloc_vec_Vec_push _ _) fun st2 h2 =>
        post_ok.mpr ⟨j+1,ps2,by dsimp only; omega,g.trans g2,?_⟩
      simp only [h2,List.length_append,List.length_singleton]
      omega
    · exact post_residual (post_ok.mpr ⟨Full.mono err (by omega),fun _ h => by cases h⟩)
  · obtain ⟨π,hπ⟩ := rep _ List.mem_cons_self
    refine post_bind (id_goes (P := P) (rt := rt) (b := b) (gl := gl) g.rest hπ) ?_
    rintro ⟨r,W2⟩ ⟨err,done⟩
    dsimp only at err done ⊢
    refine post_branch (fun id hr => ?_) (fun s hr => ?_) <;> subst hr
    · obtain ⟨ps2,g2,_⟩ := done id rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      refine post_bind (Aeneas_Std_alloc_vec_Vec_push _ _) fun st2 h2 =>
        post_ok.mpr ⟨trivial,fun _ _ => ⟨ps2,(g.trans g2).mono (by omega),?_⟩⟩
      simp only [h2,List.length_append,List.length_singleton]
      omega
    · exact post_residual (post_ok.mpr ⟨Full.mono err (by omega),fun _ h => by cases h⟩)

end Lemma.Size
