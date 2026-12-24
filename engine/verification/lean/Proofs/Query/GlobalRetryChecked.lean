module
public import Proofs.Query.GlobalChildrenChecked
public import Proofs.Query.SizeGlobalWalk
public import Proofs.Query.VisitBudget

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure WorldStorage
open plan.occurrences.Direct.Insts QuerySearch Lemma.Size

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record slot stride pair way : Usize}
    {bound : Nat} {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec}
    {id : Usize} {π : Place} {pi : eval.outcome.Place}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Link.PathsSpec

open Globals

open Aeneas.Std.ControlFlow

variable {C : Caps} {ctx : context.Ctx} {S : Start} {P fee g : Nat} {rt : Rate}

/-- The retry spends the ordinary visit allowance for the unfinished operand.
    The same bound is used after a later dependency suspends the walk. -/
def VisitCalls (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (C : Caps) (ctx : context.Ctx) (nodes : List ir.program.Node) (c : Ctx) (S : Start)
    (P : Nat) (rt : Rate) (bound : Nat) : Prop :=
  ∀ {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {pi : outcome.Place} {π : Place} {state : M} {prior : List Event},
    Rest C ctx nodes c S W heap ps → PlaceRep nodes heap pi π → Late.MadeP (wide c) c.ann S π →
    18 * (wideDue c S P rt W heap ps + 1) + 1 ≤ bound →
    live state prior → Passed m prior →
    W.try_ensure (RoundBuffer.Blanket host) heap pi state ⦃ r =>
      WorldEnded m live prior _root_.id (W.ensure heap pi) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄

set_option maxHeartbeats 4500000 in
/-- Each retry finishes a new place, so the remaining traversal charge pays
    for the repeated scan. A refused write ends this invocation immediately. -/
theorem WalkHost.global_step (b : WalkHost host m live word entry place flag record slot stride pair way)
    (layout : WalkLayout m place flag record slot stride pair way bound)
    (V : WideEnv C ctx nodes c S P rt fee) (visit : VisitCalls host m live C ctx nodes c S P rt bound)
    (hm : Late.MadeP (wide c) c.ann S π) (hnl : ¬ LeafW (c.widening c.ann) π)
    {Q : Key} {I : Instance} {rs : List Place} (hi : AInstanceAt (c.widening c.ann) Q I rs)
    {i : Usize} {d l : Nat} {units : Slice (Usize × Usize × Usize)}
    (hu : UnitsOk c d l units.val) {leads : Slice Bool} (hL : LeadsOk c d l leads.val)
    (hg : globalChildren C units.val.length ≤ g)
    {state : M} {prior : List Event} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (here : live state prior) (paid : Passed m prior)
    (R : Rest C ctx nodes c S W heap ps) (hπ : ps[id.val]? = some π) (hpi : PlaceRep nodes heap pi π)
    (hI : InstanceRep nodes heap i.val I)
    (space : 18 * (owed c S P rt (fee + g) W heap ps + g + 1) + 1 ≤ bound) :
    W.global_step (RoundBuffer.Blanket host) heap i units leads state ⦃ r =>
      WorldEnded m live prior _root_.id (do
        let (res,w,h,_) ← W.global_step Lemma_irEvalQueryWorldRoundBuffer heap i units leads ()
        ok (res,w,h)) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  unfold eval.query.world.World.global_step eval.query.world.World.global_step_loop
  rw [loop.eq_1]
  conv in (loop _ (W,heap,(),none)) => rw [loop.eq_1]
  simp only [eval.query.world.World.global_step_loop.body,core.option.Option.is_none,
    Option.isNone_none,↓reduceIte]
  have a := (MergeWrites.start (bound := bound) b.records.merge.wordSize).layout
    layout.arrays.cells layout.arrays.start
  obtain ⟨u,⟨empty,new,active,pass,direct⟩ | ⟨reason,new,stop⟩⟩ :=
    b.records.merge.empty_decision b.records.width here paid
  case inr =>
    simp only [new,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid a stop rfl
  have init := idSet_new_spec
  rw [direct,spec_ok] at init
  simp only [Std.bind_assoc,new,direct_new_ids,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.after_writes a paid ?_
  obtain ⟨R0,E,K⟩ := exists_known R.rep.toWorldCore R.wf R.rep.idle.2.2.1 (id := id.val)
    fun v hv => by rw [R.rep.idle.2.2.2 v (List.mem_of_getElem? hv)]; simp
  have A : WorldEnsure.At nodes c (wide c) R0 E id.val π pi W heap ps := ⟨K,hπ,hm.1,hpi⟩
  have le := held_le_owed (c := c) (S := S) (P := P) (rt := rt) (b := fee + g) W heap ps
  refine spec_bind (b.global_children active pass V.setup V.rep A hnl hi hI hu hL
    (PlacesOf.empty init) R.held (known_reads K (by omega)) layout (by omega)) ?_
  rintro ⟨res,W2,h2,mine,u2⟩ end2
  obtain ⟨ys,ay,result⟩ := end2.run
  rcases result with ⟨active2,pass2,run⟩ | ⟨reason,rfl,stop⟩
  case inr =>
    simp only [bind_ok,spec_ok]
    exact WorldEnded.stopped pass ay stop rfl
  simp only [run,bind_ok]
  cases res with
  | Ok children =>
    simp only [bind_ok]
    rw [loop.eq_1]
    conv in (loop _ (W2,h2,(),some _)) => rw [loop.eq_1]
    simp only [
      Option.isNone_some,Bool.false_eq_true,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact WorldEnded.granted ay active2 pass2 rfl
  | Err err =>
  cases err with
  | Stop reason =>
    simp only [uncurry,bind_ok,spec_ok]
    exact WorldEnded.granted ay active2 pass2 rfl
  | Need q =>
  simp only [Std.bind_assoc,uncurry]
  refine WorldEnded.after_writes ay pass ?_
  have calm := global_children_calm W heap i units leads empty ⟨R.rep.idle.2.2.1,R.rep.idle.2.2.2⟩
  have proof := calm.spec (global_children_spec V.setup V.rep A hnl hi hI hu hL (PlacesOf.empty init))
  rw [run,spec_ok] at proof
  obtain ⟨⟨ps2,n,mv,-,-,need,-⟩,idle⟩ := proof
  have cap := post_iff.mp (eval_query_world_World_try_global_children R.held i units leads empty) _ run
  have cost := cap.1.2.mono hg
  obtain ⟨R2,step⟩ := R.move mv idle cost.caps cost.globals
  obtain ⟨ρ,hp,hρ,-,unfinished,inside⟩ := need q List.mem_cons_self
  have made : Late.MadeP (wide c) c.ann S ρ := ⟨hρ,inside _ (Late.madeCheck_world V.table) hm.2⟩
  have fresh : ∀ j : Nat, ps2[j]? = some ρ → W2.finished.val[j]? ≠ some true := by
    intro j hj yes
    rw [unfinished j hj] at yes
    cases yes
  have count : W2.finished.val.count true = W.finished.val.count true := by
    rw [mv.finished]; exact count_app_false _ _
  dsimp only at R2 step
  have debit : owed c S P rt (fee + g) W2 h2 ps2 ≤ owed c S P rt (fee + g) W heap ps + g := by
    have old := move_spare (w₀ := c.widening c.ann) (A := c.ann) (S := S) (P := P)
      (K0 := rt.step) (M0 := rt.path) (C := rt.caps) (e := rt.parts) (N := rt.runs) mv cost.met
    have added := cost.size
    dsimp only at old added
    unfold owed wideDue
    rw [count]
    omega
  refine spec_bind (visit R2 hp made (by unfold owed at debit space; omega) active2 pass2) ?_
  rintro ⟨ans,W3,h3,u3⟩ ⟨zs,az,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active3,pass3,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped pass2 az stop rfl
  simp only [try_ensure_direct,same,uncurry,bind_ok]
  cases ans with
  | Err reason =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact WorldEnded.granted az active3 pass3 rfl
  | Ok doneId =>
  have out := post_iff.mp (ensure_owed V R2 hp made) _ same
  obtain ⟨ps3,R3,small,next,-,-,progress⟩ := out.2 doneId rfl
  have progress := progress fresh
  have room := Rested.room V R2 made fresh
  dsimp only at small progress next
  have dec : P - W3.finished.val.count true < P - W.finished.val.count true := by omega
  have saved : (P - W3.finished.val.count true) * g + g ≤ (P - W2.finished.val.count true) * g := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  rw [owed_add] at debit
  have space3 : 18 * (owed c S P rt (fee + g) W3 h3 ps3 + g + 1) + 1 ≤ bound := by
    rw [owed_add]; omega
  simp only [bind_ok]
  exact WorldEnded.after_writes az pass2 (b.global_step layout V visit hm hnl hi hu hL hg
    active3 pass3 R3 (QueryWays.pre_get (step.trans next).places hπ)
    (heapExtends_place (step.trans next).heap hpi) (heapExtends_instance (step.trans next).heap hI) space3)
termination_by P - W.finished.val.count true
decreasing_by exact dec

end Lemma.Ir.Execution
