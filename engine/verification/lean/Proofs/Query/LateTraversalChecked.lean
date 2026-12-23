module
public import Proofs.Query.LateMembersChecked
public import Proofs.Query.LateSourcesChecked
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval WorldEnsure Lemma.Machine Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {bound : Nat} {nodes : List ir.program.Node}
    {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
    {pi : outcome.Place} {W : eval.query.world.World} {h : heap.Heap} {ps : List Place}
open QueryTable Lemma.Link.WorldStorage eval.query.world QueryDepthW QueryDepthW.Rank

variable {word entry place flag record row : Usize}

open Lemma.Size eval.query.table

set_option maxHeartbeats 2000000 in
theorem RecordHost.late_sources (b : RecordHost host m live word entry place flag record row)
    (strict : StrictHost host m live)
    (here : live state prior) (paid : Passed m prior)
    (hS : Stage c w) (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (budget : ReadBudget W ps R bound)
    (fit : WorldEnsure.Fit h 64)
    (previous : w.cut → LateBudget W E (Near w c.ann π) bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {el : Elems} {T : Thunk → Prop} {F : Place → Prop} (hel : ElemsOf nodes h ps el T F)
    (space : 2 * (held W h + 2 * (C.elems + 1) + 2 + 2 * (h.cells.val.length + 1)) ≤ bound) :
    W.late_elements (ProjectionBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
        h pi el state ⦃ r => WorldEnded m live prior Halt.Stop
        (do let (out,t,g,d,_) ← W.late_elements Lemma_irEvalQueryWorldProjectionBuffer
              (Lemma_irPlanTypingSlot _) h pi el ()
            ok (out,t,g,d))
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  unfold eval.query.world.World.late_elements
  simp only [Lemma.Link.QueryGraph.kind_eq',bind_ok]
  by_cases hc : w.cut
  swap
  · have hk : W.kind = .Widening := by
      cases h : W.kind with
      | Widening => rfl
      | Accepting => exact absurd (A.known.core.kind.mp h) hc
    simp only [hk,decide_true,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have hk : W.kind ≠ .Widening := by rw [A.known.core.kind.mpr hc]; simp
  simp only [hk,decide_false,Bool.false_eq_true,↓reduceIte]
  have fit' := fit.mono (show 64 ≤ 1024 by omega)
  have past := previous hc
  refine spec_bind (b.late_of_element here paid hS A hc fit' layout budget past caps hel
    (by omega)) ?_
  rintro ⟨r1,t1,g1,d1,s1⟩ ⟨xs1,ax1,answer1⟩
  dsimp only at answer1 ⊢
  rcases answer1 with ⟨live1,pass1,same1⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax1 stop rfl
  obtain ⟨⟨out,t,g,d,⟨⟩⟩,call1,eq1,post1⟩ := spec_imp_exists
    (late_of_element_spec hS A hc fit' hel)
  rw [call1,bind_ok] at same1
  cases ok_injective same1
  dsimp only at eq1 post1
  subst g1
  simp only [call1,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases r1 with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax1 live1 pass1 rfl
  | Ok _ =>
  simp only [bind_ok]
  obtain ⟨ps1,n1,move1,known1,hel1,-⟩ := post1
  dsimp only at move1 known1 hel1
  have cap1 := ((eval_query_world_World_late_of_element caps pi el).out call1).2
  have cost1 := cap1.size
  dsimp only at cost1
  have caps1 := cap1.caps
  have A1 := A.next move1 known1
  have past1 := past.move move1
  have budget1 := budget.move A.known.core move1
  refine WorldEnded.after_writes ax1 paid ?_
  refine spec_bind (b.late_of_pick live1 pass1 hS A1 hc fit' layout budget1 past1 caps1 hel1
    (by omega)) ?_
  rintro ⟨r2,t2,g2,d2,s2⟩ ⟨xs2,ax2,answer2⟩
  dsimp only at answer2 ⊢
  rcases answer2 with ⟨live2,pass2,same2⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped pass1 ax2 stop rfl
  obtain ⟨⟨out,t,g,d,⟨⟩⟩,call2,eq2,post2⟩ := spec_imp_exists
    (late_of_pick_spec hS A1 hc fit' hel1)
  rw [call2,bind_ok] at same2
  cases ok_injective same2
  dsimp only at eq2 post2
  subst g2
  simp only [call2,uncurry,bind_ok]
  cases r2 with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax2 live2 pass2 rfl
  | Ok _ =>
  simp only [bind_ok]
  obtain ⟨ps2,n2,move2,known2,hel2,-⟩ := post2
  dsimp only at move2 known2 hel2
  have cap2 := ((eval_query_world_World_late_of_pick caps1 pi d1).out call2).2
  have cost2 := cap2.size
  dsimp only at cost2
  have caps2 := cap2.caps
  have A2 := A1.next move2 known2
  have past2 := past1.move move2
  have budget2 := budget1.move A1.known.core move2
  refine WorldEnded.after_writes ax2 pass1 ?_
  obtain ⟨check,test,room⟩ := spec_imp_exists (world_room_spec known2.core)
  simp only [test,bind_ok]
  cases check with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using live2)
      (by simpa using pass2) rfl
  | Ok _ =>
    simp only [bind_ok]
    exact b.late_of_members strict live2 pass2 hS A2 layout items budget2 hc room.1 past2
      caps2 hel2 (by omega)

end Lemma.Ir.Execution
