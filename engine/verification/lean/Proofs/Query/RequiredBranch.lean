module
public import Proofs.Query.RequiredFoldCalls
public import Proofs.Query.RequiredChoice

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

set_option maxHeartbeats 1500000 in
/-- Branches allocate in dependency order, then intersect the body with
    the later alternatives and union that result with the condition. -/
theorem RequiredHost.branch_set (b : RequiredHost host m live word entry place flag record row stride bound)
    (T : St Z nodes c dp S ms W heap ps) {frame : Usize} {Φ : Frame}
    {br : ir.program.Branch} {x y : Expr} {rest : KeySet} {R : Set Key}
    (hΦ : FrameRep nodes heap frame.val Φ) (hx : ExprRep nodes br.condition.val x)
    (hy : ExprRep nodes br.value.val y) (hrest : Tracks ms.collect_keys heap rest R)
    (hw : ∀ σ, σ = ⟨Φ,x⟩ ∨ σ = ⟨Φ,y⟩ → Wait ms ps σ → AtRow σ)
    (places : ps.length ≤ bound) (cells : 2 * heap.cells.val.length ≤ bound)
    (active : live state prior) (pass : Passed m prior) :
    ms.try_branch_set (RequiredBuffer.Blanket host) W frame br rest state ⦃ r =>
      WorldEnded m live prior Halt.Stop
        (directRead (ms.try_branch_set Lemma_irEvalQueryMachineRequiredBuffer W frame br rest ()))
        (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  unfold directRead Requireds.try_branch_set
  obtain ⟨xs,ax,t,s,out⟩ := b.read_key T (p := ⟨frame,br.condition⟩) (ρ := ⟨Φ,x⟩)
    ⟨hΦ,hx⟩ (hw _ (.inl rfl)) places cells active pass
  rcases out with ⟨r,call,eq,here,paid,T1,step,answer⟩ | ⟨reason,call,stop⟩
  case inr =>
    erw [call,bind_ok]
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WorldEnsure.from_halt,spec_ok]
    exact .stopped pass ax stop rfl
  erw [call,bind_ok,eq,bind_ok]
  refine WorldEnded.after_writes ax pass ?_
  cases r
  case Err e =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WorldEnsure.from_halt,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here) (by simpa using paid) rfl
  case Ok cond =>
  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  obtain ⟨ys,ay,u,s1,out⟩ := b.read_key T1 (p := ⟨frame,br.value⟩) (ρ := ⟨Φ,y⟩) ⟨hΦ,hy⟩
    (fun wait => hw _ (.inr rfl) ((step.wait T _).mp wait)) places cells here paid
  rcases out with ⟨r,call,eq,here1,paid1,_,_,answer1⟩ | ⟨reason,call,stop⟩
  case inr =>
    erw [call,bind_ok]
    simp only [uncurry,bind_ok,WorldEnsure.from_halt,spec_ok]
    exact .stopped paid ay stop rfl
  erw [call,bind_ok,eq,bind_ok]
  refine WorldEnded.after_writes ay paid ?_
  cases r
  case Err e =>
    simp only [uncurry,bind_ok,WorldEnsure.from_halt,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here1) (by simpa using paid1) rfl
  case Ok body =>
  simp only [uncurry,bind_ok]
  have track := answer1.1
  rw [step.requireds.mode] at track
  obtain ⟨zs,az,s2,out⟩ := b.combine_keys true T.world.wf track hrest cells here1 paid1
  rcases out with ⟨common,write,here2,paid2,same,both⟩ | ⟨reason,write,stop⟩
  case inr =>
    simp only [keyMerge,↓reduceIte] at write
    erw [write,bind_ok]
    simp only [uncurry,bind_ok,query.astep.lists.allocated,WorldEnsure.from_halt,spec_ok]
    exact .stopped paid1 az stop rfl
  simp only [keyMerge,↓reduceIte] at write same
  erw [write,bind_ok,same,bind_ok]
  simp only [uncurry,bind_ok,query.astep.lists.allocated]
  refine WorldEnded.after_writes az paid1 ?_
  obtain ⟨ws,aw,s3,out⟩ := b.combine_keys false T.world.wf answer.1 both cells here2 paid2
  rcases out with ⟨dst,write,here3,paid3,same,_⟩ | ⟨reason,write,stop⟩
  · simp only [keyMerge,Bool.false_eq_true,↓reduceIte] at write same
    erw [write,bind_ok,same,bind_ok]
    simp only [uncurry,bind_ok,spec_ok]
    exact .granted aw here3 paid3 rfl
  · simp only [keyMerge,Bool.false_eq_true,↓reduceIte] at write
    erw [write,bind_ok]
    simp only [uncurry,bind_ok,spec_ok]
    exact .stopped paid2 aw stop rfl

end Lemma.Ir.Execution
