module
public import Proofs.Query.RequiredBranchLoop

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

variable {frame : Usize} {Φ : Frame} {bs : Slice ir.program.Branch} {bl : List (Expr × Expr)}

set_option maxHeartbeats 1300000 in
theorem RequiredHost.choose_loop (b : RequiredHost host m live word entry place flag record row stride bound)
    (hΦ : FrameRep nodes heap frame.val Φ) (hb : BranchesRep nodes bs.val bl)
    {ps : List Place} (places : ps.length ≤ bound) (cells : 2 * heap.cells.val.length ≤ bound)
    {ms : Requireds} {state : M} {prior : List Event} {acc : KeySet} {X : Set Key}
    (T : St Z nodes c dp S ms W heap ps) (hw : ∀ σ, InBranch Φ bl σ → Wait ms ps σ → AtRow σ)
    (tracked : Tracks ms.collect_keys heap acc X)
    (active : live state prior) (pass : Passed m prior) (j : Usize) :
    branchLoop (RequiredBuffer.Blanket host) ms W frame bs state acc none j ⦃ r =>
      WorldEnded m live prior Halt.Stop
        (directRead (branchLoop Lemma_irEvalQueryMachineRequiredBuffer ms W frame bs () acc none j))
        (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  by_cases lt : j < Slice.len bs
  case neg =>
    simp only [directRead,branchLoop_end lt,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using active) (by simpa using pass) rfl
  have inside : j.val < bs.val.length := lt
  have atJ := List.getElem?_eq_getElem inside
  obtain ⟨x,y,hxy,hx,hy⟩ := branches_get hb atJ
  have mem := List.mem_of_getElem? hxy
  have need : ∀ σ, σ = ⟨Φ,x⟩ ∨ σ = ⟨Φ,y⟩ → Wait ms ps σ → AtRow σ :=
    fun σ h => hw σ ⟨_,mem,h⟩
  obtain ⟨k,inc,kv⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
  have succ : k.val = j.val + 1 := by simpa using kv
  obtain ⟨⟨r,t,w,s⟩,call,xs,ax,out⟩ := spec_imp_exists
    (b.branch_set T hΦ hx hy tracked need places cells active pass)
  have world : w = W := (branch_same _).out call
  subst w
  rw [branchLoop_step lt atJ inc,branchLoop_step lt atJ inc,call,bind_ok]
  rcases out with ⟨here,paid,direct⟩ | ⟨reason,err,stop,_⟩
  case inr =>
    change r = .Err (.Stop reason) at err
    subst r
    exact (spec_ok _).mpr (.stopped pass ax stop rfl)
  have room := b.layout.room
  obtain ⟨⟨res,u,w,⟨⟩⟩,run,post⟩ := spec_imp_exists
    (branch_set_spec T (by omega) hΦ hx hy tracked need)
  simp only [directRead,run,uncurry,bind_ok,Result.ok.injEq,Prod.mk.injEq] at direct
  obtain ⟨rfl,rfl,eqW⟩ := direct
  subst w
  dsimp only at post here paid
  simp only [directRead,run,uncurry,bind_ok]
  refine WorldEnded.after_writes ax pass ?_
  cases res
  case Err e =>
    simp only [uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here) (by simpa using paid) rfl
  case Ok ks =>
    obtain ⟨ps1,T1,step,track,_⟩ := post
    have same := T1.world.table.1.length_eq.symm.trans T.world.table.1.length_eq
    rw [← step.requireds.mode] at track
    exact b.choose_loop hΦ hb (ps := ps1) (by omega) cells T1
      (fun σ h wait => hw σ h ((step.wait T _).mp wait)) track here paid k
termination_by bs.val.length - j.val
decreasing_by omega

theorem RequiredHost.choose_set (b : RequiredHost host m live word entry place flag record row stride bound)
    (T : St Z nodes c dp S ms W heap ps) {d : Usize} {x : Expr}
    (hΦ : FrameRep nodes heap frame.val Φ) (hd : ExprRep nodes d.val x)
    (hb : BranchesRep nodes bs.val bl)
    (hw : ∀ σ, σ = ⟨Φ,x⟩ ∨ InBranch Φ bl σ → Wait ms ps σ → AtRow σ)
    (places : ps.length ≤ bound) (cells : 2 * heap.cells.val.length ≤ bound)
    (active : live state prior) (pass : Passed m prior) :
    ms.try_choose_set (RequiredBuffer.Blanket host) W frame d bs state ⦃ r =>
      WorldEnded m live prior Halt.Stop
        (directRead (ms.try_choose_set Lemma_irEvalQueryMachineRequiredBuffer W frame d bs ()))
        (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  obtain ⟨xs,ax,t,s,out⟩ := b.read_key T (p := ⟨frame,d⟩) (ρ := ⟨Φ,x⟩)
    ⟨hΦ,hd⟩ (hw _ (.inl rfl)) places cells active pass
  unfold Requireds.try_choose_set
  rcases out with ⟨r,call,eq,here,paid,T1,step,answer⟩ | ⟨reason,call,stop⟩
  case inr =>
    erw [call,bind_ok]
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WorldEnsure.from_halt,spec_ok]
    exact .stopped pass ax stop rfl
  erw [call,bind_ok,eq,bind_ok]
  refine WorldEnded.after_writes ax pass ?_
  cases r
  case Err e =>
    simp only [directRead,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WorldEnsure.from_halt,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here) (by simpa using paid) rfl
  case Ok ks =>
    have track := answer.1
    rw [← step.requireds.mode] at track
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    exact b.choose_loop hΦ hb places cells T1
      (fun σ h wait => hw σ (.inr h) ((step.wait T _).mp wait)) track here paid 0#usize

end Lemma.Ir.Execution
