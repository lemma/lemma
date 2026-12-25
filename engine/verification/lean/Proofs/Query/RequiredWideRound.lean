module
public import Proofs.Query.RequiredRoundChecked
public import Proofs.Query.RequiredWideBudget
public import Proofs.Query.RequiredRulesChecked
public import Proofs.Query.RequiredStepChecked
public import Proofs.Query.ClosureRecord
public import Proofs.Query.StableWideStep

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


open Classical
variable {z : Sizes}

variable {origin : SolveStart} {collect : Bool} {S0 : Place → Set Key}


variable {π₀ : Place} {stack : alloc.vec.Vec Usize}

open Lemma.Size

variable {P fee k : Nat} {rt : Rate}
theorem RequiredHost.wide_round (b : RequiredHost host m live word entry place flag record row stride bound)
    (runtime : StrictHost host m live) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (fresh : FreshHost eval.outcome.Place host m live place)
    (V : WideEnv z.C z.ctx nodes c z.S P rt fee) (world : z.w₀ = c.widening c.ann)
    (E : CutEnv nodes c none z P k)
    (visit : VisitCalls host m live z.C z.ctx nodes c z.S P rt bound)
    (parts : NodesWithin nodes c.prog needLen bound)
    (R : Rest z.C z.ctx nodes c z.S W heap ps)
    (I : Rnd origin false (some z) nodes c none S0 S ms W heap ps)
    (hw : ∀ σ, ¬ Wait ms ps σ) (hf : ∀ σ, ¬ Fin ms ps σ)
    {id0 : Usize} (hi : ps[id0.val]? = some π₀) (hg : Gd c none π₀) (hs : Sorted π₀.frame)
    (hm : z.G π₀) (hSm : ∀ σ, S σ ≠ Set.univ → z.G σ)
    (one : 1 ≤ P)
    (room : 18 * (owed c z.S P rt fee W heap ps + 3 * P * visitAllowance z.C.insts + 1) + 1 ≤ bound)
    (active : live state prior) (pass : Passed m prior) :
    try_required_round (RequiredBuffer.Blanket host) ms W heap id0 state ⦃ RequiredRoundEnded m live prior
      (try_required_round Lemma_irEvalQueryMachineRequiredBuffer ms W heap id0 ()) ⦄ := by
  let safe := fun t w g ps' st (v : alloc.vec.Vec Usize) => ∃ j,
    j + 1 ≤ charged t ps' st ∧
    Goes z.C z.ctx nodes c z.S P rt fee 0 (j * visitAllowance z.C.insts) W heap ps w g ps' ∧
    v.val.length ≤ 1 + j * visitAllowance z.C.insts
  have hZ : SzEnv (some z) nodes c none := fun _ h => by cases h; exact ⟨P,k,E⟩
  refine b.round_run runtime items fresh V.rep V.step hZ parts (safe := safe) ⟨?_⟩ I
    hw hf hi hg hs hm hSm (by omega) ?_ active pass
  · rintro N T0 T π orig ms1 w g ps1 st act v I1 ne ⟨j,hj,go,len⟩
    have paid := charged_step_le (cut_add E N) I1
    have enough := Nat.mul_le_mul_right (visitAllowance z.C.insts)
      (show j + activeCost ms1 ps1 st ≤ 3 * P by omega)
    rw [Nat.add_mul] at enough
    have cost := go.size
    simp only [owes,Nat.mul_zero,Nat.add_zero] at cost
    have slack : 2 * z.C.insts + 2 ≤ 3 * P * visitAllowance z.C.insts :=
      Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨b.records.wide_step_calls b.layout (z := z.add N) V world (cut_add E N) visit go.rest
      (by dsimp only [Sizes.add]; omega) (by dsimp only [Sizes.add]; omega),?_⟩
    intro N' T' t w' g' ps' st' act' dst u direct I2 _ progress
    obtain ⟨ps2',g2,len2⟩ := ((wide_visit (gl := 0) V E world I1 ne).out direct).2 u rfl
    obtain rfl := places_unique g2.rest.rep.table I2.rnd.st.world.table
    refine ⟨j + activeCost ms1 ps1 st,by omega,?_,?_⟩
    · rw [Nat.add_mul]; exact go.trans g2
    · dsimp only at len2; rw [Nat.add_mul]; omega
  · intro stack hstack
    refine ⟨0,?_,?_,by simp [hstack]⟩
    · have h : RequiredLoop.Fresh ms ps π₀ := ⟨hf _,hw _⟩
      simp only [charged,exists_on_top,h,↓reduceIte]
      omega
    · rw [Nat.zero_mul]
      exact Goes.refl R

end Lemma.Ir.Execution
