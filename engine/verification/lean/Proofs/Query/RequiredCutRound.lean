module
public import Proofs.Query.RequiredCutBudget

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
variable {e : Nat}
theorem RequiredHost.cut_round (b : RequiredHost host m live word entry place flag record row stride bound)
    (runtime : StrictHost host m live) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (fresh : FreshHost eval.outcome.Place host m live place)
    (fits : (requestContext c dp).Fits) (precision : (requestContext c dp).δ = δRust)
    (E : CutEnv nodes c dp z P k)
    (visit : CutVisits host m live bound nodes c dp z P k)
    (he : NodesWithin nodes c.prog needLen e)
    (I : Rnd origin collect (some z) nodes c dp S0 S ms W heap ps)
    (hw : ∀ σ, ¬ Wait ms ps σ) (hf : ∀ σ, ¬ Fin ms ps σ)
    {id0 : Usize} (hi : ps[id0.val]? = some π₀) (hg : Gd c dp π₀) (hs : Sorted π₀.frame)
    (hm : z.G π₀) (hSm : ∀ σ, S σ ≠ Set.univ → z.G σ)
    (room : 18 * (owedCut P k W heap + requiredRoundAdds P e z.C.insts + 1) + 1 ≤ bound)
    (active : live state prior) (pass : Passed m prior) :
    try_required_round (RequiredBuffer.Blanket host) ms W heap id0 state ⦃ RequiredRoundEnded m live prior
      (try_required_round Lemma_irEvalQueryMachineRequiredBuffer ms W heap id0 ()) ⦄ := by
  let safe := fun t w g ps' st (_ : alloc.vec.Vec Usize) => ∃ j,
    j + left P z.C.insts t ps' st ≤ roundSteps P z.C.insts ∧
    owedCut P k w g ≤ owedCut P k W heap + j * requiredStepAdds e z.C.insts
  have hZ : SzEnv (some z) nodes c dp := fun _ h => by cases h; exact ⟨P,k,E⟩
  have amount := Nat.le_mul_of_pos_left (requiredStepAdds e z.C.insts)
    (show 0 < roundSteps P z.C.insts by unfold roundSteps; omega)
  have size := Nat.le_mul_of_pos_right (roundSteps P z.C.insts)
    (show 0 < requiredStepAdds e z.C.insts by unfold requiredStepAdds; omega)
  unfold requiredRoundAdds at room
  have min : e + 4 * z.C.insts + 1 ≤ roundSteps P z.C.insts * requiredStepAdds e z.C.insts := amount
  have parts : NodesWithin nodes c.prog needLen bound :=
    fun i n x hn hx hp => (he i n x hn hx hp).trans (by omega)
  refine b.round_run runtime items fresh fits precision hZ parts (safe := safe) ⟨?_⟩ I
    hw hf hi hg hs hm hSm (by omega) ?_ active pass
  · rintro N T0 T π orig ms1 w g ps1 st act v I1 ne ⟨j,hj,ho⟩
    have hl := I1.ids.length_eq
    rw [List.length_reverse] at hl
    have hst : st.length ≤ left P z.C.insts ms1 ps1 st := by unfold Lemma.Size.left; omega
    have := List.length_pos_of_ne_nil ne
    have enough := Nat.mul_le_mul_right (requiredStepAdds e z.C.insts)
      (show j + 1 ≤ roundSteps P z.C.insts by omega)
    rw [Nat.succ_mul] at enough
    have E1 := cut_add E N
    refine ⟨b.records.cut_step_calls b.layout fits precision E1 visit I1.rnd.st he
      (by dsimp only [Sizes.add]; omega) (by dsimp only [Sizes.add]; omega),?_⟩
    intro N' T' t w' g' ps' st' act' dst u direct I2 progress _
    obtain ⟨g1,g2⟩ := ((required_step_size E1 fits precision I1 ne he).out direct).2 u rfl
    dsimp only [Sizes.add] at g1 g2
    have hp := round_prog (cut_add E1 N') I2
    have hl2 := I2.ids.length_eq
    rw [List.length_reverse] at hl2
    have hfall := left_falls (i := z.C.insts) hp progress (by omega)
    refine ⟨j + 1,by omega,?_⟩
    rw [Nat.succ_mul]
    omega
  · intro stack hstack
    refine ⟨0,?_,by simp⟩
    have : (3 * P - prog ms) * (2 * z.C.insts + 4) ≤ 3 * P * (2 * z.C.insts + 4) :=
      Nat.mul_le_mul_right _ (by omega)
    unfold Lemma.Size.left roundSteps
    simp only [List.length_singleton]
    split <;> omega

end Lemma.Ir.Execution
