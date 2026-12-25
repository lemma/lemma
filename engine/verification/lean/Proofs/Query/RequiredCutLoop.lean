module
public import Proofs.Query.RequiredCutRound
public import Proofs.Query.PendingSelect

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
theorem RequiredHost.cut_loop (b : RequiredHost host m live word entry place flag record row stride bound)
    {z : Sizes} {S0 S : Place → Set Key} {ms : Requireds} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {state : M} {prior : List Event}
    (runtime : StrictHost host m live) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (fresh : FreshHost eval.outcome.Place host m live place)
    (fits : (requestContext c dp).Fits) (precision : (requestContext c dp).δ = δRust)
    (E : CutEnv nodes c dp z P k)
    (visit : CutVisits host m live bound nodes c dp z P k)
    (he : NodesWithin nodes c.prog needLen e)
    (I : REnd origin collect (some z) nodes c dp π₀ S0 S ms W heap ps)
    {id0 : Usize} (hi : ps[id0.val]? = some π₀) (hg : Gd c dp π₀) (hs : Sorted π₀.frame)
    (hm : z.G π₀) (remaining : Nat)
    (steps : P - {σ | S σ ≠ Set.univ}.ncard + (if ms.changed then 1 else 0) ≤ remaining)
    (room : 18 * (owedCut P k W heap + remaining * requiredRoundAdds P e z.C.insts + 1) + 1 ≤ bound)
    (active : live state prior) (pass : Passed m prior) :
    try_solve_loop (RequiredBuffer.Blanket host) W heap state id0 ms ⦃ r =>
      WorldEnded m live prior id
        (do let (a,t,g,_) ← try_solve_loop Lemma_irEvalQueryMachineRequiredBuffer W heap () id0 ms
            ok (a,t,g)) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  unfold try_solve_loop
  rw [loop.eq_1,loop.eq_1]
  cases hc : ms.changed
  case false =>
    simp only [try_solve_loop.body,hc,Bool.false_eq_true,↓reduceIte,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using active) (by simpa using pass) rfl
  case true =>
  simp only [hc,↓reduceIte] at steps
  cases remaining
  case zero => omega
  case succ d =>
  rw [Nat.succ_mul d] at room
  have hZ : SzEnv (some z) nodes c dp := fun _ h => by cases h; exact ⟨P,k,E⟩
  have hInG : InG (some z) π₀ := fun _ h => by cases h; exact hm
  obtain ⟨ms1,opening,I1,hw,hf⟩ := spec_imp_exists I.open
  simp only [try_solve_loop.body,hc,↓reduceIte,opening,bind_ok,Std.bind_assoc]
  refine spec_bind (b.cut_round runtime items fresh fits precision E visit he I1 hw hf hi hg hs hm
    (fun σ h => I.made σ h z rfl) (by omega) active pass) ?_
  rintro ⟨r,t,w,g,s⟩ ⟨xs,ax,ans⟩
  dsimp only at ans ⊢
  rcases ans with ⟨here,paid,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact .stopped pass ax stop rfl
  obtain ⟨⟨r',t',w',g',⟨⟩⟩,direct,endCall⟩ := (HeapSpec.bind_eq_ok ..).mp same
  simp only [uncurry,Result.ok.injEq,Prod.mk.injEq] at endCall
  obtain ⟨er,et,ew,eg⟩ := endCall
  subst r' t' w' g'
  simp only [direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases r
  case Err err =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact .granted ax here paid rfl
  case Ok u =>
  obtain ⟨N,S2,ps2,I2,hi2⟩ := (post_spec (required_round_spec fits precision hZ I1 hw hf hi hg hs
    hInG I.made)).out direct
  dsimp only at I2 hi2
  have cost := ((required_round_size E fits precision I1 hw hf hi hg hs hm
    (fun σ h => I.made σ h z rfl) he).out direct).2 u rfl
  dsimp only at cost
  have E2 := cut_add E N
  have hB := round_known E2 I2
  simp only [bind_ok]
  refine WorldEnded.after_writes ax pass ?_
  refine b.cut_loop (z := z.add N) runtime items fresh fits precision E2 visit he I2 hi2 hg hs
    ((hInG.more N) _ rfl) d ?_ (by dsimp only [Sizes.add]; omega) here paid
  obtain ⟨hfin,-⟩ := known_le I2.rnd.st.requireds
  have hsub : {σ | S σ ≠ Set.univ} ⊆ {σ | S2 σ ≠ Set.univ} := fun σ h => I2.rnd.kept σ h
  have h1 := Set.ncard_le_ncard hsub hfin
  split
  · rename_i changed
    obtain ⟨σ, -, h2, h3⟩ := I2.rnd.shrank changed
    have := Set.ncard_lt_ncard (s := {σ | S σ ≠ Set.univ}) ⟨hsub, fun h => h h3 h2⟩ hfin
    omega
  · omega
termination_by remaining

end Lemma.Ir.Execution
