module
public import Proofs.Query.RequiredCutSolve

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
/-- The universal result needs no writes. A finite answer copies its
    distinct path identifiers in order using the ordinary append loop. -/
theorem RequiredHost.machine_output (b : RequiredHost host m live word entry place flag record row stride bound)
    {ks : KeySet} {required : Set Key} (keys : QueryRequired.KSet heap ks required)
    (cells : heap.cells.val.length ≤ bound) (active : live state prior) (paid : Passed m prior) :
    output (RequiredBuffer.Blanket host) ks state ⦃ r =>
      WorldEnded m live prior id (output Lemma_irEvalQueryMachineRequiredBuffer ks ()) (r.1,(),r.2) ⦄ := by
  cases ks with
  | All =>
    simp only [output,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using active)
      (by simpa using paid) rfl
  | Keys ids =>
    obtain ⟨xs,rep,paths,_⟩ := keys
    have len : ids.items.deref.val.length ≤ bound := by
      rw [Lemma.Proofs.deref_val,idSetRep_length rep]
      exact (QueryRequired.ids_length_le rep.2.1 paths).trans cells
    obtain ⟨writes,bill,next,dst,out⟩ := b.records.merge.append_parts_run (bound := bound)
      b.records.width ((Nat.le_add_right bound 2).trans b.layout.room)
      ids.items.deref (alloc.vec.Vec.new _) 0#usize (by simpa using len) active paid
    have fits := bill.layout b.layout.cells b.layout.start
    rcases out with ⟨run,call,here,pass⟩ | ⟨reason,run,stop⟩
    · simp only [output,append_parts,run,call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
      exact .granted fits here pass rfl
    · simp only [output,append_parts,run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err,spec_ok]
      exact .stopped paid fits stop rfl

set_option maxHeartbeats 1300000 in
theorem RequiredHost.machine_required (b : RequiredHost host m live word entry place flag record row stride bound)
    (runtime : StrictHost host m live) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (fresh : FreshHost eval.outcome.Place host m live place)
    (fits : (requestContext c dp).Fits) (precision : (requestContext c dp).δ = δRust)
    (E : CutEnv nodes c dp z P k)
    (visit : CutVisits host m live bound nodes c dp z P k)
    (he : NodesWithin nodes c.prog needLen e)
    (hW : WState (some z) nodes c dp W heap ps) (hk : W.kind = .Accepting)
    {p : eval.outcome.Place} (hp : PlaceRep nodes heap p π₀) (hg : Gd c dp π₀)
    (hs : Sorted π₀.frame) (hm : z.G π₀)
    (room : 18 * (owedCut P k W heap + requiredAdds P e z.C.insts + 1) + 1 ≤ bound)
    (active : live state prior) (pass : Passed m prior) :
    try_required (RequiredBuffer.Blanket host) W heap p state ⦃ r =>
      WorldEnded m live prior id (query.machine.required W heap p) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  have hZ : SzEnv (some z) nodes c dp := fun _ h => by cases h; exact ⟨P,k,E⟩
  have hInG : InG (some z) π₀ := fun _ h => by cases h; exact hm
  unfold query.machine.required try_required
  refine spec_bind (b.cut_solve (collect := true) runtime items fresh fits precision E visit he
    hW (fun _ => hk) hp hg hs hm room active pass) ?_
  rintro ⟨r,w,g,s⟩ ⟨xs,ax,ans⟩
  dsimp only at ans ⊢
  rcases ans with ⟨here,paid,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact .stopped pass ax stop rfl
  obtain ⟨⟨r',w',g',⟨⟩⟩,direct,endCall⟩ := (HeapSpec.bind_eq_ok ..).mp same
  simp only [uncurry,Result.ok.injEq,Prod.mk.injEq] at endCall
  obtain ⟨er,ew,eg⟩ := endCall
  subst r' w' g'
  simp only [direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases r
  case Err err =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact .granted ax here paid rfl
  case Ok v =>
  obtain ⟨ms1,id0⟩ := v
  have solved := (post_spec (solve_core true fits precision hZ hInG
    hW (fun _ => hk) hp hg hs)).out direct
  obtain ⟨ks,get,keys⟩ := Solution.entry_set solved
  have cells := ((solve_size true E fits precision hW hp hg hs hm he).out direct).2 _ rfl
  dsimp only at cells
  simp only [bind_ok,vec_index_ok get]
  refine WorldEnded.after_writes ax pass ?_
  refine spec_bind (b.machine_output (heap := g) keys (by omega) here paid) ?_
  rintro ⟨out,next⟩ ⟨ys,fit,answer⟩
  dsimp only at answer
  simp only [uncurry,spec_ok]
  rcases answer with ⟨ready,grants,call⟩ | ⟨reason,rfl,stop,_⟩
  · exact .granted fit ready grants (by simp only [call,uncurry,bind_ok])
  · exact .stopped paid fit stop rfl

end Lemma.Ir.Execution
