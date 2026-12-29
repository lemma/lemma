module
public import Proofs.Query.CompareChecked
public import Proofs.Query.WorldEnsure
public import Proofs.Query.SizeBase

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure
open WorldId WorldStorage plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry place flag record row : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World}
    {W : eval.query.world.World} {ps : List Place} {h : heap.Heap}
    {π : Place} {i : Usize}

def computeCall (b : RoundBuffer M) (W : eval.query.world.World) (h : heap.Heap)
    (i : Usize) (state : M) :=
      eval.query.world.World.try_compute b.ProjectionBufferInst
        b.astepSupplyBufferInst
        b.steps_listsMapBufferInst
        b.plantypingSlotSelfReachedInst
        b.plantypingSlotSelfPairUsizeOptionPlaceInst
        b.plantypingSlotSelfWayInst
        b.plantypingSlotSelfWalkInst
        b.pathsPathBufferInst
        b.stacksVisitBufferInst
        b.plantypingSlotSelfKnownPathInst
        b.plantypingSlotSelfFoundInst
        b.planpremisesTableBufferSelfPlaceInst
        b.contextDimensionBufferInst
        b.plantypingSlotSelfUsizeInst
        b.contextSearchBufferInst
        b.plantypingSlotSelfTupleUsizeUsizeUsizeInst
        b.plantypingSlotSelfRepInst W h i state

/-- The round publishes a record only after comparison and the append to
    the list of made places have both succeeded. -/
theorem RecordHost.advance (b : RecordHost host m live word entry place flag record row)
    (layout : RecordLayout m place flag record row bound)
    (stage : Stage c w) (fits : c.Fits) (precision : c.δ = δRust) (again : Again w)
    (inv : WorldCore nodes c w W h ps) (wf : WfHeap nodes h)
    (wanted : W.wanted.val = []) (made : W.made.val.length ≤ ps.length)
    (atKey : ps[i.val]? = some π) (good : Late.GoodP w c.ann π)
    (pending : W.finished.val[i.val]? = some false)
    (asked : ∀ v : alloc.vec.Vec outcome.Place, W.asked.val[i.val]? = some v →
      v.val.Nodup ∧ ∀ p ∈ v.val, Finished nodes W h ps p)
    {state : M} {prior : List Event} (paid : Passed m prior)
    (budget : ∀ r t g, directCompute W h i = ok (.Ok r,t,g) → 2 * Lemma.Size.held t g + 1 ≤ bound)
    (compute : computeCall (RoundBuffer.Blanket host) W h i state ⦃ r =>
      WorldEnded m live prior Halt.Stop (directCompute W h i) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄) :
    W.advance (RoundBuffer.Blanket host) h i state ⦃ r =>
      ReadEnded m live prior (W.advance Lemma_irEvalQueryWorldRoundBuffer h i ()) r ⦄ := by
  unfold ReadEnded eval.query.world.World.advance
  simp only [vec_index_ok pending,bind_ok,Bool.false_eq_true,↓reduceIte]
  refine spec_bind compute ?_
  rintro ⟨r,t,g,s⟩ ⟨xs,ax,ans⟩
  dsimp only at ans ⊢
  rcases ans with ⟨live1,pass1,run⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  rw [try_compute_eq,run,bind_ok]
  cases r with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,from_halt,spec_ok]
    exact .granted ax live1 pass1 rfl
  | Ok rc =>
  have computed := compute_spec stage fits precision inv wf wanted asked atKey good
  rw [run,spec_ok] at computed
  obtain ⟨R,E,ps1,n,move,know,⟨full,res,exactFull⟩,_⟩ := computed
  dsimp only at move know res exactFull
  have rec1 : w.cut → ExactRec nodes g ps1 t.ways w π rc := fun hc => res.accepting hc ▸ exactFull
  have first := QueryWays.pre_get move.step.places atKey
  obtain ⟨p,_,hp,-⟩ := spec_imp_exists (placeTable_place_spec know.core.table first)
  have length : t.table.places.val.length = ps1.length := know.core.table.1.length_eq
  have cap := budget rc t g run
  unfold Lemma.Size.held at cap
  simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,Std.bind_assoc]
  refine WorldEnded.after_writes ax paid ?_
  refine spec_bind (b.compare_checked layout stage ⟨know,first,good,hp⟩
    (fun hc => again hc π) rec1 (by omega) (by omega) live1 pass1) ?_
  rintro ⟨result,out,u⟩ ⟨ys,ay,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨live2,pass2,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped pass1 ay stop rfl
  have call := restore_pair (t.compare Lemma_irEvalQueryWorldRoundBuffer g i rc ())
  rw [same,bind_ok] at call
  change t.compare Lemma_irEvalQueryWorldRoundBuffer g i rc () = ok (result,out,()) at call
  simp only [call,uncurry,bind_ok]
  cases result with
  | Err err =>
    simp only [from_halt,uncurry,bind_ok,spec_ok]
    exact .granted ay live2 pass2 rfl
  | Ok z =>
  have compared := compare_spec stage ⟨know,first,good,hp⟩ (fun hc => again hc π) rec1
  rw [call,spec_ok] at compared
  obtain ⟨ps2,n2,move2,know2,-⟩ := compared
  dsimp only at move2 know2
  have step := (move.trans move2).step
  have current : WorldCore nodes c w out g ps2 := { know2.core with }
  have short : out.made.val.length < bound := by
    have eq : out.made = W.made := step.made
    have := move.step.len
    rw [eq]
    omega
  have space : bound * word.val < 2 ^ (m.bits - 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_succ bound) (b.merge.wordSize.trans (by decide))) layout.cells
  obtain ⟨zs,az,last,⟨dst,write,push,ready,pass⟩ | ⟨reason,write,stop⟩⟩ :=
    SlotsAt.write_bounded b.merge.ids b.width live2 pass2 i short layout.room space
  all_goals
    simp only [write,uncurry,bind_ok,
      query.astep.lists.allocated]
    refine WorldEnded.after_writes ay pass1 ?_
  case inr =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .stopped pass2 az stop rfl
  have key := QueryWays.pre_get step.places atKey
  have index := (List.getElem?_eq_some_iff.mp key).1
  obtain ⟨pt,setRec,-⟩ := spec_imp_exists (placeTable_set_spec current.table index rc)
  have len := current.finishedLen
  have alen := current.askedLen
  have fin := vec_index_mut_ok (List.getElem?_eq_getElem (show i.val < out.finished.val.length by omega))
  have ask := vec_index_mut_ok (List.getElem?_eq_getElem (show i.val < out.asked.val.length by omega))
  simp only [Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok,
    setRec,fin,ask,spec_ok]
  exact .granted az ready pass rfl

end Lemma.Ir.Execution
