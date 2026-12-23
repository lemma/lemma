module
public import Proofs.Query.ProjectionChecked
public import Proofs.Query.RetryChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Link.QuerySearch Lemma.Ir Lemma.Ir.AbsStep Lemma.Machine
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Execution
open Lemma.Link.QueryTable Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.eval eval.query.astep Lemma.Link.PlanRoom Lemma.Link.HeapSpec
open Lemma.Link.WorldEnsure Lemma.Ir.RecordJoin eval.query.world

variable {M : Type} {host : storage.Storage M} {m : Lemma.Ir.Execution.Machine}
    {live : M → List Event → Prop} {state : M} {prior : List Event}
    {word place dense witness entry flag record row stride : Usize}
    {w : Late.World} {w₀ : Ir.World} {S : Start} {P I N W L K U bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec} {id : Usize} {π : Place}
    {pi : outcome.Place} {wd : eval.query.world.World} {heap : heap.Heap} {ps : List Place}
    {known : paths.Followed}

variable {a : ListHost host m live word place dense witness}
    {b : DispatchHost host m live word place dense witness entry π}

/-- The preliminary read adds at most one place. The ordinary retry
    allowance and the late projection allowance use that same prefix. -/
structure RuleLayout (m : Ir.Execution.Machine) (place flag record row stride : Usize)
    (w : Late.World) (c : Ctx) (π : Place) (wd : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (R E : Place → ARec) (P bound : Nat) : Prop where
  arrays : RecordLayout m place flag record row bound
  items : 65536 * 8 < 2 ^ (m.bits - 1)
  bytes : bound * stride.val < 2 ^ (m.bits - 1)
  ordinary : held wd heap + 1 + P ≤ bound
  projection : w.cut → 6 * (held wd heap + 2 + 2 * heap.cells.val.length) ≤ bound
  copies : ReadBudget wd ps R bound
  previous : w.cut → LateBudget wd E (Near w c.ann π) bound

/-- Both branches continue the host returned by the operand read. The
    current round can suspend, including after a successful frame write. -/
theorem checked_step_of (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (A : At nodes c w R E id.val π pi wd heap ps) (fit : WorldEnsure.Fit heap 0)
    (hk : KnownOk nodes heap w π known)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K)
    (hm : Late.MadeP w c.ann S π) (made : MadeAll w c.ann S wd ps)
    (buffers : RetryHost host m live word entry place flag record row stride)
    (layout : RuleLayout m place flag record row stride w c π wd heap ps R E P bound)
    {C : Caps} {ctx : eval.context.Ctx} (hw : Held C ctx wd heap)
    (fresh : FreshHost outcome.Place host m live b.strict.place)
    (limits : ∀ {src init i t h qs rr gv n}, Move nodes c w id.val wd heap ps src heap init i →
      At nodes c w R E id.val π pi src heap init →
      WorldStorage.directOperand wd pi = ok (.Ok none,src) →
      RetryPrefix nodes c w R E id π pi src heap init known P t h rr →
      Move nodes c w id.val wd heap ps t h qs n →
      At nodes c w R E id.val π pi t h qs → WorldEnsure.Fit h 0 →
      ReadRepsRep nodes h rr gv R → gv.length ≤ held wd heap + 1 → rr.followed = known →
      StepAt w w₀ c.ann S t.ctx rr h gv R pi π N W L K →
      DispatchLayout a b w t.ctx rr h gv R (alloc.vec.Vec.new outcome.Place) N L U)
    (here : live state prior) (paid : Passed m prior) :
    try_step_of (ProjectionBuffer.Blanket host) wd heap id pi known state ⦃
      RuleStepResult m live prior nodes c w R E id π wd heap ps (fun out dst h =>
        WorldStorage.directStep wd heap id pi known = ok (out,dst,h)) ⦄ := by
  have room := layout.ordinary
  have len : wd.table.places.val.length = ps.length := A.known.core.table.1.length_eq
  have few : ps.length < bound := by unfold held at room; omega
  unfold try_step_of
  refine spec_bind (buffers.records.checked_late_operand here paid A few layout.arrays
    layout.copies) ?_
  rintro ⟨result,t,mid⟩ ⟨xs,cx,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,uncurry,spec_ok]
    exact .refusal paid ⟨xs,cx,stop⟩
  have spec := late_operand_spec hS A
  rw [same,spec_ok] at spec
  have size := (Link_WorldStorage_directOperand hw pi).out same
  obtain ⟨⟨-,growth⟩,-⟩ := size
  have cost : held t heap ≤ held wd heap + 1 := growth.size
  cases result with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,uncurry,spec_ok]
    exact .inl ⟨⟨xs,cx,active,pass⟩,(by rw [WorldStorage.step_eq,same,bind_ok]; rfl),spec.err⟩
  | Ok selected =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,uncurry]
  obtain ⟨qs,n,move,know,selectedSpec⟩ := spec
  dsimp only at move know selectedSpec
  have atNext := A.next move know
  have lengths : qs.length ≤ held wd heap + 1 := by
    have length : t.table.places.val.length = qs.length := know.core.table.1.length_eq
    unfold held at *
    omega
  have copies := layout.copies.move A.known.core move
  suffices post : (match selected with
        | none => try_astep (RunBuffer.Blanket host) t heap id pi known mid
        | some arg => t.late_project (ProjectionBuffer.Blanket host) heap arg.1 arg.2.1 arg.2.2 mid) ⦃
        RuleStepResult m live (prior ++ xs) nodes c w R E id π t heap qs (fun out dst h =>
        WorldStorage.directStep wd heap id pi known = ok (out,dst,h)) ⦄ by
    refine spec_mono post ?_
    rintro r (⟨ready,route,hpost⟩ | ⟨ys,reason,cy,eq,stop,-⟩)
    · exact .inl ⟨ScanActive.extend cx ready,route,hpost.after move⟩
    · rw [List.append_assoc] at stop
      have bill := cx.append cy
      exact .inr ⟨_,reason,bill,eq,stop,stop.denied paid bill⟩
  cases selected with
  | none =>
    have cut : ∀ e l ds ty, π.expr = .project e l ds ty → ¬ w.CutAt π.frame e := by
      intro e l ds ty he hc
      obtain ⟨h1,h2⟩ := selectedSpec hc.1 e l ds ty he
      refine not_cutAt_of_not_top hS.fam (fun hp => ?_) hc
      rw [(Lemma.Ir.AbsStep.rep_isTop h2).mpr hp] at h1
      cases h1
    have next : RetryLayout m place flag record row stride t qs R P bound :=
      ⟨layout.arrays,layout.bytes,copies,by omega⟩
    obtain ⟨⟨out,dst,g,finish⟩,call,result⟩ := spec_imp_exists (checked_world_astep (a := a) (b := b) (U := U)
      hS hrep hδ atNext fit cut hk hs B hm (made.move A.known.core move) buffers next fresh
      (fun reached mv atT cap reps le => limits move atNext same reached (move.trans mv) atT cap reps (le.trans lengths))
      active pass)
    simp only [call,spec_ok]
    rcases result with ⟨ready,replay,hpost⟩ | stop
    · exact .inl ⟨ready,(by rw [WorldStorage.step_eq,same,bind_ok]; exact replay),
        hpost.mono fun _ _ ⟨D,sr,hr,hrd,_,hyp⟩ => ⟨D,sr,hr,hrd,hyp⟩⟩
    · exact .inr stop
  | some triple =>
    obtain ⟨op,l,rep⟩ := triple
    have cut := selectedSpec.1
    have next : ProjectionLayout m place flag record row w c π t heap qs R E bound :=
      ⟨layout.arrays,layout.items,by have := layout.projection cut; omega,
        copies,(layout.previous cut).move move⟩
    refine spec_mono (buffers.records.checked_late_project b.strict hS atNext fit selectedSpec
      next growth.caps active pass) ?_
    rintro r (⟨ready,replay,post⟩ | stop)
    · refine .inl ⟨ready,?_,post⟩
      simp only [WorldStorage.step_eq,same,bind_ok,replay,uncurry]
    · exact .inr stop


theorem rule_route_ended
    {r} (answer : RuleStepResult m live prior nodes c w R E id π wd heap ps
      (fun out dst h =>
        WorldStorage.directStep wd heap id pi known = ok (out,dst,h)) r) :
    WorldEnded m live prior eval.query.table.Halt.Stop (WorldStorage.directStep wd heap id pi known)
      (r.1,(r.2.1,r.2.2.1),r.2.2.2) := by
  rcases answer with ⟨⟨ys,space,here,paid⟩,route,-⟩ | ⟨ys,reason,space,eq,stop,proof⟩
  · exact .granted space here paid route
  · exact ⟨ys,space,.inr ⟨reason,eq,stop,proof⟩⟩

end Lemma.Size
