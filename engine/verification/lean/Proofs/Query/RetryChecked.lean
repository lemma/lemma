module
public import Proofs.Query.RetryAccess

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs
open Lemma.plan.occurrences.Direct.Insts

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

/-- The caller keeps the whole reservation prefix on success or suspension.
    A denied request has a first refusal in the newly executed suffix. -/
def RetryResult (pi : outcome.Place) (known : paths.Followed)
    (m : Ir.Execution.Machine) (live : M → List Event → Prop) (prior : List Event)
    (nodes : List ir.program.Node) (c : Ctx) (w : Late.World) (R E : Place → ARec)
    (id : Usize) (π : Place) (wd : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (r : core.result.Result AResult query.table.Halt × eval.query.world.World × eval.heap.Heap × M) :
    Prop :=
  (ScanActive m live prior r.2.2.2 ∧
    WorldStorage.runStep wd heap id pi known = ok (r.1,r.2.1,r.2.2.1) ∧
    WorldEnsure.Post nodes c w R E id.val π wd heap ps
    r.1 r.2.1 r.2.2.1 (fun t _ => RunOk nodes w π r.2.2.1 t)) ∨
  ∃ writes reason, Addressable m.bits writes ∧ r.1 = .Err (.Stop reason) ∧
    GrowthStop m (prior ++ writes) reason ∧ reason = .Refused ∧
    ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
      m.grants (prior ++ before) bytes = false

private theorem refused {reason : storage.Stop} {out : eval.query.world.World} {h : eval.heap.Heap}
    (paid : Passed m prior) (denied : ScanDenied m prior () reason) :
    RetryResult pi known m live prior nodes c w R E id π wd heap ps (.Err (.Stop reason),out,h,state) := by
  obtain ⟨xs,ax,stop⟩ := denied
  exact .inr ⟨xs,reason,ax,rfl,stop,stop.denied paid ax⟩

set_option maxHeartbeats 1000000 in
theorem checked_world_astep (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (A : At nodes c w R E id.val π pi wd heap ps) (fit : WorldEnsure.Fit heap 0)
    (hcut : ∀ e l ds ty, π.expr = .project e l ds ty → ¬ w.CutAt π.frame e)
    (hk : KnownOk nodes heap w π known)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K)
    (hm : Late.MadeP w c.ann S π) (made : MadeAll w c.ann S wd ps)
    (buffers : RetryHost host m live word entry place flag record row stride)
    (layout : RetryLayout m place flag record row stride wd ps R P bound)
    (fresh : FreshHost outcome.Place host m live b.strict.place)
    (limits : ∀ {t h qs rr gv}, RetryPrefix nodes c w R E id π pi wd heap ps known P t h rr →
      Move nodes c w id.val wd heap ps t h qs 0 →
      At nodes c w R E id.val π pi t h qs → WorldEnsure.Fit h 0 →
      ReadRepsRep nodes h rr gv R → gv.length ≤ ps.length → rr.followed = known →
      StepAt w w₀ c.ann S t.ctx rr h gv R pi π N W L K →
      DispatchLayout a b w t.ctx rr h gv R (alloc.vec.Vec.new outcome.Place) N L U)
    (here : live state prior) (paid : Passed m prior) :
    try_astep (RunBuffer.Blanket host) wd heap id pi known state ⦃
      RetryResult pi known m live prior nodes c w R E id π wd heap ps ⦄ := by
  have access := checked_turn_access hS hrep hδ A hcut hk hs B hm made buffers layout fresh limits prior
  have hidl : id.val < wd.asked.val.length := by
    rw [A.known.core.askedLen]; exact (List.getElem?_eq_some_iff.mp A.at_).1
  obtain ⟨v,hv⟩ : ∃ v, wd.asked.val[id.val]? = some v := ⟨_,List.getElem?_eq_getElem hidl⟩
  obtain ⟨nd,done⟩ := A.known.asked v hv
  obtain ⟨gv,reps,-⟩ := exists_reps (A.known.core.asked id.val v hv)
  have nodup := reps_nodup A.exprs A.known.wf reps nd
  have len := made_length hs B nodup (fun ρ mem => by
    obtain ⟨p,hp,rep⟩ := mem_of_rep reps mem
    exact made.of (done p hp) rep)
  obtain ⟨xs,bill,s1,init⟩ := buffers.records.merge.empty_reads
    (bound := bound) buffers.records.width known here paid
  have ax := bill.layout layout.arrays.cells layout.arrays.start
  unfold try_astep
  simp only [RunBuffer.Blanket.start_reads]
  rcases init with ⟨rr,call,active,pass,direct⟩ | ⟨reason,call,stop⟩
  case inr =>
    simp only [call,uncurry,bind_ok,lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
      from_halt,spec_ok]
    exact refused paid ⟨xs,ax,stop⟩
  have hrr := with_followed_spec nodes heap R known
  unfold ReadReps.with_followed at hrr
  rw [direct,bind_ok] at hrr
  simp only [uncurry,plan.types.copied,spec_ok] at hrr
  simp only [call,uncurry,bind_ok,lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
    vec_index_ok hv]
  obtain ⟨asked,copy,same⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec
    outcome.Place.Insts.CoreCloneClone (alloc.vec.Vec.deref v) (fun _ _ => rfl))
  have eq : asked.deref.val = v.val := by
    rw [deref_val]
    have e : asked.slice.val = v.val := by simpa [alloc.vec.Vec.deref] using (congrArg Slice.val same).symm
    exact e
  have room := layout.room
  rcases access.snapshot _ ⟨xs,ax,active,pass⟩ copy (by rw [deref_val,reps.length_eq]; omega)
    with ⟨s2,snap,alive⟩ | ⟨reason,last,snap,stop⟩
  case inr =>
    dsimp only [RunBuffer.Blanket] at snap
    simp only [snap,uncurry,bind_ok,from_halt,spec_ok]
    exact refused paid stop
  dsimp only [RunBuffer.Blanket] at snap
  simp only [snap,uncurry,bind_ok]
  refine spec_bind (access.give alive A.refl A.known.toOpen (xs := asked.deref) (rs := gv)
    (by rw [eq]; exact reps) hrr.1 (by simpa using nodup)
    (by rw [eq,reps.length_eq]; have := layout.arrays.room; simp; omega)
    (by simp; omega) (by omega)) ?_
  rintro ⟨r,t,rs,s3⟩ (⟨a3,give⟩ | ⟨reason,rfl,stop⟩)
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact refused paid stop
  have result := give_first_spec A fit hv eq hrr.1
  dsimp only at a3 give
  rw [give,spec_ok] at result
  simp only [hrr.2] at result
  cases r with
  | Err err =>
    cases err with
    | Need => exact result.elim
    | Stop =>
      simp only [uncurry,bind_ok,from_halt,spec_ok]
      refine .inl ⟨a3,?_,result⟩
      simp only [WorldStorage.runStep,try_astep,Lemma_irEvalQueryWorldRunBuffer.start_reads,
        ReadReps.with_followed,direct,uncurry,plan.types.copied,bind_ok,lists.allocated,
        core.result.Result.Insts.CoreOpsTry.branch,vec_index_ok hv,
        Lemma_irEvalQueryWorldRunBuffer.snapshot,copy,give,from_halt]
  | Ok missing =>
    obtain ⟨empty,run⟩ := result
    have noMiss : alloc.vec.Vec.is_empty missing = ok true := by simp [alloc.vec.Vec.is_empty,empty]
    simp only [uncurry,bind_ok,noMiss,↓reduceIte]
    refine spec_mono (run_astep_using hS A hcut access a3 run
      (.start (requests := asked.deref) (by rw [eq,reps.length_eq]; exact len) give run)
      (fun reached before step after less => .advance reached before step after less)) ?_
    rintro ⟨result,out,h,last⟩ (success | ⟨reason,rfl,stop⟩)
    · refine .inl ⟨success.1,?_,success.2.2⟩
      have replay := success.2.1
      dsimp only at replay
      simp only [WorldStorage.runStep,try_astep,Lemma_irEvalQueryWorldRunBuffer.start_reads,
        ReadReps.with_followed,direct,uncurry,plan.types.copied,bind_ok,lists.allocated,
        core.result.Result.Insts.CoreOpsTry.branch,vec_index_ok hv,
        Lemma_irEvalQueryWorldRunBuffer.snapshot,copy,give,noMiss,↓reduceIte,run_astep,replay]
    · exact refused paid stop

end Lemma.Size
