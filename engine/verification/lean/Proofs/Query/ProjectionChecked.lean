module
public import Proofs.Query.ProjectionAccess

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world WorldStorage QueryTable WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record Lemma.Link.Lists eval.query.astep

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record slot : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {pi : outcome.Place} {π : Place}
    {R E : Place → ARec} {id : Usize}

/-- The caller keeps all events up to the returned state. In the refusal
    case the first failed reservation belongs to this call. -/
def RuleStepResult (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (nodes : List ir.program.Node) (c : Ctx) (w : Late.World) (R E : Place → ARec)
    (id : Usize) (π : Place) (wd : eval.query.world.World) (h : eval.heap.Heap) (ps : List Place)
    (agree : core.result.Result AResult Halt → eval.query.world.World → eval.heap.Heap → Prop)
    (r : core.result.Result AResult Halt × eval.query.world.World × eval.heap.Heap × M) : Prop :=
  (ScanActive m live prior r.2.2.2 ∧ agree r.1 r.2.1 r.2.2.1 ∧ WorldEnsure.Post nodes c w R E id.val π wd h ps
    r.1 r.2.1 r.2.2.1 (fun t _ => ∃ C sr, RepRep nodes r.2.2.1 t.rep C ∧
      List.Forall₂ (PlaceRep nodes r.2.2.1) t.reads.val sr ∧ StepHyp w π C sr)) ∨
  ∃ writes reason, Addressable m.bits writes ∧ r.1 = .Err (.Stop reason) ∧
    GrowthStop m (prior ++ writes) reason ∧ reason = .Refused ∧
    ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
      m.grants (prior ++ before) bytes = false

theorem RuleStepResult.refusal {reason : storage.Stop} {out : eval.query.world.World}
    {agree : core.result.Result AResult Halt → eval.query.world.World → eval.heap.Heap → Prop}
    {h : eval.heap.Heap} (paid : Passed m prior) (denied : ScanDenied m prior () reason) :
    RuleStepResult m live prior nodes c w R E id π W heap ps agree (.Err (.Stop reason),out,h,state) := by
  obtain ⟨xs,ax,stop⟩ := denied
  exact .inr ⟨xs,reason,ax,rfl,stop,stop.denied paid ax⟩

theorem RecordHost.checked_late_project (b : RecordHost host m live word entry place flag record slot)
    (runtime : StrictHost host m live) (hS : Stage c w)
    (A : WorldEnsure.At nodes c w R E id.val π pi W heap ps)
    (hfit : WorldEnsure.Fit heap 0) {op : outcome.Place} {l : Usize} {orep : Rep}
    (hop : LateOp nodes heap w R π op l orep)
    (layout : ProjectionLayout m place flag record slot w c π W heap ps R E bound)
    {C : Size.Caps} {ctx : eval.context.Ctx} (held : Size.Held C ctx W heap)
    (here : live state prior) (paid : Passed m prior) :
    W.late_project (ProjectionBuffer.Blanket host) heap op l orep state ⦃
      RuleStepResult m live prior nodes c w R E id π W heap ps
        (fun out t g => W.late_project projection heap op l orep () = ok (out,t,g,())) ⦄ := by
  have room := layout.arrays.room
  have size := layout.room
  unfold Size.held at size
  obtain ⟨⟨row,h1⟩,call,grow,path⟩ := spec_imp_exists (row_path_spec A (hfit.mono (by omega)))
  dsimp only at grow path
  have pathCall := call
  unfold row_path cells.path_push at call
  obtain ⟨xs,bill,s1,ans⟩ := runtime.collect.single (length := 0)
    (d := .PathPush 0#usize (.Position 0#usize)) b.width here paid trivial
    (by omega) (show heap.cells.val.length ≤ bound by omega) call
  have cx := bill.layout layout.arrays.cells layout.items
  conv => arg 1; unfold eval.query.world.World.late_project
  rcases ans with ⟨save,active,pass⟩ | ⟨reason,save,stop⟩
  case inr =>
    simp only [ProjectionBuffer.Blanket.possible_row,eval.heap.Heap.try_path_push,save,
      lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,from_halt,spec_ok]
    exact .refusal paid ⟨xs,cx,stop⟩
  simp only [ProjectionBuffer.Blanket.possible_row,eval.heap.Heap.try_path_push,save,
    lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok]
  obtain ⟨ys,bill2,s2,init⟩ := b.merge.start_parts (bound := bound) b.width active pass
  have cy := bill2.layout layout.arrays.cells layout.arrays.start
  rcases init with ⟨p,parts,live2,pass2,direct⟩ | ⟨reason,parts,stop⟩
  case inr =>
    simp only [parts,uncurry,bind_ok,from_halt,spec_ok]
    exact .refusal paid (ScanDenied.extend cx ⟨ys,cy,stop⟩)
  obtain ⟨p0,empty,hparts⟩ := spec_imp_exists (parts_empty_spec nodes h1)
  simp only [direct_empty_parts,empty,bind_ok,ok.injEq,Prod.mk.injEq,
    core.result.Result.Ok.injEq] at direct
  obtain ⟨rfl,-⟩ := direct
  obtain ⟨zs,cz,s3,first⟩ := SlotsAt.write_bounded b.places b.width live2 pass2
    (v := alloc.vec.Vec.new outcome.Place) op (by rw [alloc.vec.Vec.new]; simp; omega)
    layout.arrays.room layout.arrays.places
  rcases first with ⟨v,push,put,live3,pass3⟩ | ⟨reason,push,stop⟩
  case inr =>
    simp only [parts,push,uncurry,bind_ok,from_halt,spec_ok]
    exact .refusal paid (ScanDenied.extend cx (ScanDenied.extend cy ⟨zs,cz,stop⟩))
  obtain ⟨_,_,_,_,_,_,_,_,rep,_⟩ := show LateOp nodes heap w R π op l orep from hop
  obtain ⟨js,hjs,-⟩ := QuerySearch.borrowed_instances rep
  simp only [parts,push,uncurry,bind_ok,hjs]
  have hv := (Size.Aeneas_Std_alloc_vec_Vec_push (alloc.vec.Vec.new outcome.Place) op).out put
  rw [alloc.vec.Vec.new] at hv
  have start : ProjectionReady m live prior C ctx (Size.held W heap) W h1 0 s3 :=
    ⟨ScanActive.extend cx (ScanActive.extend cy ⟨zs,cz,live3,pass3⟩),
      held.mono grow.1.1,by unfold Size.held; have := grow.2.2.1; omega⟩
  refine spec_mono (late_loop_using (b.projection_access runtime hS A layout C ctx prior)
    hS A hfit hop grow path hparts hv hjs start) ?_
  rintro r (good | ⟨reason,eq,denied⟩)
  · obtain ⟨active,replay,post⟩ := good
    exact .inl ⟨active,by rw [project_eq,pathCall,bind_ok]; simp only [empty,put,hjs,bind_ok,uncurry]; exact replay,post⟩
  · obtain ⟨ws,cw,stop⟩ := denied
    exact .inr ⟨ws,reason,cw,eq,stop,stop.denied paid cw⟩

end Lemma.Ir.Execution
