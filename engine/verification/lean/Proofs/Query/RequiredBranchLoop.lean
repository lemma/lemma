module
public import Proofs.Query.RequiredBranch
public import Proofs.Query.Post

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table QueryTable RequiredLoop
open query.machine plan.occurrences.Direct.Insts WorldStorage

variable {M : Type}

def branchLoop (buf : RequiredBuffer M) (ms : Requireds) (W : eval.query.world.World)
    (frame : Usize) (bs : Slice ir.program.Branch) (s : M) (acc : KeySet)
    (need : Option Halt) (j : Usize) :
    Result (core.result.Result KeySet Halt × Requireds × eval.query.world.World × M) := do
  let (t,p,a,tab,r,k,pt,v,v1,v2,b,is,v3,v4,v5,i,i1,ns,p1,np,m,w,pi,v6,kt,v7,last,keys,missing) ←
    Requireds.try_choose_set_loop buf ms
      W.ctx.program W.ctx.annotations W.ctx.tables W.ctx.request W.kind W.table W.finished W.waiting
      W.prev W.changed W.later W.made W.asked W.wanted W.runs W.gives W.stack W.paths W.named
      W.met W.ways W.walk_index W.walks W.globals W.global_sets frame bs s acc need j
  let out : eval.query.world.World :=
    { ctx := { program := p, annotations := a, tables := tab, request := r }, kind := k, table := pt,
      finished := v, waiting := v1, prev := v2, changed := b, later := is, made := v3, asked := v4,
      wanted := v5, runs := i, gives := i1, stack := ns, paths := p1, named := np, met := m,
      ways := w, walk_index := pi, walks := v6, globals := kt, global_sets := v7 }
  match missing with
  | none => ok (.Ok keys,t,out,last)
  | some x => ok (.Err x,t,out,last)

variable {buf : RequiredBuffer M} {ms : Requireds} {W : eval.query.world.World}
    {frame : Usize} {bs : Slice ir.program.Branch} {s : M} {acc : KeySet} {j : Usize}

theorem branchLoop_end (outside : ¬ j < Slice.len bs) :
    branchLoop buf ms W frame bs s acc none j = ok (.Ok acc,ms,W,s) := by
  unfold branchLoop Requireds.try_choose_set_loop
  rw [loop.eq_1]
  simp only [Requireds.try_choose_set_loop.body,core.option.Option.is_none,Option.isNone_none,
    outside,↓reduceIte,uncurry,bind_ok]

theorem branchLoop_needed (x : Halt) :
    branchLoop buf ms W frame bs s acc (some x) j = ok (.Err x,ms,W,s) := by
  unfold branchLoop Requireds.try_choose_set_loop
  rw [loop.eq_1]
  simp only [Requireds.try_choose_set_loop.body,core.option.Option.is_none,Option.isNone_some,
    Bool.false_eq_true,↓reduceIte,uncurry,bind_ok]

set_option maxHeartbeats 800000 in
theorem branchLoop_step (lt : j < Slice.len bs) {br : ir.program.Branch} (atJ : bs.val[j.val]? = some br)
    {k : Usize} (inc : j + 1#usize = ok k) :
    branchLoop buf ms W frame bs s acc none j = (do
      let (r,t,w,next) ← ms.try_branch_set buf W frame br acc s
      match r with
      | .Err x => ok (.Err x,t,w,next)
      | .Ok ks => branchLoop buf t w frame bs next ks none k) := by
  unfold branchLoop Requireds.try_choose_set_loop
  rw [loop.eq_1]
  simp only [Requireds.try_choose_set_loop.body,core.option.Option.is_none,Option.isNone_none,
    lt,↓reduceIte,slice_index_ok atJ,uncurry,bind_ok,Std.bind_assoc]
  congr 1
  funext ⟨r,t,w,next⟩
  cases r
  case Err x =>
    simp only [uncurry,inc,bind_ok]
    rw [loop.eq_1]
    simp only [Option.isNone_some,Bool.false_eq_true,↓reduceIte,uncurry,bind_ok]
  simp only [uncurry,inc,bind_ok]

open Lemma.Size

theorem branch_same (br : ir.program.Branch) :
    Post (ms.try_branch_set buf W frame br acc s) (fun r => r.2.2.1 = W) := by
  unfold Requireds.try_branch_set
  refine post_bind (post_true _) ?_
  rintro ⟨r,t,next⟩ _
  cases r
  case Err x => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WorldEnsure.from_halt,post_ok]
  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  refine post_bind (post_true _) ?_
  rintro ⟨r,u,last⟩ _
  cases r
  case Err x => simp only [uncurry,bind_ok,WorldEnsure.from_halt,post_ok]
  simp only [uncurry,bind_ok]
  refine post_bind (post_true _) fun ⟨_,_⟩ _ => post_bind (post_true _) fun _ _ => ?_
  refine post_bind (post_true _) fun cf _ => ?_
  cases cf
  · exact post_bind (post_true _) fun ⟨_,_⟩ _ => post_bind (post_true _) fun _ _ => post_ok.mpr rfl
  · exact post_bind (post_true _) fun _ _ => post_ok.mpr rfl

end Lemma.Ir.Execution
