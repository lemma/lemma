module
public import Proofs.Query.WideRefineChecked
public import Proofs.Query.WideBudget
public import Proofs.Query.QueryTraversal

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family Lemma.Size

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize}
    {bound : Nat} {nodes : List ir.program.Node} {c : Ctx}
    {π : Place} {pi : eval.outcome.Place}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {C : Caps} {ctx : context.Ctx} {S : Start} {P fee : Nat} {rt : Rate}

open WorldStorage

variable {mach : query.machine.Machine} {i : Usize}
open plan.occurrences.Direct.Insts
open CloseLoop
open AbsStep

variable {stride : Usize} {U : Nat}

open QueryContract QueryGraph

set_option maxHeartbeats 2300000 in
theorem ClosureHost.pipeline
    (b : ClosureHost host m live word entry place flag record row stride bound)
    (out : OutputStorage host m live bound)
    {way dense keySize : Usize} (slots : SlotsAt query.ways.Way host m live way)
    (wayBytes : way.val < 2 ^ (m.bits - 1)) (entries : FreshHost outcome.Entry host m live dense)
    (keys : SlotsAt query.machine.KeySet host m live keySize)
    (bytes : bound * keySize.val < 2 ^ (m.bits - 1))
    (fresh : FreshHost eval.outcome.Place host m live place)
    {e : Entry} {es : List Entry} {memo : outcome.Memo} {index : Usize}
    (found : outcome.Memo.index_of memo pi = ok (some index))
    (atTarget : (es.map Entry.place)[index.val]? = some e.place)
    (hin : QueryInputs ctx heap c memo es pi e.place)
    (nodesEq : nodes = ctx.program.exprs.nodes.val)
    (memoSize : es.length ≤ bound) (edges : Conditions.edgeLimit c.prog P ≤ bound)
    (check : eval.run_room ctx = ok (.Ok ()))
    (init : query.world.World.new ctx .Widening = ok W)
    (hU : UnitsCap ctx U) (V : WideEnv C ctx nodes c S P rt fee)
    (calls : VisitCalls host m live C ctx nodes c S P rt bound)
    (globals : ClosureGlobals host m live C ctx nodes c S P rt fee U bound)
    {cells : Nat}
    (start : QueryStage C ctx nodes c S P rt fee U cells pi e.place W heap [])
    (total : TotalLaw c es) (root : e ∈ es) (hm : Late.MadeP (wide c) c.ann S e.place)
    (ready : WideReady C ctx nodes c S P)
    (parts : NodesWithin nodes c.prog needLen bound)
    (room : cells + pendingCost c e.place P C.insts + closeAdds P ≤ stepRoom)
    (space : 18 * (cells + pendingCost c e.place P C.insts + closeAdds P +
      unitAdds C (walkAdds C U) + 1) + 1 ≤ bound)
    (graphs : OutputRoom host m live bound ctx c
      (cells + pendingCost c e.place P C.insts + closeAdds P) P)
    (active : live state prior) (paid : Passed m prior) :
    eval.query.try_query host ctx heap memo pi state ⦃ r =>
      WorldEnded m live prior id (eval.query ctx heap memo pi) r ⦄ := by
  subst nodes
  obtain ⟨⟨a,t⟩,make,xs,fit,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ := spec_imp_exists
    (b.records.first_world b.layout slots wayBytes entries ctx .Widening
      (fun h => by cases h) active paid)
  all_goals
    unfold eval.query.try_query eval.query
    simp only [found,check,bind_ok,init,make,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch]
  case inr =>
    change a = .Err reason at eq
    subst a
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact .stopped paid fit stop rfl
  simp only [init,bind_ok,ok.injEq,Prod.mk.injEq,and_true] at same
  subst a
  simp only [bind_ok]
  refine WorldEnded.after_writes fit paid ?_
  obtain ⟨⟨a,w,g,t1⟩,pending,ys,fit1,⟨h2,p2,direct,cl,ps,eq,count,first,hw,closed,step,retained,made⟩ |
    ⟨eq,stop,-⟩⟩ := spec_imp_exists (b.traverse_pending hU V calls globals start total root hm
      ready keys bytes fresh parts (by omega) (by omega) h1 p1)
  case inr =>
    dsimp only at eq
    subst a
    simp only [pending,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped p1 fit1 stop rfl
  dsimp only at eq direct count first hw closed step retained made
  subst a
  simp only [pending,direct,uncurry,bind_ok]
  refine WorldEnded.after_writes fit1 p1 ?_
  have grown := hin.grow step.heap step.wf step.rep.small
  have fitBudget := b.wide_budget (before := cl.1) (pending := cl.2) keys bytes out memoSize first
    hin.setup total count made edges (by omega)
  rw [← first.same] at grown
  have saved : Retained w.ctx.program.exprs.nodes.val c e.place w g ps cl.2 := by
    rwa [first.same]
  obtain ⟨⟨dec,g',s⟩,chosen,equal,ws,layout,ok⟩ := spec_imp_exists
    (Conditions.checked_refine saved grown atTarget cl.1 fitBudget h2 p2)
  dsimp only at equal ok
  subst g'
  unfold Conditions.pendingChecked at chosen
  rcases cl with ⟨before,sets⟩
  rcases ok with ⟨liveFilter,paidFilter,after,rfl,sameFilter,selection⟩ | ⟨rfl,denied⟩
  case inr =>
    simp only [chosen,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped p2 layout denied rfl
  unfold Conditions.pendingDirect at sameFilter
  simp only [eval.query.refine,chosen,sameFilter,uncurry,bind_ok]
  refine WorldEnded.after_writes layout p2 ?_
  obtain ⟨⟨r,t2⟩,needed,zs,fit2,⟨h3,p3,same⟩ | ⟨reason,err,stop,-⟩⟩ :=
    spec_imp_exists (out.pending_graph graphs hw (first.length.trans (Nat.le_add_right _ _))
      (selection.length.trans count) closed selection.closure selection.subset liveFilter paidFilter)
  case inr =>
    change r = .Err reason at err
    subst r
    simp only [needed,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact .stopped paidFilter fit2 stop rfl
  obtain ⟨z,get,same⟩ := (bind_eq_ok ..).mp same
  simp only [ok.injEq,Prod.mk.injEq,and_true] at same
  subst z
  simp only [needed,get,uncurry,bind_ok]
  cases r with
  | Err reason =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact .granted fit2 h3 p3 rfl
  | Ok kg =>
    simp only [bind_ok]
    refine WorldEnded.after_writes fit2 paidFilter ?_
    obtain ⟨⟨a,w2,g2,t3⟩,reaches,us,fit3,⟨h4,p4,direct2,cl2,ps2,eq,count2,last,hw2,closed2⟩ |
      ⟨eq,stop,-⟩⟩ := spec_imp_exists (b.traverse_reaches hU V calls globals first total root hm
        room space h3 p3)
    case inr =>
      dsimp only at eq
      subst a
      simp only [reaches,uncurry,bind_ok,WorldId.from_err,spec_ok]
      exact .stopped p3 fit3 stop rfl
    dsimp only at eq direct2 count2 last hw2 closed2
    subst a
    simp only [reaches,direct2,uncurry,bind_ok]
    refine WorldEnded.after_writes fit3 p3 ?_
    have input := graphs.input last.rest.rep last.same last.kind hw2 V.setup V.rep V.step
      last.length count2 (π := e.place) closed2
    obtain ⟨⟨a,w3,t4⟩,known,vs,fit4,⟨h5,p5,same⟩ | ⟨reason,err,stop,-⟩⟩ :=
      spec_imp_exists (out.known input h4 p4)
    case inr =>
      change a = .Err reason at err
      subst a
      simp only [known,uncurry,bind_ok,WorldId.from_err,spec_ok]
      exact .stopped p4 fit4 stop rfl
    dsimp only at same
    cases a <;> simp only [known,same,uncurry,bind_ok,WorldId.from_err,spec_ok] <;>
      exact WorldEnded.granted fit4 h5 p5 rfl

end Lemma.Ir.Execution
