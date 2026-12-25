module
public import Proofs.Query.RequiredRulesChecked
public import Proofs.Query.RequiredFormChecked
public import Proofs.Query.RequiredStrict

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

open QueryRequired (strictIds strictIds_rep)

set_option maxHeartbeats 1500000 in
theorem RequiredHost.compute_run (b : RequiredHost host m live word entry place flag record row stride bound)
    (runtime : StrictHost host m live) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (fresh : FreshHost eval.outcome.Place host m live place)
    (hrep : (requestContext c dp).Fits) (hδ : (requestContext c dp).δ = δRust)
    (hZ : SzEnv (some z) nodes c dp)
    (T : St (some z) nodes c dp S ms W heap ps) (hroom : heap.cells.val.length ≤ heapRoom)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (hg : Gd c dp π) (hm : z.G π)
    (hs : Sorted π.frame) (hw : ∀ σ, NG c dp π σ → Wait ms ps σ → AtRow σ)
    (places : ps.length ≤ bound) (cells : 2 * heap.cells.val.length + 2 ≤ bound)
    (records : OperandCalls host m live bound nodes c dp z W heap ps)
    (parts : Lemma.Size.NodesWithin nodes c.prog Lemma.Size.needLen bound) (hwanted : wanted.val = [])
    (budget : Post (ms.try_form_set Lemma_irEvalQueryMachineRequiredBuffer W heap p wanted ()) fun r =>
      ∀ a, r.1 = .Ok a → 2 * Lemma.Size.held r.2.2.1 r.2.2.2.1 ≤ bound)
    (active : live state prior) (pass : Passed m prior) :
    ms.try_compute (RequiredBuffer.Blanket host) W heap p wanted state ⦃ RuleEnded m live prior
      (ms.try_compute Lemma_irEvalQueryMachineRequiredBuffer W heap p wanted ()) ⦄ := by
  have room := b.layout.room
  unfold Requireds.try_compute RuleEnded
  obtain ⟨⟨r,t,w,g,v,s⟩,run,xs,ax,ans⟩ := spec_imp_exists
    (b.form_run runtime items fresh hrep hδ hZ T hp hg hm hs hw places cells records parts
      (wanted := wanted) active pass)
  dsimp only [ruleResult] at ans
  rcases ans with ⟨here,paid,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok]
    exact .stopped pass ax stop rfl
  obtain ⟨⟨r',t',w',g',v',⟨⟩⟩,direct,endCall⟩ := (HeapSpec.bind_eq_ok ..).mp same
  simp only [Result.ok.injEq,Prod.mk.injEq] at endCall
  obtain ⟨er,et,ew,eg,ev⟩ := endCall
  subst r' t' w' g' v'
  simp only [run,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.after_writes ax pass ?_
  cases r
  case Err h =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here) (by simpa using paid) rfl
  case Ok k1 =>
  have size := budget.out direct k1 rfl
  dsimp only [Lemma.Size.held] at size
  have hr := (post_spec (form_set_spec hrep hδ hZ T hroom hp hg
    (fun _ eq => by cases eq; exact hm) hs hw hwanted)).out direct
  obtain ⟨ps1,T1,hs1,hk1,hneed,hroom1,-⟩ := hr
  dsimp only [ruleResult] at T1 hs1 hk1 hneed hroom1
  have len := T1.world.table.1.length_eq
  have hp1 := heapExtends_place hs1.world.heap hp
  obtain ⟨Φ,x⟩ := π
  obtain ⟨hΦ,hx⟩ := hp1
  dsimp only at hΦ hx
  obtain ⟨n,hn⟩ : ∃ n, nodes[p.expr.val]? = some n := by
    cases hx <;> exact ⟨_,by assumption⟩
  have progEq : (base c dp).ctx.prog = c.prog := by cases dp <;> rfl
  have small := parts _ n _ hn hx
    (by rw [← progEq]; exact Works.good_hasExpr (w := base c dp) hg.1)
  unfold Lemma.Size.needLen at small
  have idx : W.ctx.program.exprs.nodes.val[p.expr.val]? = some n := by
    rw [T.world.nodesEq]; exact hn
  simp only [vec_index_ok idx,bind_ok]
  obtain ⟨ys,bill,s1,ans1⟩ := b.records.merge.strict_parts_run b.records.width (bound := bound)
    (by omega) n (by omega) here paid
  have ay := bill.layout b.layout.cells b.layout.start
  rcases ans1 with ⟨ids,run1,here1,paid1,call1⟩ | ⟨reason,run1,stop⟩
  case inr =>
    simp only [run1,uncurry,query.astep.lists.allocated,bind_ok,from_halt,spec_ok]
    exact .stopped paid ay stop rfl
  obtain ⟨v1,e,hparts⟩ := (post_spec (QueryRequired.try_strict_parts_spec n (by omega))).out call1
  dsimp only at e
  cases e
  have count : ids.val.length ≤ bound := by
    have := congrArg List.length hparts
    rw [List.length_map] at this
    omega
  simp only [run1,call1,uncurry,query.astep.lists.allocated,bind_ok]
  refine WorldEnded.after_writes ay paid ?_
  obtain ⟨zs,az,s2,ans2⟩ := b.fresh_places fresh (v := ids) (es := x.strictParts) hΦ
    (by rw [hparts]; exact strictIds_rep hx hn) count here1 paid1
  rcases ans2 with ⟨run2,here2,paid2,qs,call2,list⟩ | ⟨reason,run2,stop⟩
  case inr =>
    simp only [run2,uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped paid1 az stop rfl
  simp only [run2,call2,Lemma_irPlanPremisesTableBuffer.fresh,uncurry,bind_ok]
  refine WorldEnded.after_writes az paid1 ?_
  have wait : ∀ σ ∈ Parts Φ x.strictParts, Wait t ps1 σ → AtRow σ := by
    intro σ h h'
    obtain ⟨q,hq,rfl⟩ := mem_parts.mp h
    exact hw _ (hneed _ (.strict hq)).1 ((hs1.wait T _).mp h')
  obtain ⟨xs3,ax3,ms3,W3,s3,ans3⟩ := WorldEnded.outcome_pair
    (b.union_of T1 list wait (by omega) (by omega) here2 paid2)
    (union_of_spec T1 hroom1 list wait)
  rcases ans3 with ⟨r,run3,call3,here3,paid3,hr3⟩ | ⟨reason,run3,stop⟩
  case inr =>
    simp only [run3,uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped paid2 ax3 stop rfl
  simp only [run3,call3,uncurry,bind_ok]
  refine WorldEnded.after_writes ax3 paid2 ?_
  cases r
  case Err h =>
    simp only [bind_ok,from_halt,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here3) (by simpa using paid3) rfl
  case Ok k2 =>
  dsimp only at hr3
  obtain ⟨ps3,T3,hs3,hk2,-⟩ := hr3
  rw [hs1.requireds.mode] at hk2
  obtain ⟨xs4,bill4,s4,ans4⟩ := b.records.merge.required_union b.records.width hk1 hk2
    (by omega) room here3 paid3
  have ax4 := bill4.layout b.layout.cells b.layout.start
  rcases ans4 with ⟨dst,run4,here4,paid4,call4⟩ | ⟨reason,run4,stop⟩
  · simp only [run4,call4,uncurry,bind_ok,spec_ok]
    exact .granted ax4 here4 paid4 rfl
  · simp only [run4,uncurry,bind_ok,spec_ok]
    exact .stopped paid3 ax4 stop rfl

end Lemma.Ir.Execution
