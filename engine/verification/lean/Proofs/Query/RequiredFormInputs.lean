module
public import Proofs.Query.RequiredRulesChecked
public import Proofs.Query.RequiredPositions
public import Proofs.Query.SuppliesChecked
public import Proofs.Query.RequiredChoose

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


open PathsSpec

theorem RequiredHost.path_facts (b : RequiredHost host m live word entry place flag record row stride bound)
    (runtime : StrictHost host m live) (hW : WState Z nodes c dp W heap ps)
    {path : Usize} {k : Key} (hp : PathRep heap path.val k)
    (few : heap.cells.val.length + 2 ≤ bound)
    (here : live state prior) (paid : Passed m prior) :
    ∃ writes, Addressable m.bits writes ∧ ∃ updated next,
      (∃ pf, W.paths.read_path (paths.PathBuffer.Blanket host) W.ctx heap path state = ok (.Ok pf,updated,next) ∧
        W.paths.read_path Lemma_irEvalPathsPathBuffer W.ctx heap path () = ok (.Ok pf,updated,()) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, W.paths.read_path (paths.PathBuffer.Blanket host) W.ctx heap path state =
        ok (.Err reason,updated,next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨w,stage,-,rep,-⟩ := hW.ex
  obtain ⟨pps,I⟩ := rep.paths
  rw [stage.ctx] at I
  have tight : (heap.cells.val.length + 3) * 96 < 2 ^ (m.bits - 1) := by
    have := b.layout.cells; omega
  obtain ⟨⟨result,updated,next⟩,run,post⟩ := spec_imp_exists
    (read_path_spec (cachePaths runtime prior heap.cells.val.length) le_rfl
      (state := state) ⟨[],.empty,by simpa using here,by simpa using paid⟩ hW.env I path k hp)
  dsimp only at post
  cases result with
  | Err reason =>
    obtain ⟨xs,charge,stop⟩ := post
    exact ⟨xs,charge.layout le_rfl tight,updated,next,.inr ⟨reason,run,stop⟩⟩
  | Ok fact =>
    obtain ⟨⟨xs,charge,active,grants⟩,read,_⟩ := post
    exact ⟨xs,charge.layout le_rfl tight,updated,next,.inl ⟨fact,run,read,active,grants⟩⟩

variable {wanted : alloc.vec.Vec eval.outcome.Place}

theorem RequiredHost.empty_rule (b : RequiredHost host m live word entry place flag record row stride bound)
    (active : live state prior) (paid : Passed m prior) :
    emptyRule (table.IndexBuffer.Blanket host) ms W heap wanted state ⦃
      RuleEnded m live prior (emptyRule QueryTable.directIds ms W heap wanted ()) ⦄ := by
  obtain ⟨xs,bill,next,out⟩ := b.records.merge.required_none b.records.width (bound := bound) active paid
  have ax := bill.layout b.layout.cells b.layout.start
  unfold emptyRule RuleEnded
  rcases out with ⟨dst,run,here,pass,direct⟩ | ⟨reason,run,stop⟩
  · simp only [run,direct,uncurry,bind_ok,query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
    exact .granted ax here pass rfl
  · simp only [run,uncurry,bind_ok,query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok]
    exact .stopped paid ax stop rfl

theorem RequiredHost.get_rule (b : RequiredHost host m live word entry place flag record row stride bound)
    (T : St Z nodes c dp S ms W heap ps)
    {p : eval.outcome.Place} {ρ : Place} (hp : PlaceRep nodes heap p ρ)
    (hw : Wait ms ps ρ → AtRow ρ) (places : ps.length ≤ bound)
    (cells : 2 * heap.cells.val.length ≤ bound) (active : live state prior) (pass : Passed m prior) :
    (do let (r,t,s) ← ms.try_get (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
          (plan.typing.Slot.Blanket _ host) W p state
        ok (r,t,W,heap,wanted,s)) ⦃ RuleEnded m live prior
      (do let (r,t,s) ← ms.try_get QueryTable.directIds (Lemma_irPlanTypingSlot _)
            (Lemma_irPlanTypingSlot _) W p ()
          ok (r,t,W,heap,wanted,s)) ⦄ := by
  obtain ⟨xs,ax,t,s,ans⟩ := b.read_key T hp hw places cells active pass
  unfold RuleEnded
  rcases ans with ⟨r,run,direct,here,paid,-⟩ | ⟨reason,run,stop⟩
  · simp only [run,direct,uncurry,bind_ok,spec_ok]
    exact .granted ax here paid rfl
  · simp only [run,uncurry,bind_ok,spec_ok]
    exact .stopped pass ax stop rfl

theorem WorldEnded.rule_read
    {checked : Result (core.result.Result KeySet Halt × Requireds × eval.query.world.World × M)}
    {direct : Result (core.result.Result KeySet Halt × Requireds × eval.query.world.World × Unit)}
    (call : checked ⦃ r => WorldEnded m live prior Halt.Stop (directRead direct)
      (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄) :
    (do let (r,t,w,s) ← checked; ok (r,t,w,heap,wanted,s)) ⦃ RuleEnded m live prior
      (do let (r,t,w,s) ← direct; ok (r,t,w,heap,wanted,s)) ⦄ := by
  unfold RuleEnded
  refine spec_bind call ?_
  rintro ⟨r,t,w,s⟩ ⟨xs,ax,ans⟩
  simp only [uncurry,spec_ok]
  refine ⟨xs,ax,?_⟩
  rcases ans with ⟨here,paid,same⟩ | stop
  · refine .inl ⟨here,paid,?_⟩
    unfold directRead at same
    obtain ⟨⟨r',t',w',⟨⟩⟩,run,endCall⟩ := (HeapSpec.bind_eq_ok ..).mp same
    cases ok_injective endCall
    simp only [run,uncurry,bind_ok]
  · exact .inr stop

end Lemma.Ir.Execution
