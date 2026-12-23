module
public import Proofs.Query.WalkInstanceWrites
public import Proofs.Query.LateMemberLoopChecked
public import Proofs.Query.ProjectionOperand
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval WorldEnsure Lemma.Machine Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {bound : Nat} {nodes : List ir.program.Node}
    {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
    {pi : outcome.Place} {W : eval.query.world.World} {h : heap.Heap} {ps : List Place}
open QueryTable Lemma.Link.WorldStorage eval.query.world QueryDepthW QueryDepthW.Rank

variable {word entry place flag record row : Usize}

open Lemma.Size eval.query.table

set_option maxHeartbeats 2000000 in
theorem RecordHost.late_of_members (b : RecordHost host m live word entry place flag record row)
    (strict : StrictHost host m live)
    (here : live state prior) (paid : Passed m prior)
    (hS : Stage c w) (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (budget : ReadBudget W ps R bound)
    (cut : w.cut) (fit : WorldEnsure.Fit h 0)
    (previous : LateBudget W E (Near w c.ann π) bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {el : Elems} {T : Thunk → Prop} {F : Place → Prop} (hel : ElemsOf nodes h ps el T F)
    (space : 2 * (held W h + 2 + 2 * (h.cells.val.length + 1)) ≤ bound) :
    W.late_of_members (ProjectionBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
        h pi el state ⦃ r => WorldEnded m live prior Halt.Stop
        (do let (out,t,g,d,_) ← W.late_of_members Lemma_irEvalQueryWorldProjectionBuffer
              (Lemma_irPlanTypingSlot _) h pi el ()
            ok (out,t,g,d))
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  unfold eval.query.world.World.late_of_members
  simp only [direct_operand_call,Std.bind_assoc]
  have few : ps.length < bound := by
    have := A.known.core.table.1.length_eq
    unfold held at space
    omega
  refine spec_bind (b.checked_late_operand here paid A few layout budget) ?_
  rintro ⟨result,t1,s1⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl

  simp only [same,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax active pass rfl
  | Ok o =>
  cases o with
  | none =>
    simp only [bind_ok,uncurry,spec_ok]
    exact .granted ax active pass rfl
  | some triple =>
  obtain ⟨op,l,orep⟩ := triple
  have P := late_operand_spec hS A
  rw [same,spec_ok] at P
  obtain ⟨ps1,n,move,known,-,e,ln,ds,ty,hx,-,hl,hrep,htop,hrec⟩ := P
  obtain ⟨Φ,x⟩ := π
  dsimp only at move known hx hrep htop hrec ⊢
  subst hx
  have A1 := A.next move known
  have cap := (Link_WorldStorage_directOperand caps pi).out same
  have cost := cap.1.2.size
  obtain ⟨⟨path,h1⟩,call,grow,pathRep⟩ := spec_imp_exists (row_path_spec A1 (fit.mono (by omega)))
  have size := ((eval_query_astep_row_path h).out call).size
  dsimp only at cost size grow pathRep
  obtain ⟨move2,A2⟩ := A1.grew grow
  have raw := call
  unfold eval.query.astep.row_path cells.path_push at raw
  obtain ⟨ys,bill,s2,ans⟩ := strict.collect.single (length := 0)
    (d := .PathPush 0#usize (.Position 0#usize)) b.width active pass trivial
    (fit.room (by omega)) (show h.cells.val.length ≤ bound by omega) raw
  have ay := bill.layout layout.cells items
  refine WorldEnded.after_writes ax paid ?_
  rcases ans with ⟨save,live2,pass2⟩ | ⟨reason,save,stop⟩
  case inr =>
    simp only [ProjectionBuffer.Blanket.possible_row,eval.heap.Heap.try_path_push,save,
      eval.query.astep.lists.allocated,from_halt,uncurry,bind_ok,spec_ok]
    exact .stopped pass ay stop rfl
  simp only [ProjectionBuffer.Blanket.possible_row,eval.heap.Heap.try_path_push,save,
    Lemma_irEvalQueryWorldProjectionBuffer.possible_row,call,
    eval.query.astep.lists.allocated,uncurry,bind_ok,Std.bind_assoc]
  refine WorldEnded.after_writes ay pass ?_
  have rep := WorldMono.repRep_mono grow.1 hrep
  refine spec_bind (b.merge.walk_instances b.width live2 pass2 A2.known.wf rep
    (by omega) layout.cells) ?_
  rintro ⟨res,s3⟩ (⟨js,rfl,⟨zs,az,live3,pass3⟩,call,-,-⟩ | ⟨reason,rfl,zs,az,stop⟩)
  case inr =>
    simp only [uncurry,from_halt,bind_ok,spec_ok]
    exact .stopped pass2 az stop rfl
  have checked := insts_checked (Lemma_irPlanTypingSlot _) rep _ _ () trivial
    (QueryLists.direct_store _)
  rw [call,spec_ok] at checked
  rcases checked with ⟨js',eq,-,hjs,len⟩ | ⟨reason,-,bad⟩
  case inr => contradiction
  cases eq
  simp only [call,uncurry,bind_ok]
  refine WorldEnded.after_writes az pass2 ?_
  refine b.late_member_loop strict live3 pass3 hS A2 layout items cut
    ((previous.move move).move move2) (cap.1.2.caps.mono grow.1.1) hjs hl pathRep ?_
    (hel.mono grow.1 move.step.places) (k := 0#usize) (by unfold held at cost space ⊢; simp; omega)
  intro J hJ ρ hρ
  obtain ⟨D,member,hD,hm,rfl⟩ := memberPlace?_iff.mp hρ
  exact member_near hS.fam A.good ((hrec.insts J).mpr hJ) hD hm

end Lemma.Ir.Execution
