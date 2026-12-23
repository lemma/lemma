module
public import Proofs.Query.WalkRowStep
public import Proofs.Query.RepReadChecked
public import Proofs.Query.RuleFind
public import Proofs.Query.SizeWorld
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

def conditionTail (records : RecordBuffer M) (W : eval.query.world.World)
    (h : heap.Heap) (p : outcome.Place) (t : Usize) (state : M) :
    Result (core.result.Result (Usize × Rep × Bool) Halt × eval.query.world.World × heap.Heap × M) := do
  let (r,t1,s1) ← W.rep records p state
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o ← eval.query.world.pending_place h t
    match o with
    | none => ok (.Ok (t,val,true),t1,h,s1)
    | some q =>
      let hit ← eval.query.decide.may_bool h true val
      if hit then
        let (r2,t2,s2) ← t1.rep records q s1
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue v =>
          let empty ← v.is_empty
          ok (.Ok (t,val,¬ empty),t2,h,s2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let e ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Usize × Rep × Bool) (core.convert.FromSame Halt) residual
          ok (e,t2,h,s2)
      else ok (.Ok (t,val,true),t1,h,s1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let e ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (Usize × Rep × Bool) (core.convert.FromSame Halt) residual
    ok (e,t1,h,s1)

theorem RecordHost.condition_tail (b : RecordHost host m live word entry place flag record row)
    (here : live state prior) (paid : Passed m prior)
    (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (layout : RecordLayout m place flag record row bound)
    (budget : ReadBudget W ps R bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {p : outcome.Place} {ρ : Place} (hp : PlaceRep nodes h p ρ) (low : Below w c.ann π ρ)
    {t : Usize} {τ : Thunk} (ht : ThunkRep nodes h t.val τ)
    (hb : ∀ e Ψ, τ = .pending e Ψ → Below w c.ann π ⟨Ψ,e⟩)
    (space : held W h + 2 ≤ bound) :
    conditionTail (RecordBuffer.Blanket host) W h p t state ⦃ r => ReadEnded m live prior
        (conditionTail Lemma_irEvalQueryWorldRecordBuffer W h p t ()) r ⦄ := by
  have few : ps.length < bound := by
    have := A.known.core.table.1.length_eq
    unfold held at space
    omega
  unfold conditionTail ReadEnded
  refine spec_bind (b.rep_read here paid A.known.toOpen hp few layout budget) ?_
  rintro ⟨result,t1,s1⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  simp only [rep_eq,same,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err err =>
    simp only [from_halt,bind_ok,uncurry,spec_ok]
    exact .granted ax active pass rfl
  | Ok val =>
  have P := rep_spec A hp low
  rw [same,spec_ok] at P
  obtain ⟨ps1,n,move,known,rep,-⟩ := P
  dsimp only at move known rep
  obtain ⟨o,call,ready,pending⟩ := spec_imp_exists (pending_place_spec ht)
  simp only [call,bind_ok]
  cases τ with
  | ready v =>
    simp only [ready v rfl,uncurry,bind_ok,spec_ok]
    exact .granted ax active pass rfl
  | pending e Ψ =>
  obtain ⟨q,rfl,hq⟩ := pending e Ψ rfl
  obtain ⟨hit,test,-⟩ := spec_imp_exists (QueryDecide.may_bool_spec rep true)
  simp only [test,bind_ok]
  cases hit
  case false =>
    simp only [Bool.false_eq_true,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted ax active pass rfl
  have few1 : ps1.length < bound := by
    have := known.core.table.1.length_eq
    have size := (Link_WorldStorage_directRep caps _).out same |>.2.2.size
    dsimp only at size
    unfold held at space size
    omega
  simp only [↓reduceIte,Std.bind_assoc]
  refine WorldEnded.after_writes ax paid ?_
  refine spec_bind (b.rep_read active pass known.toOpen hq few1 layout
    (budget.move A.known.core move)) ?_
  rintro ⟨res,t2,s2⟩ ⟨ys,ay,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨live2,pass2,eq⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped pass ay stop rfl
  simp only [eq,uncurry,bind_ok]
  cases res with
  | Err err =>
    simp only [from_halt,bind_ok,uncurry,spec_ok]
    exact .granted ay live2 pass2 rfl
  | Ok val1 =>
    have Q := rep_spec (A.next move known) hq (hb e Ψ rfl)
    rw [eq,spec_ok] at Q
    obtain ⟨_,_,_,_,rep1,-⟩ := Q
    obtain ⟨empty,test1,-⟩ := spec_imp_exists (rep_is_empty_spec rep1)
    simp only [test1,uncurry,bind_ok,spec_ok]
    exact .granted ay live2 pass2 rfl

end Lemma.Ir.Execution
