module
public import Proofs.Query.RuleLate
public import Proofs.Query.OperandScan

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world WorldStorage QueryTable WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {W : eval.query.world.World}
    {h : heap.Heap} {ps : List Place} {p pi : outcome.Place} {π ρ : Place}
    {R E : Place → ARec} {index : Nat}

open Lemma.Link.Lists

/-- Only the accepting projection reads an operand before dispatch.
    A miss or a refusal ends the call before the representative is inspected. -/
theorem RecordHost.checked_late_operand (b : RecordHost host m live word entry place flag record row)
    (here : live state prior) (paid : Passed m prior)
    (A : WorldEnsure.At nodes c w R E index π pi W h ps)
    (few : ps.length < bound) (layout : RecordLayout m place flag record row bound)
    (budget : ReadBudget W ps R bound) :
    W.try_late_operand (RecordBuffer.Blanket host) pi state ⦃ r =>
      WorldEnded m live prior Halt.Stop (Lemma.Link.WorldStorage.directOperand W pi) r ⦄ := by
  rw [operand_eq]
  unfold eval.query.world.World.try_late_operand
  rw [QueryGraph.kind_eq',bind_ok,bind_ok]
  have noRead : WorldEnded m live prior Halt.Stop
      (ok (.Ok none,W) : Result (core.result.Result (Option (outcome.Place × Usize × Rep))
        Halt × eval.query.world.World)) (.Ok none,W,state) :=
    .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  split
  · rw [spec_ok]; exact noRead
  have nodesEq := A.known.core.nodesEq
  rcases project_node A.rep.2 with ⟨e,l,a,t,E₀,ln,ds,ty,hn,he,hrep,hl⟩ | ⟨n,hn,hG,hx⟩
  swap
  · rw [s1_node_index W.ctx pi n (nodesEq ▸ hn),bind_ok,bind_ok]
    cases n <;> first | (rw [spec_ok]; exact noRead) | exact absurd rfl (hG _ _ _ _)
  rw [s1_node_index W.ctx pi _ (nodesEq ▸ hn),bind_ok,bind_ok]
  have hp : PlaceRep nodes h {pi with expr := e} ⟨π.frame,E₀⟩ := ⟨A.rep.1,hrep⟩
  refine spec_bind (b.checked_recall here paid A.known.toOpen hp few layout
    (fun i => budget i _)) ?_
  rintro ⟨result,out,next⟩ ⟨xs,space,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,_⟩
  case inr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,from_halt,bind_ok,uncurry,spec_ok]
    exact .stopped paid space stop rfl
  simp only [Lemma.Link.WorldStorage.directRep,same,bind_ok,uncurry]
  cases result with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,from_halt,bind_ok,uncurry,spec_ok]
    exact .granted space active pass rfl
  | Ok recd =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,uncurry]
    cases recd.rep <;> simp only [Rep.is_top,bind_ok,↓reduceIte,Bool.false_eq_true,spec_ok] <;>
      exact .granted space active pass rfl

end Lemma.Ir.Execution
