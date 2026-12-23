module
public import Proofs.Query.EachListChecked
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

open Record

def onLists (records : RecordBuffer M) (f : ElementStep M)
    (W : eval.query.world.World) (h : heap.Heap) (p : outcome.Place) (el : Elems) (state : M) :
    Result (core.result.Result Unit Halt × eval.query.world.World × heap.Heap × Elems × M) := do
  let (r,t,s) ← W.rep records p state
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let ls ← eval.query.table.Rep.lists val
    elementLoop f t h el s ls 0#usize
  | core.ops.control_flow.ControlFlow.Break residual =>
    let reason ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame Halt) residual
    ok (reason,t,h,el,s)

theorem RecordHost.on_lists (b : RecordHost host m live word entry place flag record row)
    (here : live state prior) (paid : Passed m prior)
    (A : WorldEnsure.At nodes c w R E id.val π pi W h ps) (fit : WorldEnsure.Fit h 64)
    (layout : RecordLayout m place flag record row bound)
    (budget : ReadBudget W ps R bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {p : outcome.Place} {ρ : Place} (hp : PlaceRep nodes h p ρ) (low : Below w c.ann π ρ)
    {el : Elems} {T : Thunk → Prop} {F : Place → Prop} (hel : ElemsOf nodes h ps el T F)
    {cost : Nat} (space : 2 * (held W h + 1 + C.lists * cost) ≤ bound)
    {f : ElementStep M} {g : ElementStep Unit}
    (visit : Late.ARec.Rep w ρ (R ρ) →
      ListVisit nodes c w R E id π pi m live C ctx bound cost (listsOf (R ρ).rep) f g) :
    onLists (RecordBuffer.Blanket host) f W h p el state ⦃ r => ElementCheck m live prior
      (onLists Lemma_irEvalQueryWorldRecordBuffer g W h p el ()) r ⦄ := by
  have few : ps.length < bound := by
    have := A.known.core.table.1.length_eq
    unfold held at space
    omega
  unfold ElementCheck onLists eval.query.world.World.rep
  simp only [Std.bind_assoc,uncurry]
  refine spec_bind (b.checked_recall here paid A.known.toOpen hp few layout
    (fun i => budget i _)) ?_
  rintro ⟨result,t1,s1⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  simp only [try_recall_eq,same,uncurry,bind_ok]
  cases result with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,from_halt,bind_ok,uncurry,spec_ok]
    exact .granted ax active pass rfl
  | Ok src =>
  have P := recall_spec A hp low
  rw [same,spec_ok] at P
  obtain ⟨ps1,n,move,known,rep,hrec,-⟩ := P
  dsimp only at move known rep hrec
  have cap := (Lemma.Size.Link_WorldStorage_directRecall caps _).out same
  have size := cap.2.2.size
  dsimp only at size
  obtain ⟨ls,call,hls⟩ := spec_imp_exists (lists_of_spec rep.1)
  have ⟨len,within⟩ := (eval_query_table_Rep_lists _ (RecCap.rep cap.2.1)).out call
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,uncurry,call]
  refine WorldEnded.after_writes ax paid ?_
  exact ListVisit.loop (visit hrec) active pass (A.next move known) fit
    (budget.move A.known.core move) cap.2.2.caps hls within
    (hel.mono (heapExtends_refl _) move.step.places) (k := 0#usize)
    (by have := Nat.mul_le_mul_right cost len; simp; omega)

end Lemma.Ir.Execution
