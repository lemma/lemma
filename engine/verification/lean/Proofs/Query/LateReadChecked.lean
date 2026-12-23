module
public import Proofs.Query.LatePendingChecked
public import Proofs.Query.EachListChecked
public import Proofs.Query.AddFromChecked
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

def lateRead (records : RecordBuffer M) (ids : table.IndexBuffer M)
    (W : eval.query.world.World) (h : heap.Heap) (p : outcome.Place)
    (el : Elems) (topOnly : Bool) (state : M) :
    Result (core.result.Result Unit Halt × eval.query.world.World × heap.Heap × Elems × M) := do
  let (r,t,s) ← W.try_recall records p state
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if topOnly then
      let hit ← val.rep.is_top
      if hit then t.late_pending records ids h val.elems el s
      else ok (.Ok (),t,h,el,s)
    else t.late_pending records ids h val.elems el s
  | core.ops.control_flow.ControlFlow.Break residual =>
    let reason ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame Halt) residual
    ok (reason,t,h,el,s)

theorem RecordHost.late_read (b : RecordHost host m live word entry place flag record row)
    (here : live state prior) (paid : Passed m prior)
    (A : WorldEnsure.At nodes c w R E id.val π pi W h ps) (cut : w.cut)
    (fit : WorldEnsure.Fit h 1024) (layout : RecordLayout m place flag record row bound)
    (budget : ReadBudget W ps R bound)
    (previous : LateBudget W E (Near w c.ann π) bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {p : outcome.Place} {ρ : Place} (hp : PlaceRep nodes h p ρ) (low : Below w c.ann π ρ)
    (near : Late.ARec.Rep w ρ (R ρ) → ∀ e Ψ, Thunk.pending e Ψ ∈ (R ρ).elems → Near w c.ann π ⟨Ψ,e⟩)
    {el : Elems} {T : Thunk → Prop} {F : Place → Prop} (hel : ElemsOf nodes h ps el T F)
    (space : 2 * (held W h + C.elems + 1) ≤ bound) (topOnly : Bool) :
    lateRead (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host) W h p el topOnly state ⦃ r =>
      ElementCheck m live prior
        (lateRead Lemma_irEvalQueryWorldRecordBuffer directIds W h p el topOnly ()) r ⦄ := by
  have few : ps.length < bound := by
    have := A.known.core.table.1.length_eq
    unfold held at space
    omega
  unfold ElementCheck lateRead
  refine spec_bind (b.checked_recall here paid A.known.toOpen hp few layout (fun i => budget i _)) ?_
  rintro ⟨result,t,s1⟩ ⟨xs,ax,answer⟩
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
  obtain ⟨top,test,-⟩ := spec_imp_exists (rep_is_top_spec rep.1)
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,test]
  by_cases skip : topOnly = true ∧ top = false
  · simp only [skip.1,skip.2,Bool.false_eq_true,↓reduceIte,spec_ok,bind_ok,uncurry]
    exact .granted ax active pass rfl
  have cap := (Link_WorldStorage_directRecall caps _).out same
  have cost := cap.2.2.size
  dsimp only at cost
  have len := RecCap.elems cap.2.1
  obtain ⟨ts,hts,htf⟩ := rep.2.1
  have run := b.late_pending_loop active pass (A.next move known) cut fit layout
    (previous.move move) cap.2.2.caps (s := src.elems) (by rw [hts.1]; exact htf) (near hrec)
    (hel.mono (heapExtends_refl _) move.step.places) (k := 0#usize) (by simp; omega)
  have tail : t.late_pending (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
      h src.elems el s1 ⦃ r => ElementCheck m live prior
      (t.late_pending Lemma_irEvalQueryWorldRecordBuffer directIds h src.elems el ()) r ⦄ := by
    unfold ElementCheck eval.query.world.World.late_pending
    refine WorldEnded.after_writes ax paid ?_
    refine spec_bind run ?_
    rintro ⟨res,t2,d,s2⟩ ⟨ys,ay,answer⟩
    dsimp only at answer ⊢
    rcases answer with ⟨live2,pass2,eq⟩ | ⟨reason,rfl,stop,-⟩
    · have link := restore_three (t.late_pending_loop Lemma_irEvalQueryWorldRecordBuffer directIds
        h src.elems el () 0#usize)
      rw [eq,bind_ok] at link
      simp only [link,uncurry,bind_ok,spec_ok]
      exact .granted ay live2 pass2 rfl
    · simp only [uncurry,spec_ok]
      exact .stopped pass ay stop rfl
  cases topOnly <;> cases top <;> first | exact tail | simp at skip

end Lemma.Ir.Execution
