module
public import Proofs.Query.ProjectionJoin
public import Proofs.Query.OutcomeWrites
public import Proofs.Query.WorldForce

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world WorldStorage QueryTable WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {W : eval.query.world.World}
    {h : heap.Heap} {ps : List Place} {p pi : outcome.Place} {π ρ : Place}
    {R E : Place → ARec} {index : Nat}

open eval.query.astep plan.occurrences.Direct.Insts

/-- Both ways of forcing a ready thunk construct the same representation.
Pending thunks use the current table or the previous round respectively. -/
theorem RecordHost.force_thunk (b : RecordHost host m live word entry place flag record row)
    (here : live state prior) (paid : Passed m prior)
    (A : WorldEnsure.At nodes c w R E index π pi W h ps)
    (layout : RecordLayout m place flag record row bound)
    (few : ps.length < bound) (space : h.cells.val.length ≤ bound)
    {t : Usize} {τ : Thunk} (ht : ThunkRep nodes h t.val τ) :
    (ReadBudget W ps R bound →
      W.force_rep (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host) h t state
        ⦃ r => ReadEnded m live prior
          (W.force_rep Lemma_irEvalQueryWorldRecordBuffer directIds h t ()) r ⦄) ∧
    (w.cut → LateBudget W E (fun ρ => τ = .pending ρ.expr ρ.frame) bound →
      W.late_rep (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host) h t state
        ⦃ r => ReadEnded m live prior
          (W.late_rep Lemma_irEvalQueryWorldRecordBuffer directIds h t ()) r ⦄) := by
  unfold ReadEnded eval.query.world.World.force_rep eval.query.world.World.late_rep
  cases ht with
  | ready cell hv =>
    have pos : 0 < bound := by omega
    obtain ⟨xs,charge,next,result⟩ :=
      b.merge.outcome b.width A.known.wf (.val hv) space pos here paid
    have ax := charge.layout layout.cells layout.start
    rcases result with ⟨dst,call,active,pass,same⟩ | ⟨reason,call,stop⟩
    · constructor <;> intros <;>
        simp only [given_index_cell h t _ cell,call,same,lists.allocated,uncurry,bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch,spec_ok] <;> exact .granted ax active pass rfl
    · constructor <;> intros <;>
        simp only [given_index_cell h t _ cell,call,lists.allocated,uncurry,bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok] <;> exact .stopped paid ax stop rfl
  | @pending i e f x Ψ cell he hf =>
    have hp : PlaceRep nodes h { frame := f, expr := e } ⟨Ψ,x⟩ := ⟨hf,he⟩
    simp only [given_index_cell h t _ cell,bind_ok]
    constructor
    · intro budget
      refine spec_bind (b.checked_recall here paid A.known.toOpen hp few layout
        (fun i => budget i _)) ?_
      rintro ⟨result,out,next⟩ ⟨xs,ax,answer⟩
      dsimp only at answer ⊢
      rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
      · cases result <;> simp only [try_recall_eq,same,uncurry,bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok] <;> exact .granted ax active pass rfl
      · simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok]
        exact .stopped paid ax stop rfl
    · intro cut budget
      refine spec_bind (b.checked_late here paid A cut hp few layout (budget _ rfl)) ?_
      rintro ⟨result,out,next⟩ ⟨xs,ax,answer⟩
      dsimp only at answer ⊢
      rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
      · cases result <;> simp only [try_late_eq,same,uncurry,bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok] <;> exact .granted ax active pass rfl
      · simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok]
        exact .stopped paid ax stop rfl

end Lemma.Ir.Execution
