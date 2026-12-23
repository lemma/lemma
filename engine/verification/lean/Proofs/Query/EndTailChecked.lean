module
public import Proofs.Query.RuleEnds
public import Proofs.Query.SizeElements
public import Proofs.Query.ElemsMergeChecked
public import Proofs.Query.OperandScan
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

def endTail (records : RecordBuffer M) (ids : table.IndexBuffer M)
    (W : eval.query.world.World) (h : heap.Heap) (t : Usize) (el : Elems) (state : M) :
    Result (core.result.Result Unit eval.query.table.Halt × eval.query.world.World ×
      heap.Heap × Elems × M) := do
      let o1 ← eval.query.world.pending_place h t
      match o1 with
      | none => ok (core.result.Result.Ok (), W, h, el, state)
      | some p =>
        let (r3, self1, host2) ←
          eval.query.world.World.try_recall records W p state
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let b ← eval.query.table.Rep.is_empty val1.rep
          if b
          then ok (core.result.Result.Ok (), self1, h, el, host2)
          else
            let (r4, el1, host3) ←
              eval.query.world.Elems.try_add ids el val1
                host2
            let r5 ← eval.query.astep.lists.allocated r4
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (core.result.Result.Ok (), self1, h, el1, host3)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame eval.query.table.Halt)
                  residual
              ok (r6, self1, h, el1, host3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame eval.query.table.Halt) residual
          ok (r4, self1, h, el, host2)

theorem RecordHost.end_tail (b : RecordHost host m live word entry place flag record row)
    (here : live state prior) (paid : Passed m prior)
    (layout : RecordLayout m place flag record row bound)
    {C : Lemma.Size.Caps} {ctx : eval.context.Ctx} (held : Lemma.Size.Held C ctx W h)
    (space : 2 * (Lemma.Size.held W h + 1) ≤ bound) (budget : ReadBudget W ps R bound)
    (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    {t : Usize} {τ : Thunk} (ht : ThunkRep nodes h t.val τ)
    (hb : ∀ e Ψ, τ = .pending e Ψ → Below w c.ann π ⟨Ψ,e⟩)
    {el : Elems} {T : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes h ps el T F) :
    endTail (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        W h t el state ⦃ r => WorldEnded m live prior eval.query.table.Halt.Stop
        (do let (out,t1,g,d,_) ← endTail Lemma_irEvalQueryWorldRecordBuffer directIds W h t el ()
            ok (out,t1,g,d))
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  obtain ⟨o,call,ready,pending⟩ := spec_imp_exists (pending_place_spec ht)
  unfold endTail
  simp only [call,bind_ok]
  cases τ with
  | ready v =>
    simp only [ready v rfl,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  | pending e Ψ =>
  obtain ⟨p,rfl,hp⟩ := pending e Ψ rfl
  simp only [Std.bind_assoc,uncurry]
  have few : ps.length < bound := by
    unfold Lemma.Size.held at space
    have := A.known.core.table.1.length_eq
    omega
  refine spec_bind (b.checked_recall here paid A.known.toOpen hp few layout
    (fun i => budget i _)) ?_
  rintro ⟨result,out,next⟩ ⟨xs,ax,answer⟩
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
  have P := recall_spec A hp (hb e Ψ rfl)
  rw [same,spec_ok] at P
  obtain ⟨ps1,n,G,K,rep,-⟩ := P
  dsimp only at G K rep
  have grow := (Lemma.Size.Link_WorldStorage_directRecall held _).out same
  have len : 2 * ps1.length ≤ bound := by
    have fit := grow.2.2.size
    dsimp only at fit
    unfold Lemma.Size.held at space fit
    have := K.core.table.1.length_eq
    omega
  obtain ⟨empty,test,-⟩ := spec_imp_exists (rep_is_empty_spec rep.1)
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,test]
  cases empty
  case true =>
    simp only [↓reduceIte,spec_ok,bind_ok,uncurry]
    exact .granted ax active pass rfl
  simp only [Bool.false_eq_true,↓reduceIte]
  refine WorldEnded.after_writes ax paid ?_
  refine spec_bind (b.merge.elems_add b.width layout.room layout.cells layout.start active pass
    (hel.mono (heapExtends_refl h) G.step.places) rep (by unfold Lemma.Size.held at space; omega)
    len) ?_
  rintro ⟨result',dst,last⟩ ⟨ys,ay,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨ready,through,copy⟩ | ⟨reason,rfl,stop,-⟩
  · have eq := restore_pair (el.try_add directIds src ())
    rw [copy,bind_ok] at eq
    cases result' <;> simp only [eq,uncurry,bind_ok,query.astep.lists.allocated,
      from_halt,spec_ok] <;>
      exact .granted ay ready through rfl
  · simp only [uncurry,bind_ok,query.astep.lists.allocated,
      from_halt,spec_ok]
    exact .stopped pass ay stop rfl

end Lemma.Ir.Execution
