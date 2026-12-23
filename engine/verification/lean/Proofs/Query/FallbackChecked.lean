module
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

theorem RecordHost.fallback_elements (b : RecordHost host m live word entry place flag record row)
    (here : live state prior) (paid : Passed m prior)
    (layout : RecordLayout m place flag record row bound)
    {C : Lemma.Size.Caps} {ctx : eval.context.Ctx} (held : Lemma.Size.Held C ctx W h)
    (space : 2 * (Lemma.Size.held W h + 1) ≤ bound) (budget : ReadBudget W ps R bound)
    (hS : Stage c w) {Φ : Frame} {l : Nat} {fb : Option Expr}
    (A : WorldEnsure.At nodes c w R E id.val ⟨Φ, .given l fb⟩ pi W h ps)
    (hb : Φ.instance.argument l = none) (hr : c.req (Φ.keyOf l) = none) {j : Option Usize}
    (hj : match j with
      | none => fb = none
      | some j => ∃ e, fb = some e ∧ ExprRep nodes j.val e)
    {el : eval.query.world.Elems} {T0 : Thunk → Prop} {F : Place → Prop}
    (hel : ElemsOf nodes h ps el T0 F) :
    W.fallback_elements (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        pi.frame j el state ⦃ r => ReadEnded m live prior
        (W.fallback_elements Lemma_irEvalQueryWorldRecordBuffer directIds pi.frame j el ()) r ⦄ := by
  unfold ReadEnded eval.query.world.World.fallback_elements
  cases j with
  | none =>
    simp only [spec_ok,uncurry,bind_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  | some j =>
  obtain ⟨e,rfl,he⟩ := hj
  have hp : PlaceRep nodes h { frame := pi.frame, expr := j } ⟨Φ,e⟩ := ⟨A.rep.1,he⟩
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
  have P := recall_spec A hp (below_fallback hS A.good hb hr)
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
