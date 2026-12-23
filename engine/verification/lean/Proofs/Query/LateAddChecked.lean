module
public import Proofs.Query.RuleLate
public import Proofs.Query.ProjectionJoin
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

theorem RecordHost.late_add (b : RecordHost host m live word entry place flag record row)
    (here : live state prior) (paid : Passed m prior)
    (A : WorldEnsure.At nodes c w R E id.val π pi W h ps) (cut : w.cut)
    (layout : RecordLayout m place flag record row bound)
    (budget : LateBudget W E (Near w c.ann π) bound)
    {p : outcome.Place} {ρ : Place} (hp : PlaceRep nodes h p ρ) (near : Near w c.ann π ρ)
    {el : Elems} {T : Thunk → Prop} {F : Place → Prop} (hel : ElemsOf nodes h ps el T F)
    (few : ps.length < bound) (space : 2 * h.cells.val.length ≤ bound) :
    W.late_add (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host) p el state ⦃ r =>
      ReadEnded m live prior (W.late_add Lemma_irEvalQueryWorldRecordBuffer directIds p el ()) r ⦄ := by
  unfold ReadEnded eval.query.world.World.late_add
  refine spec_bind (b.checked_late here paid A cut hp few layout (budget _ near)) ?_
  rintro ⟨result,t,s1⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  simp only [try_late_eq,same,uncurry,bind_ok]
  cases result with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,from_halt,bind_ok,uncurry,spec_ok]
    exact .granted ax active pass rfl
  | Ok src =>
  have P := late_spec A cut hp near
  rw [same,spec_ok] at P
  obtain ⟨ps1,n,move,known,rep,-⟩ := P
  dsimp only at move known rep
  obtain ⟨empty,test,-⟩ := spec_imp_exists (QuerySearch.rep_isEmptyB_spec rep.1.1)
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,test]
  cases empty
  case true =>
    simp only [↓reduceIte,spec_ok,bind_ok,uncurry]
    exact .granted ax active pass rfl
  simp only [Bool.false_eq_true,↓reduceIte]
  obtain ⟨ts,te,tr⟩ := rep.1.2.1
  have tlen := (thunksOf_list te tr).length
  have elen := hel.1.length
  obtain ⟨es,ee,-⟩ := hel.1
  rw [idSetRep_length te] at tlen
  rw [idSetRep_length ee] at elen
  refine WorldEnded.after_writes ax paid ?_
  obtain ⟨ys,bill,next,result⟩ := b.merge.way_set b.width active pass ee te (by omega) layout.room
  have ay := bill.layout layout.cells layout.start
  rcases result with ⟨changed,dst,get,ready,through,copy,-⟩ | ⟨reason,dst,get,stop⟩
  · simp only [get,copy,uncurry,eval.query.astep.lists.allocated,bind_ok,spec_ok]
    exact .granted ay ready through rfl
  · simp only [get,uncurry,eval.query.astep.lists.allocated,bind_ok,from_halt,spec_ok]
    exact .stopped pass ay stop rfl

end Lemma.Ir.Execution
