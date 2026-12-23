module
public import Proofs.Query.BodyPayment
public import Proofs.Query.RustLists1BodySpec

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch Lemma.eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.Lists
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Link.WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {place word entry stride cell header thunk flag item : Usize}
    {bound : Nat} {h : heap.Heap} {w : Late.World} {A : Annotations} {a : lists.At}
    {R : Place → ARec} {seen rs : List Place} {Φ : Ir.Frame} {x l e : Expr} {vI eI : Usize}
    {v : Value} {ts : List Thunk} {g : Gathered} {Ag : ARep} {any : Bool}
    {T : Outcome → Prop}

set_option maxHeartbeats 1300000 in
theorem BodyEnded.mono {r : BodyReturn M} {p q : BodyPostcondition}
    (entry : BodyEnded m live prior p r)
    (change : ∀ answer, p answer → q answer) : BodyEnded m live prior q r := by
  obtain ⟨xs,ax,⟨alive,paid,post⟩ | refusal⟩ := entry
  · exact ⟨xs,ax,.inl ⟨alive,paid,change _ post⟩⟩
  · exact ⟨xs,ax,.inr refusal⟩

/-- Only the pinned list needs a row budget. An empty set of lists does
    not visit a row, even when the list expression gave a violation. -/
theorem checked_body_batch {look : Look} {loc : outcome.Place} {lI : Usize}
    {val : query.table.Rep} {vs : Slice Usize} {more : MorePlaces}
    (host : storage.Storage M)
    (P : RepsAt w A look h seen R)
    (Q : PlaceAt w A look.ctx.program.exprs.nodes.val h loc ⟨Φ,x⟩)
    (hl : ExprRep look.ctx.program.exprs.nodes.val lI.val l) (hX : ListBody x l e)
    (hval : RepRep look.ctx.program.exprs.nodes.val h val (R ⟨Φ,l⟩).rep)
    (hρl : (⟨Φ,l⟩ : Place) ∈ seen)
    (hnt : ¬ Late.MayBePresent w ⟨Φ,l⟩) (hch : ¬ w.Changes ⟨Φ,l⟩)
    (hpu : ∀ o o', Late.MayOut w ⟨Φ,l⟩ o → Late.MayOut w ⟨Φ,l⟩ o' → o = o')
    (init : BatchReady look.ctx.program.exprs.nodes.val w h ⟨Φ,l⟩ g)
    (hv : val.lists = ok vs)
    (hc : h.cells.val.length ≤ heapRoom) (reads : g.reads.val.length ≤ heapRoom)
    (here : live state prior) (paid : Passed m prior)
    (row : ∀ id v ts Ag any,
      ListAt w A ⟨look.ctx,look,loc,{loc with expr := lI}⟩ h seen R Φ x l id v ts →
      GatheredRep look.ctx.program.exprs.nodes.val h g Ag [] any →
      Exact (Clo (Union (fun _ => False) (NoneOut w ⟨Φ,l⟩))) Ag → Ag.size = 0 →
      lists.over_list (steps_lists.FindBuffer.Blanket host) (SearchBuffer.Blanket host)
        (SearchStep.Blanket host) (plan.typing.Slot.Blanket query.table.Rep host)
        (plan.typing.Slot.Blanket Bool host) (plan.typing.Slot.Blanket Candidate host)
        h ⟨look.ctx,look,loc,{loc with expr := lI}⟩ id g more state ⦃ BodyEnded m live prior
        (fun r => Lemma.Size.directOver h ⟨look.ctx,look,loc,{loc with expr := lI}⟩ id g more = ok r ∧
          OverPost look.ctx.program.exprs.nodes.val w A h seen ⟨Φ,x⟩ []
          (Union (fun _ => False) (NoneOut w ⟨Φ,l⟩)) more r) ⦄) :
    lists.over_lists (steps_lists.FindBuffer.Blanket host) (SearchBuffer.Blanket host)
        (SearchStep.Blanket host) (plan.typing.Slot.Blanket query.table.Rep host)
        (plan.typing.Slot.Blanket Bool host) (plan.typing.Slot.Blanket Candidate host)
        h ⟨look.ctx,look,loc,{loc with expr := lI}⟩ vs g more state ⦃ BodyEnded m live prior
        (fun result => Lemma.Size.directBatch h ⟨look.ctx,look,loc,{loc with expr := lI}⟩ vs g more = ok result ∧
      BatchPost look.ctx.program.exprs.nodes.val w A h seen ⟨Φ,x⟩ more result) ⦄ := by
  have replay : ∀ answer, ((vs.val = [] ∧ (.Ok (),h,g,more) = (answer : ORes)) ∨
      ∃ id, vs.val = [id] ∧ Lemma.Size.directOver h ⟨look.ctx,look,loc,{loc with expr := lI}⟩ id g more =
        ok answer) → Lemma.Size.directBatch h ⟨look.ctx,look,loc,{loc with expr := lI}⟩ vs g more =
          ok answer := by
    intro answer run
    have result := over_lists_spec (Q := fun r => r = answer) h
      ⟨look.ctx,look,loc,{loc with expr := lI}⟩ vs g more (by omega) (by
        rcases run with empty | ⟨id,one,call⟩
        · exact .inl empty
        · exact .inr ⟨id,one,fun _ _ => by rw [call,spec_ok]⟩)
    obtain ⟨r,eq,rfl⟩ := spec_imp_exists result
    exact eq
  refine over_lists_with_storage (Q := fun r next => BodyEnded m live prior
    (fun result => Lemma.Size.directBatch h ⟨look.ctx,look,loc,{loc with expr := lI}⟩ vs g more = ok result ∧
      BatchPost look.ctx.program.exprs.nodes.val w A h seen ⟨Φ,x⟩ more result)
    (r.1,r.2.1,r.2.2.1,r.2.2.2,next)) _ _ _ _ _ (by omega) ?_
  rcases batch_cases (more := more) P Q val g hl hX hval hρl hnt hch hpu init hv with
    empty | ⟨id,one,run⟩
  · exact .inl ⟨empty.1,BodyEnded.now here paid ⟨replay _ (.inl ⟨empty.1,rfl⟩),empty.2⟩⟩
  refine .inr ⟨id,one,fun cap _ => ?_⟩
  obtain ⟨v,ts,Ag,any,atList,valid,exactC,small,finish⟩ := run cap
  exact spec_mono (row id v ts Ag any atList valid exactC small)
    (fun _ stop => stop.mono fun answer par => ⟨replay answer (.inr ⟨id,one,par.1⟩),finish _ par.2⟩)

end Lemma.Ir.Execution
