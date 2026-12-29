module
public import Proofs.Query.KeyBatchScan
@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family

variable {w : Late.World} {A : Annotations} {look : eval.query.astep.Look} {place : eval.outcome.Place}
  {lI : Usize} {heap : eval.heap.Heap} {gv : List Place} {R : Place → ARec}
  {more : alloc.vec.Vec eval.outcome.Place} {Φ : Ir.Frame} {x l : Expr} {b : Bool}

open Classical Lemma.eval.query.astep Lemma.plan.occurrences.Direct.Insts

variable {M : Type} {buf : SearchBuffer M} {frames : eval.cells.FrameBuffer M}
    {live : M → Prop} {denied : M → eval.storage.Stop → Prop} {state : M}
    {budget : Nat} {h : eval.heap.Heap} {π σ : Place}

theorem KeyCalls.suspend {rows : eval.cells.RowBuffer M} {step : SearchStep M}
    {reps : plan.typing.Slot M eval.query.table.Rep} {entries : plan.typing.Slot M eval.outcome.Entry}
    {cost : Nat} {v : Value} {ts : List Thunk} {id : Usize} {p : eval.outcome.Place}
    (calls : KeyCalls buf step rows frames reps entries live denied w A look heap gv R
      place Φ x l more cost budget)
    (F : FamWorld w A) (P : RepsAt w A look heap gv R)
    (Q : PlaceAt w A look.ctx.program.exprs.nodes.val heap place ⟨Φ,x⟩)
    (hx : x = .unique l ∨ x = .index l) (hl : (⟨Φ,l⟩ : Place) ∈ gv)
    (fixed : ¬ Late.MayBePresent w ⟨Φ,l⟩) (may : Late.MayOut w ⟨Φ,l⟩ (.val v))
    (hv : ValueRep look.ctx.program.exprs.nodes.val heap id.val v) (list : v.asList? = some ts)
    (kept : Kept look.ctx.program.exprs.nodes.val heap h)
    (growth : h.cells.val.length ≤ heap.cells.val.length + budget)
    (active : live state) (hmore : more.val.length ≤ heapRoom)
    (err : AskErr look.ctx.program.exprs.nodes.val w A gv ⟨Φ,x⟩ h more more (.Need p)) :
    lists.request_row_keys frames buf.tableIndexBufferInst buf.plantypingSlotSelfPlaceInst
      h look id p more state ⦃ r =>
      (live r.2.2.2 ∧ lists.request_row_keys Lemma_irEvalCellsFrameBuffer directIds
        (Lemma_irPlanTypingSlot eval.outcome.Place) h look id p more () = ok (r.1,r.2.1,r.2.2.1,()) ∧
        Kept look.ctx.program.exprs.nodes.val heap r.2.1 ∧
        AskErr look.ctx.program.exprs.nodes.val w A gv ⟨Φ,x⟩ r.2.1 more r.2.2.1 (match r.1 with | .Ok _ => .Need p | .Err e => e)) ∨
      ∃ reason, r.1 = .Err (.Stop reason) ∧ denied r.2.2.2 reason ⦄ := by
  have two : 2 ≤ Usize.max := by scalar_tac
  have fit := calls.fits v ts id hl fixed may hv list
  have small := asList_len_of_small P.env.small hv list
  have charge := calls.bound (.ready (.bool true)) (by simp [Thunk.reads])
  simp only [elemVals,List.length_singleton,Nat.one_mul] at charge
  have keys : ∀ j, Thunk.ready (.inst j) ∈ ts →
      ∃ ps, keyPlaces w.ctx.prog j = some ps ∧ ∀ ρ ∈ ps, Wanted w A ⟨Φ,x⟩ ρ := by
    intro j mem
    have forced : Late.ForceOut w (.ready (.inst j)) (.val (.inst j)) := forceOut_ready_iff.mpr rfl
    obtain ⟨ps,key⟩ := keyed_inst_keys F hx Q.good may list mem forced
    exact ⟨ps,key,fun _ h => wanted_key F hx Q.good (P.goods _ hl) fixed may list mem forced key h⟩
  generalize eq : lists.request_row_keys Lemma_irEvalCellsFrameBuffer directIds
    (Lemma_irPlanTypingSlot eval.outcome.Place) h look id p more () = direct
  unfold lists.request_row_keys at eq ⊢
  cases hv <;> simp [Value.asList?] at list
  case keyed cell =>
    rw [given_index_cell h id _ (kept.1.cell cell),bind_ok] at eq ⊢
    exact (spec_ok _).mpr (.inl ⟨active,eq.symm,kept,err⟩)
  case list span items inside rel cell =>
    subst list
    rw [given_index_cell h id _ (kept.1.cell cell),bind_ok] at eq ⊢
    obtain ⟨σ,rs,tl,hp,_,_,_,ask⟩ := err
    have wanted := ask σ (.head _)
    obtain ⟨mid,⟨g,create,ready,blank⟩ | ⟨reason,no,stop⟩⟩ := calls.blank state active
    case inr =>
      simp only [no,uncurry,bind_ok,lists.allocated,QueryWorld.branch_err',QueryWorld.from_residual_err',spec_ok]
      exact .inr ⟨reason,rfl,stop⟩
    obtain ⟨g0,empty,rep⟩ := spec_imp_exists (gathered_new_spec look.ctx.program.exprs.nodes.val h)
    cases ok_injective (empty.symm.trans blank)
    obtain ⟨next,⟨dst,save,alive,read⟩ | ⟨reason,discard,no,stop⟩⟩ :=
      calls.batch.seed mid h g p σ ready kept.2.1 rep hp
    case inr =>
      simp only [create,no,uncurry,bind_ok,lists.allocated,QueryWorld.branch_ok',QueryWorld.branch_err',
        QueryWorld.from_residual_err',spec_ok]
      exact .inr ⟨reason,rfl,stop⟩
    obtain ⟨dst',call,seen,_⟩ := spec_imp_exists
      (gathered_read_spec P.env.wf.1.1 kept.2.1 rep hp two)
    cases ok_injective (call.symm.trans read)
    simp only [List.not_mem_nil,↓reduceIte,List.nil_append] at seen
    simp only [create,save,uncurry,bind_ok,lists.allocated,QueryWorld.branch_ok']
    simp only [direct_gather,direct_read,empty,call,uncurry,bind_ok,lists.allocated,QueryWorld.branch_ok'] at eq
    rw [← eq]
    refine spec_mono (calls.batch.scan P alive inside rel small hmore ((Nat.mul_le_mul_left _ charge).trans fit)
      kept growth seen wanted keys) ?_
    rintro r (⟨alive,call,ext,e,he,post⟩ | refusal)
    · exact .inl ⟨alive,call,ext,by rw [he]; exact post⟩
    · exact .inr refusal

end Lemma.Link.QueryLists
