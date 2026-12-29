module
public import Proofs.Query.KeyDirectSpec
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

theorem readsAdd_first (σ : Place) (tail ps : List Place) :
    ∃ ys, readsAdd (σ :: tail) ps = σ :: ys := by
  induction ps generalizing tail with
  | nil => exact ⟨tail,rfl⟩
  | cons p ps ih =>
    rw [readsAdd]
    split
    · exact ih tail
    · exact ih (tail ++ [p])

theorem BatchCalls.enqueue (calls : BatchCalls buf frames live denied look heap more budget)
    (P : RepsAt w A look h gv R) (active : live state)
    {g : Gathered} {rs : List Place}
    (seen : GatheredRep look.ctx.program.exprs.nodes.val h g ARep.empty (σ :: rs) false)
    (missing : σ ∉ gv) (wanted : ∀ ρ ∈ σ :: rs, Wanted w A π ρ)
    (small : rs.length ≤ budget) (room : more.val.length + (σ :: rs).length ≤ Usize.max) :
    try_need_all buf.plantypingSlotSelfPlaceInst look.reps (alloc.vec.Vec.deref g.reads) more state ⦃ r =>
      (live r.2.2 ∧ try_need_all (Lemma_irPlanTypingSlot eval.outcome.Place) look.reps
        (alloc.vec.Vec.deref g.reads) more () = ok (r.1,r.2.1,()) ∧
        ∃ e, r.1 = .Err e ∧ AskErr look.ctx.program.exprs.nodes.val w A gv π h more r.2.1 e) ∨
      ∃ reason, r.1 = .Err (.Stop reason) ∧ denied r.2.2 reason ⦄ := by
  have rep : List.Forall₂ (PlaceRep look.ctx.program.exprs.nodes.val h)
      (alloc.vec.Vec.deref g.reads).val (σ :: rs) := by rw [deref_val]; exact seen.2.1.1
  refine spec_mono (projection_misses _ P.env.wf.1.1 P.env.wf.2.2.1 P.reps rep more room
    live denied ?_ state active) ?_
  · intro s v p dst valid len
    rw [← rep.length_eq] at len
    exact calls.queue s _ valid (by rw [rep.length_eq,List.length_cons]; omega) v p dst len
  rintro ⟨result,out,next⟩ (⟨alive,eq,miss,reps,_,need,_,write⟩ | refusal)
  case inr => exact .inr refusal
  have nd := seen.2.1.2.1.filter (fun ρ => decide (ρ ∉ gv))
  simp only [List.filter_cons,decide_eq_true missing,ite_true] at reps nd
  obtain ⟨p,tl,place,tail,rfl⟩ := List.forall₂_cons_right_iff.mp reps
  refine .inl ⟨alive,eq,.Need p,(need p).mpr rfl,σ,_,tl,place,write,tail,nd,?_⟩
  intro ρ mem
  rcases List.mem_cons.mp mem with rfl | m
  · exact ⟨missing,wanted _ (by simp)⟩
  obtain ⟨m,absent⟩ := List.mem_filter.mp m
  exact ⟨of_decide_eq_true absent,wanted _ (.tail _ m)⟩

/-- Interning frames does not change the row selected by the next index. -/
theorem batch_pick {nodes : List ir.program.Node} {span : eval.heap.Span} {ts : List Thunk}
    (inside : SpanIn heap.ids.val span)
    (rows : List.Forall₂ (ThunkRep nodes heap) (spanIds heap span) ts)
    (ext : HeapExtends heap h) {i : Usize} (lt : i < span.len) :
    ∃ (sl : Slice Usize) (id : Usize), h.ids_of span = ok sl ∧
      Slice.index_usize sl i = ok id ∧
      ((∃ p, eval.reads.thunk_read h id = ok (.Err p)) ∨
       ∃ val inst, eval.reads.thunk_read h id = ok (.Ok val) ∧
         eval.cells.instance_of_value h val = ok inst ∧
         ∀ k, inst = some k → ∃ j, InstanceRep nodes h k.val j ∧ Thunk.ready (.inst j) ∈ ts) := by
  obtain ⟨sl,ids,eq⟩ := spec_imp_exists (ids_of_spec heap span inside)
  have length : i.val < sl.val.length := by rw [eq,spanOf_length inside]; exact lt
  have rep : List.Forall₂ (fun (t : Usize) u => ThunkRep nodes heap t.val u) sl.val ts := by
    rwa [eq,← List.forall₂_map_left_iff]
  obtain ⟨t,mem,ht⟩ := Lemma.Ir.forall₂_getElem? rep (List.getElem?_eq_getElem length)
  have current := thunkRep_mono (nodesMono_refl _) ext ht
  refine ⟨sl,_,ids_of_extend ext ids,slice_index_ok (List.getElem?_eq_getElem length),?_⟩
  cases t with
  | pending e Ψ =>
    obtain ⟨_,read,p,rfl,_⟩ := spec_imp_exists (thunk_read_pending current)
    exact .inl ⟨p,read⟩
  | ready u =>
    obtain ⟨_,read,v,rfl,value⟩ := spec_imp_exists (thunk_read_ready current)
    obtain ⟨inst,get,post⟩ := spec_imp_exists (kd_instance_of_value_spec h v u value)
    refine .inr ⟨v,inst,read,get,?_⟩
    rintro k rfl
    cases u <;> cases post
    exact ⟨_,by grind,List.mem_of_getElem? mem⟩

end Lemma.Link.QueryLists
