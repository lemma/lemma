module
public import Proofs.ExecutionItemPass

/-! A percentage and a percentage interval have no place reads.
Each item, including one reporting a conversion failure, reproduces
its original outcome and heap identifier on the collection pass. -/

@[expose] public section
open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution
open Lemma.eval PlanRoom Lists Lemma.Machine

inductive RatioItem : Elem → Prop where
  | scalar : RatioItem (.measure .ratio)
  | interval : RatioItem (.range (.measure .ratio))

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {ctx : context.Ctx} {c : Ctx} {memo : outcome.Memo} {e : ir.syntax.Elem}
    {bound : Nat} {f i d l : Usize} {items : alloc.vec.Vec Usize}

theorem StrictHost.ratio_item (b : StrictHost host m live) (width : m.bits = Usize.numBits) :
    ItemDelivery host m live ctx c memo f i d l e items bound RatioItem ratioReader
      (gvrSup f i d l e) id := by
  intro state prior h here paid data known room small u mem
  obtain ⟨⟨es,model⟩,few,Φ,label,E,ind,typed,source,member,each⟩ := data
  obtain ⟨value,rep,shape,_⟩ := each u mem
  have stable {o : outcome.Outcome} {dst : heap.Heap}
      (item : ItemResult ctx h memo known (gvrSup f i d l e) e u o dst (itemCells e))
      (after : heap.Heap) (ext : HeapExtends dst after) (valid : WfHeap ctx.program.exprs.nodes.val after) :=
    gv_reads_elem_stable ctx h dst after c memo memo es es known _ e u Φ Φ.instance
      label (.list E) E value _ _ model (sizeNodes_of_program model.1.2.2.2) member source typed
      rep (by cases ind <;> trivial) item.read ext
      (ga_stepEnv_ext model (heapExtends_trans item.grows.1 ext) valid) (List.prefix_refl _)
  cases ind with
  | scalar =>
    have et : e = .Measure .Ratio := by
      cases e <;> try contradiction
      rename_i m
      cases m <;> first | rfl | contradiction
    subst e
    cases shape with
    | ratio fit =>
      cases rep with
      | @ratio _ r unit _ get wf val =>
        have good := Rational.valid_iff.mpr ⟨wf,by rw [val]; exact fit⟩
        obtain ⟨o,dst,x,direct,ext,charge,small',valid,represented,_⟩ :=
          gvr_ratio (u := unit) gvRatioUnitSize_proof model source good rfl (by omega) few
        obtain ⟨check,test,iff⟩ := rationals_fits_ok wf
        obtain rfl := iff.mpr (Rational.valid_iff.mp good).2
        have item : ItemResult ctx h memo known (gvrSup f i d l (.Measure .Ratio))
            (.Measure .Ratio) u o dst 11 := by
          refine ⟨?_,⟨ext,valid,charge,fun _ => small'⟩,x,represented⟩
          simp [given.reads_elem,vec_index_ok get,given.leaf_type,given.reads_leaf,given.shape_leaf,
            given.try_shape_leaf,given.direct_shape,test,direct,uncurry,
            core.result.Result.Insts.CoreOpsTry.branch]
        obtain ⟨_,cost,next,answer⟩ := b.supplied_ratio width here paid
          model.1 model.2.1 source.1 (by omega) good direct
        refine ⟨_,get,_,.ratio (.scalar (by omega) cost),next,?_⟩
        rcases answer with ⟨call,rest⟩ | failed
        · exact .inl ⟨o,dst,call,item,stable item,rest⟩
        · exact .inr failed
  | interval =>
    have et : e = .Range (.Measure .Ratio) := by
      cases e <;> try contradiction
      rename_i range
      cases range <;> try contradiction
      rename_i m
      cases m <;> first | rfl | contradiction
    subst e
    have pair : ∃ a b, ctx.request.values.val[u.val]? = some (.Range a b) := by
      cases shape
      cases rep with
      | range get => exact ⟨_,_,get⟩
    obtain ⟨a,d',get⟩ := pair
    change h.cells.val.length + 23 + 2 ≤ bound at small
    obtain ⟨o,dst,_,direct,grows,value',_,cost,next,answer⟩ :=
      b.ratio_interval (bound := bound) width here paid model source few room
        (by omega) rep shape get known
    have item : ItemResult ctx h memo known (gvrSup f i d l (.Range (.Measure .Ratio)))
        (.Range (.Measure .Ratio)) u o dst 23 := ⟨direct,grows,value'⟩
    refine ⟨_,get,_,.ratio (.interval le_rfl cost),next,?_⟩
    rcases answer with ⟨call,rest⟩ | failed
    · exact .inl ⟨o,dst,call,item,stable item,rest⟩
    · exact .inr failed

end Lemma.Ir.Execution
