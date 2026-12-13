module
public import Proofs.Query.SearchLaunch
public import Proofs.Query.QueryAStepEwNode

/-! The represented operator selects its two operands. The typed memo supplies the fold side condition on the actual successful reads. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Link Lemma.Proofs
open Lemma.eval.steps_lists Lemma.eval.steps Lemma.eval.lists

namespace Lemma.Machine.GlobalBytes

open Lemma.Ir Lemma.Ir.QueryDepthW Lemma.Link.QueryAStep

def FoldTypes (kind : eval.steps_lists.Kind) (xs : List Value) : Prop :=
  match kind with
  | .Sum ty => ∃ T, ElemRep ty T ∧ Lists.FoldSide .add T xs
  | .Product => ∃ T, Lists.FoldSide .mul T xs
  | _ => True

def ElementInput (ctx : eval.context.Ctx) (h : eval.heap.Heap) (m : eval.outcome.Memo)
    (p : eval.outcome.Place) (l e : Usize) (kind : eval.steps_lists.Kind) :=
  ∃ c L es Φ op a b, StepEnv ctx h c L m es ∧
    PlaceRep ctx.program.exprs.nodes.val h p ⟨Φ,op⟩ ∧ ExprRep ctx.program.exprs.nodes.val l.val a ∧
    ExprRep ctx.program.exprs.nodes.val e.val b ∧
    ∀ x ts os xs, Memo.ofEntries es ⟨Φ,a⟩ = some (.val x) → x.asList? = some ts →
      Gets (Memo.ofEntries es) (elementPlaces op Φ ts b) os →
      os.mapM Outcome.value? = some xs → FoldTypes kind xs

def InputsOf (ctx : eval.context.Ctx) (h : eval.heap.Heap) (m : eval.outcome.Memo)
    (p : eval.outcome.Place) : ir.program.Node → Prop
  | .Filter l e => ElementInput ctx h m p l e .Filter
  | .Sort l e _ => ∀ desc, ElementInput ctx h m p l e (.Sort desc)
  | .Sum l e ty => ElementInput ctx h m p l e (.Sum ty)
  | .Product l e => ElementInput ctx h m p l e .Product
  | _ => True

theorem inputsOf {ctx h m p n} (ready : BodyInput ctx p h m)
    (slot : ctx.program.exprs.nodes.val[p.expr.val]? = some n) : InputsOf ctx h m p n := by
  obtain ⟨w,A,L,es,Φ,x,env,⟨frame,expr⟩,hyp,good,typed⟩ := ready
  obtain ⟨d,Γ,ns,a,site⟩ := Family.good_placeTyW good
  have found : ∃ k, ctx.program.exprs.nodes.val[p.expr.val]? = some k ∧ InputsOf ctx h m p k := by
    clear slot
    cases expr with
    | filter get left right =>
      exact ⟨_,get,_,_,_,Φ,_,_,_,env,⟨frame,.filter get left right⟩,left,right,fun _ _ _ _ _ _ _ _ => trivial⟩
    | sort get left right =>
      refine ⟨_,get,fun desc => ?_⟩
      exact ⟨_,_,_,Φ,_,_,_,env,⟨frame,.sort get left right⟩,left,right,fun _ _ _ _ _ _ _ _ => trivial⟩
    | sum get left right ty =>
      refine ⟨_,get,_,_,_,Φ,_,_,_,env,⟨frame,.sum get left right ty⟩,left,right,?_⟩
      intro v ts os xs fixed list reads values
      exact ⟨_,ty,TS.side_sum hyp typed site v ts os xs fixed list reads values⟩
    | product get left right =>
      exact ⟨_,get,_,_,_,Φ,_,_,_,env,⟨frame,.product get left right⟩,left,right,TS.side_product hyp typed site⟩
    | _ => refine ⟨_,by assumption,?_⟩; simp [InputsOf]
  obtain ⟨k,get,facts⟩ := found
  cases Option.some.inj (get.symm.trans slot)
  exact facts

end Lemma.Machine.GlobalBytes
