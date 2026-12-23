module

public import Proofs.Query.RustAStepGiven
public import Proofs.Query.RustAStepAndOr
public import Proofs.Query.RustSearchFoldRule
public import Proofs.Query.RustSearchProject
public import Proofs.Query.RustLists1BodySpec
public import Proofs.Query.RustLists2KeyedSpec
public import Proofs.Query.WorldForce
public import Proofs.Apply.Size
public import Proofs.Steps.StepName

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Classical

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Lemma.Link.QuerySearch Lemma.Link.Follow Lemma.Link.WorldEnsure

variable {w : Late.World} {A : Annotations} {ctx : eval.context.Ctx} {rr : eval.query.astep.ReadReps}
  {heap : eval.heap.Heap} {gv : List Place} {R : Place → ARec} {place : eval.outcome.Place}
  {π : Place} {more : alloc.vec.Vec eval.outcome.Place}


open eval.query.astep

theorem forall₂_ids {nodes : List ir.program.Node} {v : alloc.vec.Vec Usize} {es : List Expr}
    (he : List.Forall₂ (ExprRep nodes) (ids v) es) :
    List.Forall₂ (ExprRep nodes) ((alloc.vec.Vec.deref v).val.map (·.val)) es := by
  simpa [ids, alloc.vec.Vec.deref] using he

/-- The selected expression slice is independent of the allocation host.
A size reads the row of this instance's own definition. -/
theorem fold_source (P : RepsAt w A ⟨ctx,rr⟩ heap gv R)
    (Q : PlaceAt w A ctx.program.exprs.nodes.val heap place π)
    {n : ir.program.Node} (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some n)
    {πs : List Place} (hfo : foldOperands w.ctx π = some πs) :
    ∃ src : Slice Usize, src.val.length = πs.length ∧
      (∀ {M : Type} (buf : plan.premises.TableBuffer M eval.outcome.Place) (st : M),
        try_fold_operands buf ctx heap place n st = fold_places buf place.frame src st) ∧
      (eval.reads.places_of place.frame src ⦃ r =>
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) r.val πs ⦄) := by
  obtain ⟨hf,hx⟩ := Q.rep
  obtain ⟨Φ,x⟩ := π
  cases hx with
  | prim h he =>
    rw [h] at hn
    cases hn
    simp only [foldOperands,Option.some.injEq] at hfo
    subst hfo
    have eq := (forall₂_ids he).length_eq
    refine ⟨_,?_,fun _ _ => rfl,Lists.places_of_rep place.frame Φ _ _ hf (forall₂_ids he)⟩
    simpa using eq
  | violate h hg he ht =>
    rw [h] at hn
    cases hn
    simp only [foldOperands,Option.some.injEq] at hfo
    subst hfo
    have eq := (forall₂_ids he).length_eq
    refine ⟨_,?_,fun _ _ => rfl,Lists.places_of_rep place.frame Φ _ _ hf (forall₂_ids he)⟩
    simpa using eq
  | @range _ a b _ _ h ha hb =>
    rw [h] at hn
    cases hn
    simp only [foldOperands,Option.some.injEq] at hfo
    subst hfo
    exact ⟨Array.to_slice (Array.make 2#usize [ a, b ]),rfl,fun _ _ => by simp only [try_fold_operands,lift,bind_ok],
      Lists.places_of_rep place.frame Φ (Array.to_slice (Array.make 2#usize [ a, b ])) [_, _] hf (by exact .cons ha (.cons hb .nil))⟩
  | @member _ a b _ _ h ha hb =>
    rw [h] at hn
    cases hn
    simp only [foldOperands,Option.some.injEq] at hfo
    subst hfo
    exact ⟨Array.to_slice (Array.make 2#usize [ a, b ]),rfl,fun _ _ => by simp only [try_fold_operands,lift,bind_ok],
      Lists.places_of_rep place.frame Φ (Array.to_slice (Array.make 2#usize [ a, b ])) [_, _] hf (by exact .cons ha (.cons hb .nil))⟩
  | @lower _ a _ h ha =>
    rw [h] at hn
    cases hn
    simp only [foldOperands,Option.some.injEq] at hfo
    subst hfo
    exact ⟨Array.to_slice (Array.make 1#usize [ a ]),rfl,fun _ _ => by simp only [try_fold_operands,lift,bind_ok],
      Lists.places_of_rep place.frame Φ (Array.to_slice (Array.make 1#usize [ a ])) [_] hf (by exact .cons ha .nil)⟩
  | @upper _ a _ h ha =>
    rw [h] at hn
    cases hn
    simp only [foldOperands,Option.some.injEq] at hfo
    subst hfo
    exact ⟨Array.to_slice (Array.make 1#usize [ a ]),rfl,fun _ _ => by simp only [try_fold_operands,lift,bind_ok],
      Lists.places_of_rep place.frame Φ (Array.to_slice (Array.make 1#usize [ a ])) [_] hf (by exact .cons ha .nil)⟩
  | @sizeOf _ mU uU ml ul h hm hu =>
    rw [h] at hn
    cases hn
    obtain ⟨b, hb, hbs⟩ := s1_spec_exists (Apply.is_size_frame_spec hf)
    have hbt : b = true := hbs.mpr (Q.size _ _ rfl).1
    subst hbt
    obtain ⟨j, hfi, hjI⟩ := s1_frame_inst heap hf
    obtain ⟨d, hdef, hd⟩ := s1_inst_def heap hjI
    obtain ⟨r, hr, hr1, hr2⟩ := s1_spec_exists
      (Apply.size_row_char P.env.ctxRep.1 P.env.wf.2.2.2.2 d mU uU)
    simp only [foldOperands] at hfo
    obtain ⟨D, hD, hfo⟩ := Option.bind_eq_some_iff.mp hfo
    obtain ⟨e, he, hfo⟩ := Option.map_eq_some_iff.mp hfo
    subst hfo
    have hDd : w.ctx.prog.definitions[d.val]? = some D := by rw [hd.1]; exact hD
    obtain ⟨i, rfl⟩ := hr2 D e hDd (by rw [hm.1, hu.1]; exact he)
    obtain ⟨D', e', hD', he', hee⟩ := hr1 i rfl
    rw [hDd] at hD'
    cases hD'
    have hee' : e' = e := by
      rw [hm.1, hu.1] at he'
      exact Option.some.inj (he'.symm.trans he)
    subst hee'
    refine ⟨Array.to_slice (Array.make 1#usize [ i ]),rfl,?_,
      Lists.places_of_rep place.frame Φ (Array.to_slice (Array.make 1#usize [ i ])) [_] hf (by exact .cons hee .nil)⟩
    intro M buf st
    simp only [try_fold_operands,hb,massert,↓reduceIte,hfi,hdef,hr,lift,bind_ok]
  | _ => simp [foldOperands] at hfo

theorem direct_fold_places (frame : Usize) (src : Slice Usize) :
    fold_places (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer eval.outcome.Place)
      frame src () = (do
        let v ← eval.reads.places_of frame src
        ok (.Ok (some v),())) := by
  simp only [fold_places,plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,
    uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,eval.reads.places_of]

/-- Non-fold nodes return without invoking the storage host. -/
theorem no_fold_source (Q : PlaceAt w A ctx.program.exprs.nodes.val heap place π)
    {n : ir.program.Node} (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some n)
    (noneFound : foldOperands w.ctx π = none)
    {M : Type} (buf : plan.premises.TableBuffer M eval.outcome.Place) (st : M) :
    try_fold_operands buf ctx heap place n st = ok (.Ok none,st) := by
  obtain ⟨Φ,x⟩ := π
  obtain ⟨_,hx⟩ := Q.rep
  cases hx <;> (rename (_[_]? = some _) => h; rw [h] at hn; cases hn) <;>
    first | rfl | simp [foldOperands] at noneFound
  obtain ⟨_,d,e,hd,he⟩ := Q.size _ _ rfl
  simp [hd,he] at noneFound

theorem direct_fold_source (P : RepsAt w A ⟨ctx,rr⟩ heap gv R)
    (Q : PlaceAt w A ctx.program.exprs.nodes.val heap place π)
    {n : ir.program.Node} (hn : ctx.program.exprs.nodes.val[place.expr.val]? = some n)
    {πs : List Place} (hfo : foldOperands w.ctx π = some πs) :
    ∃ ops, try_fold_operands
        (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer eval.outcome.Place)
        ctx heap place n () = ok (.Ok (some ops),()) ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) ops.val πs := by
  obtain ⟨src,_,call,post⟩ := fold_source P Q hn hfo
  obtain ⟨v,hv,rep⟩ := spec_imp_exists post
  exact ⟨v,by rw [call,direct_fold_places,hv,bind_ok],rep⟩

end Lemma.Link.QueryAStep
