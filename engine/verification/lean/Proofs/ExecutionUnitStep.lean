module
public import Proofs.ExecutionUnitFinish

/-! Every unit expression starts with four columns and its ordered reads.
A missing instance suspends before the size walk begins. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom F1

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {ctx : context.Ctx} {h out : heap.Heap} {c : Ctx}
    {memo : outcome.Memo} {es : List Entry} {p : outcome.Place} {Φ : Frame}
    {fl : List (Expr × Nat × Nat × Int)} {factors : Slice ir.program.Factor}
    {result : outcome.Stepped}

theorem UnitColumnWrites.more {n k ws} (bill : UnitColumnWrites n k ws) :
    UnitColumnWrites n (k + 1) ws := by
  induction bill with
  | none => exact .none
  | column small _ ih => exact .column small ih

theorem UnitColumnWrites.last {n k ws stride} (bill : UnitColumnWrites n k ws)
    (small : stride ≤ 16) : UnitColumnWrites n (k + 1) (ws ++ freshEvents n stride) := by
  induction bill with
  | none =>
    rw [List.nil_append]
    simpa using UnitColumnWrites.column small (UnitColumnWrites.none (n := n) (k := _))
  | column size _ ih =>
    rw [List.append_assoc]
    exact .column size ih

theorem StrictHost.unit_step (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : StepEnvCore ctx h c memo es)
    (stored : Lists.MemoReads ctx.program.exprs.nodes.val h memo es)
    (frame : FrameRep ctx.program.exprs.nodes.val h p.frame.val Φ)
    (side : StepSide c (Memo.ofEntries es) ⟨Φ,.unit fl⟩)
    (rep : FactorsRep ctx.program.exprs.nodes.val factors.val fl)
    (room : HeapStepRoom h) (parts : fl.length ≤ stepRoom)
    (ordinary : steps.step_unit ctx h memo p factors = ok (result,out)) :
    let call := steps.try_step_unit host ctx h memo p factors state
    ∃ writes, UnitCost m.bits h.cells.val.length factors.val.length 0 writes ∧ ∃ next,
      (call = ok (.Ok result,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, call = ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap ctx.program.exprs.nodes.val partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  dsimp only
  have valid := env.2.1.2.2.1
  have rel := Apply.factors_forall₂ rep
  have count := rel.length_eq
  obtain ⟨⟨exprs,names,exps,measures⟩,columns,exprVals,nameVals,expVals,measureVals⟩ := s1_spec_exists
    (Apply.unit_loop0_spec factors (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize (by simp) (by simp [alloc.vec.Vec.new])
      (by simp [alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.new]))
  have cols : steps.unit_columns factors (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) = ok (exprs,names,exps,measures) := columns
  obtain ⟨ws,cost,s,call⟩ := b.unit_columns width here paid cols
  rw [Slice.len_val] at cost
  rcases call with ⟨checked,active,grants⟩ | ⟨why,checked,stop⟩
  case inr =>
    refine ⟨_,.operandsOnly cost.more,s,.inr ⟨why,h,?_,heapExtends_refl _,valid,stop⟩⟩
    simp [steps.try_step_unit,checked,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  simp only [steps.try_step_unit,checked,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨t,start⟩ := fresh_column b.places width active grants exprs.len
  have len : exprs.len.val = factors.val.length := by simp [exprVals]
  rw [len] at start
  have first : UnitCost m.bits h.cells.val.length factors.val.length 0
      (ws ++ freshEvents factors.val.length b.place.val) := .operandsOnly (cost.last b.placeSize)
  rcases start with ⟨fill,liveT,passT⟩ | ⟨why,fill,stop⟩
  case inr =>
    refine ⟨_,first,t,.inr ⟨why,h,?_,heapExtends_refl _,valid,by rwa [← List.append_assoc]⟩⟩
    simp [fill,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  have exprRep : List.Forall₂ (fun (x : Usize) (e : Expr) =>
      ExprRep ctx.program.exprs.nodes.val x.val e) exprs.deref.val (fl.map (·.1)) := by
    rw [deref_val,exprVals]
    exact Apply.forall₂_map_imp _ _ (fun f x hr => hr.1) rel
  obtain ⟨inputs,plain,content⟩ := s1_spec_exists (Lists.places_of_spec p.frame exprs.deref)
  have readRep : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h) inputs.val
      (fl.map fun f => (⟨Φ,f.1⟩ : Place)) := by
    rw [content]
    simpa [List.map_map,Function.comp_def] using s1_places_rep frame exprRep
  obtain ⟨g,gather,post,ys,bill,u,run⟩ :=
    b.toJunctionHost.unit_operands width liveT passT env stored readRep h.cells.val.length
  have inputsLen := readRep.length_eq
  rw [List.length_map] at inputsLen
  have second : UnitCost m.bits h.cells.val.length factors.val.length 0 ys := .reads ⟨_,by omega,bill⟩
  simp only [steps.step_unit,cols,uncurry,bind_ok,plain,gather] at ordinary
  unfold reads.places_of at plain
  simp only [fill,uncurry,bind_ok,plain]
  rcases run with ⟨got,liveU,passU⟩ | ⟨why,got,stop⟩
  case inr =>
    refine ⟨_,.append first second,u,.inr ⟨why,h,?_,heapExtends_refl _,valid,
      by simpa only [List.append_assoc] using stop⟩⟩
    simp [got,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only [got,uncurry,bind_ok]
  cases g with
  | Need q =>
    cases ok_injective ordinary
    exact ⟨_,.append first second,u,.inl ⟨rfl,by simpa only [List.append_assoc] using liveU,
      by simpa only [List.append_assoc] using passU⟩⟩
  | Got os =>
    obtain ⟨os',vals,gets⟩ := post
    have osLen : os'.length = fl.length := by rw [Gets.length_eq gets,List.length_map]
    let terms : units.UnitTerms := ⟨p.frame,none,names.deref,exps.deref,measures.deref⟩
    have namesLen : terms.names.val.length = factors.val.length := by simp [terms,deref_val,nameVals]
    have same : terms.names.len = factors.len := by
      apply UScalar.eq_of_val_eq
      exact namesLen
    have info : UnitTermsRep c terms (fl.map fun f => ([],f.2.1,f.2.2.1,f.2.2.2)) := by
      refine ⟨?_,by simp [terms],?_,side.unitFits fl rfl⟩
      · simp [terms,deref_val,expVals,nameVals]
      · simp only [terms,deref_val,measureVals]
        exact Apply.forall₂_map_imp _ _ (fun f x hr => ⟨hr.2.1,hr.2.2.2⟩) rel
    have slack := room.slack
    have data : SizeInputs ctx h terms.names os.deref (fl.map fun f => (f.2.1,f.2.2.1)) os' := by
      refine ⟨env.2.1.2.2.2.2,?_,by rwa [deref_val],
        Apply.unit_size_nodes env.1.2.2.2 (side.unitSizes fl _ rfl gets),by omega⟩
      simp only [terms,deref_val,nameVals]
      exact Apply.forall₂_map_imp _ _ (fun f x hr => ⟨hr.2.1,hr.2.2.1⟩) rel
    have direct : unitAfterInputs ctx h memo terms inputs os = ok (result,out) := by
      simp only [unitAfterInputs,unitStrict,unitValue,same,terms,units.unit_out,
        Std.bind_assoc,uncurry,bind_ok] at ordinary ⊢
      exact ordinary
    obtain ⟨back,price,last,done⟩ := b.finish_unit (paths := 0) width liveU passU env stored
      frame info data (by omega) (by omega) (by omega) (by omega) direct
    rw [namesLen] at price
    refine ⟨_,.append (.append first second) price,last,?_⟩
    simpa only [terms,List.append_assoc] using done

end Lemma.Ir.Execution
