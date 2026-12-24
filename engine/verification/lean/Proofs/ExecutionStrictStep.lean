module
public import Proofs.ExecutionAppend
public import Proofs.ExecutionTop
public import Proofs.ExecutionLookup
public import Proofs.ExecutionStated
public import Proofs.ExecutionInterval
public import Proofs.ExecutionGather
public import Proofs.ExecutionArithmetic
public import Proofs.ExecutionStrictResult
public import Proofs.Steps.StepViolate
public import Proofs.F1.StepPrim

/-! Stated requirements, ranges and primitive operators have a common strict
prefix. Every allocation uses the state returned by the previous one,
including when evaluation stops at the first missing operand. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {ctx : context.Ctx}
    {c : Ctx} {p : outcome.Place} {Φ : Frame} {es : Slice Usize}
    {xs : List Expr} {result : outcome.Stepped} {action : steps.StrictAction}
    {memo : outcome.Memo} {entries : List Entry}

def strictFinish (ctx : context.Ctx) (f : Usize) (action : steps.StrictAction)
    (heap : heap.Heap) (vs : alloc.vec.Vec Usize) :
    Result (Option outcome.Outcome × eval.heap.Heap) :=
  match action with
  | .Append => lists.append_out heap vs.deref
  | .Lookup => keyed.lookup_out ctx heap f vs.deref
  | .Top => lists.top_out ctx heap f vs.deref
  | .Interval kind => S1FinishK heap kind vs
  | .Stated goal => statedFinish ctx f goal heap vs
  | .Primitive op => outcomes.prim_out ctx heap f op vs.deref

theorem StrictCost.prepend {bound count limit action before writes}
    (paid : StrictWrites bound count before) (cost : StrictCost bound count limit action writes) :
    StrictCost bound count limit action (before ++ writes) := by
  cases cost with
  | basic call => exact .basic (paid.append call)
  | joined kind first few last =>
    rw [← List.append_assoc]
    exact .joined kind (paid.append first) few last
  | applied kind arity first last =>
    rw [← List.append_assoc]
    exact .applied kind arity (paid.append first) last

theorem StrictHost.strict_reads (b : StrictHost host m live)
    {n : Usize} {ps : alloc.vec.Vec outcome.Place}
    (width : m.bits = Usize.numBits)
    (l1 : live state (prior ++ freshEvents n.val b.place.val))
    (p1 : Passed m (prior ++ freshEvents n.val b.place.val))
    (env : CtxRep ctx h c) (wf : WfCtx ctx h)
    (frame : FrameRep ctx.program.exprs.nodes.val h p.frame.val Φ)
    (room : h.cells.val.length + 4 ≤ Usize.max)
    (stored : Lists.MemoReads ctx.program.exprs.nodes.val h memo entries)
    (size : xs.length = n.val)
    (rep : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h) ps.val
      (xs.map (fun x => ⟨Φ,x⟩)))
    {limit : Nat} (space : (action = .Append ∨ action = .Top) → HeapStepRoom h ∧ CellsSmall h ∧
      ∀ q o, Memo.ofEntries entries q = some o → o.listLen ≤ limit)
    (operand : ∀ op, action = .Primitive op → steps.arithmetic_step op n = ok true ∧
      PrimitiveSide entries Φ op xs ∧ h.cells.val.length + 5 ≤ Usize.max)
    (table : action = .Lookup → CellsSmall h ∧ ∀ os values,
      Gets (Memo.ofEntries entries) (xs.map fun x => ⟨Φ,x⟩) os →
      os.mapM Outcome.value? = some values →
      ∀ rows rest, values = .keyed rows :: rest → Distinct rows ∧ RowsKeyParts rows)
    (ordinary : S1Phase memo ps h (strictFinish ctx p.frame action) = ok (result,out)) :
    ∃ writes, StrictCost h.cells.val.length n.val limit action writes ∧ ∃ next,
      (steps.try_strict_reads host ctx h memo p action ps state = ok (.Ok result,out,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, steps.try_strict_reads host ctx h memo p action ps state =
        ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap ctx.program.exprs.nodes.val partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  have valid := wf.2.2.1
  have length : ps.deref.val.length = n.val := by
    have lengths := rep.length_eq
    simp only [deref_val,List.length_map] at lengths ⊢
    exact lengths.trans size
  have rel : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h) ps.deref.val
      (xs.map (fun x => ⟨Φ,x⟩)) := by rwa [deref_val]
  obtain ⟨_,direct,g,rfl,post,_⟩ := spec_imp_exists
    (s1_gather_loop valid wf.1.1 stored ps.deref rel (alloc.vec.Vec.new _) 0#usize
      (by simp) [] (by simp [alloc.vec.Vec.new]) (by simp [Gets.nil]) (by simp [alloc.vec.Vec.new]))
  have got : reads.gather memo ps.deref = ok g := by
    simp only [reads.gather,reads.try_gather,direct,uncurry,bind_ok]
  simp only [S1Phase,got,bind_ok] at ordinary
  simp only [steps.try_strict_reads,reads.try_gather,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨_,c2,s2,⟨a2,l2,p2⟩ | ⟨reason,a2,stop⟩⟩ :=
    b.toJunctionHost.gather (i := 0#usize) (os := alloc.vec.Vec.new _) (ps := ps.deref)
      (memo := memo) width l1 p1 rfl direct h.cells.val.length
  all_goals rw [length] at c2
  all_goals have paid2 := StrictWrites.append (.fresh b.placeSize) (.operands c2)
  case inr =>
    refine ⟨_,.basic paid2,s2,.inr ⟨reason,h,?_,heapExtends_refl _,valid,by rwa [← List.append_assoc]⟩⟩
    simp [a2,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  rw [List.append_assoc] at l2 p2
  simp only [a2,uncurry,bind_ok]
  cases g with
  | Need first =>
    cases ok_injective ordinary
    exact ⟨_,.basic paid2,s2,.inl ⟨rfl,l2,p2⟩⟩
  | Got os =>
  obtain ⟨actual,reps,gets⟩ := post
  have len : os.deref.val.length = n.val := by
    rw [deref_val,reps.length_eq,Gets.length_eq gets,List.length_map]
    exact size
  have ors : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val h) os.deref.val actual := by
    rwa [deref_val]
  obtain ⟨s,h1,strict,_,relation⟩ := s1_spec_exists_pair (s1_strict valid (by omega) os.deref ors)
  simp only [strict,bind_ok,uncurry] at ordinary
  obtain ⟨_,c3,s3,⟨a3,l3,p3⟩ | ⟨reason,a3,stop⟩⟩ :=
    b.result width l2 p2 valid (by omega) ors strict
  all_goals rw [len] at c3
  all_goals have paid3 := paid2.append c3
  case inr =>
    refine ⟨_,.basic paid3,s3,.inr ⟨reason,h,?_,heapExtends_refl _,valid,by rwa [← List.append_assoc]⟩⟩
    simp [a3,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  rw [List.append_assoc] at l3 p3
  simp only [a3,uncurry,bind_ok]
  cases s with
  | Violation o =>
    cases ok_injective ordinary
    exact ⟨_,.basic paid3,s3,.inl ⟨rfl,l3,p3⟩⟩
  | Values vs =>
  cases s1_strict_values_heap strict
  obtain ⟨values,mapOk,vr⟩ := relation
  have same : vs.val.length = n.val := by
    have count := vr.length_eq
    rw [ids,List.length_map,s1_mapM_value_length mapOk] at count
    rw [deref_val,reps.length_eq] at len
    exact count.trans len
  have sizes : (action = .Append ∨ action = .Top) →
      ∀ v ∈ values, (Outcome.val v).listLen ≤ limit := by
    intro kind
    have rows := (space kind).2.2
    intro v member
    obtain ⟨q,_,hit⟩ := gets.mem_out (.val v) (by
      rw [mapM_value_eq mapOk]; exact List.mem_map.mpr ⟨v,member,rfl⟩)
    exact rows _ _ hit
  cases action with
  | Lookup =>
    obtain ⟨⟨value,dst⟩,applyOp,eq⟩ := (bind_eq_ok ..).mp ordinary
    cases value with
    | none => simp [uncurry] at eq
    | some answer =>
    cases ok_injective eq
    obtain ⟨small,shape⟩ := table rfl
    obtain ⟨_,charge,next,call⟩ := b.lookup (vs := vs.deref) width l3 p3 env wf frame room small
      (by simpa only [ValuesRep,deref_val,ids] using vr)
      (fun rows rest eq => (shape _ _ gets mapOk rows rest eq).1)
      (fun rows rest eq => (shape _ _ gets mapOk rows rest eq).2) applyOp
    rw [deref_val,same] at charge
    refine ⟨_,.basic (paid3.append charge),next,?_⟩
    rw [← List.append_assoc]
    rcases call with ⟨call,pass⟩ | ⟨reason,partialHeap,call,ext,wf',stop⟩
    · exact .inl ⟨by simp [call,uncurry],pass⟩
    · exact .inr ⟨reason,partialHeap,by simp [call,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],ext,wf',stop⟩
  | Append =>
    obtain ⟨⟨value,dst⟩,applyOp,eq⟩ := (bind_eq_ok ..).mp ordinary
    cases value with
    | none => simp [uncurry] at eq
    | some answer =>
    cases ok_injective eq
    obtain ⟨roomAt,small,_⟩ := space (.inl rfl)
    obtain ⟨n,few,_,charge,next,call⟩ := b.collect.append_out (vs := vs.deref) width l3 p3 valid
      roomAt small (sizes (.inl rfl)) (by simpa only [ValuesRep,deref_val,ids] using vr) applyOp
    refine ⟨_,.joined (.inl rfl) paid3 few charge,next,?_⟩
    rw [← List.append_assoc]
    rcases call with ⟨call,pass⟩ | ⟨reason,partialHeap,call,ext,wf',stop⟩
    · exact .inl ⟨by simp [call,uncurry],pass⟩
    · exact .inr ⟨reason,partialHeap,by simp [call,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],ext,wf',stop⟩
  | Top =>
    obtain ⟨⟨value,dst⟩,applyOp,eq⟩ := (bind_eq_ok ..).mp ordinary
    cases value with
    | none => simp [uncurry] at eq
    | some answer =>
    cases ok_injective eq
    obtain ⟨roomAt,small,_⟩ := space (.inr rfl)
    obtain ⟨_,charge,next,call⟩ := b.top (vs := vs.deref) width l3 p3 env wf frame
      roomAt small (sizes (.inr rfl)) (by simpa only [ValuesRep,deref_val,ids] using vr) applyOp
    rw [deref_val,same] at charge
    refine ⟨_,StrictCost.prepend paid3 charge,next,?_⟩
    rw [← List.append_assoc]
    rcases call with ⟨call,pass⟩ | ⟨reason,partialHeap,call,ext,wf',stop⟩
    · exact .inl ⟨by simp [call,uncurry],pass⟩
    · exact .inr ⟨reason,partialHeap,by simp [call,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],ext,wf',stop⟩
  | Stated goal =>
    simp only [strictFinish,statedFinish,Std.bind_assoc,uncurry,bind_ok] at ordinary
    obtain ⟨⟨answer,dst⟩,raise,eq⟩ := (bind_eq_ok ..).mp ordinary
    cases ok_injective eq
    obtain ⟨_,charge,next,call⟩ := b.stated width l3 p3 env wf frame room vr raise
    rw [same] at charge
    refine ⟨_,.basic (paid3.append charge),next,?_⟩
    rw [← List.append_assoc]
    rcases call with ⟨call,pass⟩ | ⟨reason,partialHeap,call,ext,wf',stop⟩
    · exact .inl ⟨by simp [call,uncurry],pass⟩
    · exact .inr ⟨reason,partialHeap,by simp [call,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],ext,wf',stop⟩
  | Interval kind =>
    obtain ⟨⟨value,dst⟩,applyOp,eq⟩ := (bind_eq_ok ..).mp ordinary
    cases value with
    | none => simp [uncurry] at eq
    | some answer =>
    cases ok_injective eq
    obtain ⟨_,charge,next,call⟩ := b.interval (kind := kind) width l3 p3 (by omega) vr applyOp
    rw [same] at charge
    refine ⟨_,.basic (paid3.append charge),next,?_⟩
    rw [← List.append_assoc]
    rcases call with ⟨call,pass⟩ | ⟨reason,call,stop⟩
    · exact .inl ⟨by simp [call,uncurry],pass⟩
    · exact .inr ⟨reason,h,by simp [call,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],heapExtends_refl _,valid,stop⟩
  | Primitive op =>
    obtain ⟨⟨value,dst⟩,applyOp,eq⟩ := (bind_eq_ok ..).mp ordinary
    cases value with
    | none => simp [uncurry] at eq
    | some answer =>
    cases ok_injective eq
    obtain ⟨active,side,slack⟩ := operand op rfl
    have sameLen : vs.deref.len = n := by
      apply usize_ext
      simp [deref_val,same]
    obtain ⟨_,charge,next,call⟩ := b.primitive (vs := vs.deref) (op := op)
      width l3 p3 env wf frame slack (by rwa [sameLen])
      (by simpa only [ValuesRep,deref_val,ids] using vr) (side _ _ gets mapOk) applyOp
    rw [arithmetic_step_arity] at active
    refine ⟨_,.applied rfl (ok_injective active) paid3 charge,next,?_⟩
    rw [← List.append_assoc]
    rcases call with ⟨call,pass⟩ | ⟨reason,partialHeap,call,ext,wf',stop⟩
    · exact .inl ⟨by simp [call,uncurry],pass⟩
    · exact .inr ⟨reason,partialHeap,by simp [call,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],ext,wf',stop⟩

theorem StrictHost.step (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h)
    (frame : FrameRep ctx.program.exprs.nodes.val h p.frame.val Φ)
    (room : h.cells.val.length + 4 ≤ Usize.max)
    (stored : Lists.MemoReads ctx.program.exprs.nodes.val h memo entries)
    (args : List.Forall₂ (ExprRep ctx.program.exprs.nodes.val) (es.val.map (·.val)) xs)
    {limit : Nat} (space : (action = .Append ∨ action = .Top) → HeapStepRoom h ∧ CellsSmall h ∧
      ∀ q o, Memo.ofEntries entries q = some o → o.listLen ≤ limit)
    (operand : ∀ op, action = .Primitive op → steps.arithmetic_step op es.len = ok true ∧
      PrimitiveSide entries Φ op xs ∧ h.cells.val.length + 5 ≤ Usize.max)
    (standard : action ≠ .Lookup)
    (ordinary : ∀ ps, reads.places_of p.frame es = ok ps →
      S1Phase memo ps h (strictFinish ctx p.frame action) = ok (result,out)) :
    ∃ writes, StrictCost h.cells.val.length es.val.length limit action writes ∧ ∃ next,
      (steps.try_strict_step host ctx h memo p action es state = ok (.Ok result,out,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, steps.try_strict_step host ctx h memo p action es state =
        ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap ctx.program.exprs.nodes.val partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  have valid := wf.2.2.1
  obtain ⟨ps,formed,rep⟩ := spec_imp_exists (Lists.places_of_rep p.frame Φ es xs frame args)
  have ordinary := ordinary ps formed
  unfold steps.try_strict_step
  obtain ⟨s1,⟨a1,l1,p1⟩ | ⟨reason,a1,bytes,denied⟩⟩ :=
    CopyTrace.checked_fresh b.places width ⟨here,paid⟩ es.len
  all_goals change plan.premises.TableBuffer.Blanket.fresh outcome.Place host state es.len = _ at a1
  case inr =>
    refine ⟨_,.basic (.fresh b.placeSize),s1,.inr ⟨reason,h,?_,heapExtends_refl _,valid,?_⟩⟩
    · simp [a1,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · rw [Slice.len_val] at denied
      rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩
  rw [Slice.len_val] at l1 p1
  unfold reads.places_of at formed
  simp only [a1,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,formed]
  exact b.strict_reads (n := es.len) (p := p) (xs := xs) (action := action)
    width l1 p1 env wf frame room stored (by simpa using args.length_eq.symm)
    rep space operand (fun eq => (standard eq).elim) ordinary

theorem StrictHost.lookup_step (b : StrictHost host m live)
    {t : Usize} {ks : Slice Usize} {xt : Expr} {keys : List Expr}
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h)
    (frame : FrameRep ctx.program.exprs.nodes.val h p.frame.val Φ)
    (room : h.cells.val.length + 4 ≤ Usize.max)
    (stored : Lists.MemoReads ctx.program.exprs.nodes.val h memo entries)
    (table : ExprRep ctx.program.exprs.nodes.val t.val xt)
    (args : List.Forall₂ (ExprRep ctx.program.exprs.nodes.val) (ks.val.map (·.val)) keys)
    (fits : ks.val.length < Usize.max) (small : CellsSmall h)
    (distinct : ∀ rows, Memo.ofEntries entries ⟨Φ,xt⟩ = some (.val (.keyed rows)) → Distinct rows)
    (last : ∀ rows, Memo.ofEntries entries ⟨Φ,xt⟩ = some (.val (.keyed rows)) →
      RowsKeyParts rows)
    (ordinary : steps_lists.step_lookup ctx h memo p t ks = ok (result,out)) :
    ∃ writes, StrictWrites h.cells.val.length (ks.val.length + 1) writes ∧ ∃ next,
      (steps_lists.try_step_lookup host ctx h memo p t ks state = ok (.Ok result,out,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, steps_lists.try_step_lookup host ctx h memo p t ks state =
        ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap ctx.program.exprs.nodes.val partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  have valid := wf.2.2.1
  obtain ⟨ps,formed,rep⟩ := spec_imp_exists (Lists.lookup_reads_spec p.frame Φ t ks xt keys
    fits frame table args)
  simp only [steps_lists.step_lookup,formed,bind_ok] at ordinary
  have phase : S1Phase memo ps h (strictFinish ctx p.frame .Lookup) = ok (result,out) := ordinary
  unfold steps_lists.try_step_lookup
  obtain ⟨n,added,hn⟩ := spec_imp_exists (Usize.add_spec (x := ks.len) (y := 1#usize) (by scalar_tac))
  simp only [added,bind_ok]
  have hn : n.val = ks.val.length + 1 := hn
  obtain ⟨s1,⟨a1,l1,p1⟩ | ⟨reason,a1,bytes,denied⟩⟩ :=
    CopyTrace.checked_fresh b.places width ⟨here,paid⟩ n
  all_goals change plan.premises.TableBuffer.Blanket.fresh outcome.Place host state n = _ at a1
  case inr =>
    refine ⟨_,.fresh b.placeSize,s1,.inr ⟨reason,h,?_,heapExtends_refl _,valid,?_⟩⟩
    · simp [a1,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · rw [hn] at denied
      rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩
  simp only [a1,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,formed]
  have size : (xt :: keys).length = n.val := by
    rw [hn]
    simpa using congrArg Nat.succ args.length_eq.symm
  have indexed : ∀ os values, Gets (Memo.ofEntries entries)
      ((xt :: keys).map fun x => ⟨Φ,x⟩) os → os.mapM Outcome.value? = some values →
      ∀ rows rest, values = .keyed rows :: rest → Distinct rows ∧ RowsKeyParts rows := by
    intro os values get mapOk rows rest eq
    exact ⟨Lists.lookup_distinct distinct get mapOk _ _ eq,Lists.lookup_distinct last get mapOk _ _ eq⟩
  obtain ⟨writes,charge,next,call⟩ := b.strict_reads (limit := 0) (p := p) (action := .Lookup)
    width l1 p1 env wf frame room stored size rep (by simp) (by simp)
    (fun _ => ⟨small,indexed⟩) phase
  rw [hn] at charge
  exact ⟨writes,charge.plain (by simp),next,call⟩

end Lemma.Ir.Execution
