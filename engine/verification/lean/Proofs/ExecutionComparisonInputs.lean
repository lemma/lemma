module
public import Proofs.ExecutionComparison
public import Proofs.F1.StepPrim

/-! A binary primitive reads two places in order. A miss returns before
any allocation. Both successes and strict violations retain the same
two places when the caller requests an explanation. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval

variable {ctx : context.Ctx} {h dst : heap.Heap} {memo : outcome.Memo}
    {entries : List Entry} {es : Slice Usize} {p : outcome.Place} {op : ir.syntax.Op}
    {keep : Bool} {answer : outcome.Stepped} {Φ : Frame} {xs : List Expr}

def pairRun (ctx : context.Ctx) (h : heap.Heap) (frame : Usize) (op : ir.syntax.Op)
    (a b : outcome.Outcome) : Result (Option outcome.Outcome × heap.Heap) :=
  match a,b with
  | .Val x, .Val y => outcomes.prim_out ctx h frame op (Array.to_slice (Array.make 2#usize [x,y]))
  | _, _ => steps.strict_prim ctx h frame op (Array.to_slice (Array.make 2#usize [a,b]))

theorem pairRun.failed {frame : Usize} {a b : outcome.Outcome} {v : outcome.Outcome}
    (failure : S1IsVal a = false ∨ S1IsVal b = false)
    (run : pairRun ctx h frame op a b = ok (some v,dst)) :
    outcomes.combined h (Array.to_slice (Array.make 2#usize [a,b])) = ok (some v,dst) := by
  let os := Array.to_slice (Array.make 2#usize [a,b])
  have phase : steps.strict_prim ctx h frame op os = ok (some v,dst) := by
    cases a <;> cases b <;> first | exact run | simp [S1IsVal] at failure
  unfold os at phase
  simp only [steps.strict_prim,outcomes.strict,pair_not_values failure,Bool.false_eq_true,↓reduceIte,
    bind_ok,Std.bind_assoc] at phase
  obtain ⟨⟨value,dest⟩,merge,done⟩ := (bind_eq_ok ..).mp phase
  cases value with
  | none => simp [uncurry] at done
  | some value =>
    simp only [uncurry,bind_ok] at done
    cases ok_injective done
    exact merge

private theorem read_pair {first second : outcome.Outcome}
    {rs : alloc.vec.Vec outcome.Place}
    (found : steps.prim_inputs memo p.frame es keep = ok (.Ok (rs,.Pair first second)))
    (plain : steps.step_prim ctx h memo p op es keep = ok (answer,dst))
    :
    ∃ v, answer = .Done rs v ∧ pairRun ctx h p.frame op first second = ok (some v,dst) := by
  simp only [steps.step_prim,found,bind_ok] at plain
  obtain ⟨⟨heap,value⟩,doPair,ret⟩ := (bind_eq_ok ..).mp plain
  cases value with
  | none => exact (fail_not_ok ret).elim
  | some v =>
    cases ok_injective ret
    refine ⟨v,rfl,?_⟩
    cases first <;> cases second <;> simp only [lift_ok,bind_ok] at doPair
    all_goals
      obtain ⟨⟨r,t⟩,call,eq⟩ := (bind_eq_ok ..).mp doPair
      cases ok_injective eq
      exact call

theorem compared_inputs (wf : WfCtx ctx h)
    (frame : FrameRep ctx.program.exprs.nodes.val h p.frame.val Φ)
    (stored : Lists.MemoReads ctx.program.exprs.nodes.val h memo entries)
    (args : List.Forall₂ (ExprRep ctx.program.exprs.nodes.val) (es.val.map (·.val)) xs)
    (two : es.val.length = 2)
    (plain : steps.step_prim ctx h memo p op es keep = ok (answer,dst)) :
    (∃ q, steps.prim_inputs memo p.frame es false = ok (.Err q) ∧ answer = .Need q 0#usize ∧ dst = h) ∨
    ∃ a b x y reads v,
      steps.prim_inputs memo p.frame es false = ok (.Ok (alloc.vec.Vec.new _,.Pair a b)) ∧
      OutcomeRep ctx.program.exprs.nodes.val h a x ∧ OutcomeRep ctx.program.exprs.nodes.val h b y ∧
      Gets (Memo.ofEntries entries) (xs.map fun e => ⟨Φ,e⟩) [x,y] ∧
      (if keep then eval.reads.places_of p.frame es else ok (alloc.vec.Vec.new _)) = ok reads ∧
      answer = .Done reads v ∧ pairRun ctx h p.frame op a b = ok (some v,dst) := by
  obtain ⟨i,j,ids⟩ := List.length_eq_two.mp two
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp (show xs.length = 2 by rw [← args.length_eq,List.length_map,two])
  simp only [ids,List.map_cons,List.map_nil,List.forall₂_cons] at args
  obtain ⟨first,getA,hA⟩ := spec_imp_exists (Lists.get_spec memo entries stored wf.2.2.1 wf.1.1
    ⟨p.frame,i⟩ ⟨Φ,x⟩ ⟨frame,args.1⟩)
  obtain ⟨second,getB,hB⟩ := spec_imp_exists (Lists.get_spec memo entries stored wf.2.2.1 wf.1.1
    ⟨p.frame,j⟩ ⟨Φ,y⟩ ⟨frame,args.2.1⟩)
  have count : es.len = 2#usize := by apply usize_ext; simpa using two
  have i0 := slice_index_ok (v := es) (u := 0#usize) (x := i) (by simp [ids])
  have i1 := slice_index_ok (v := es) (u := 1#usize) (x := j) (by simp [ids])
  cases first with
  | none =>
    have early : ∀ k, steps.prim_inputs memo p.frame es k = ok (.Err ⟨p.frame,i⟩) := by
      intro k; simp only [steps.prim_inputs,count,ite_true,i0,bind_ok,getA]
    simp only [steps.step_prim,early,bind_ok] at plain
    cases ok_injective plain
    exact .inl ⟨_,early false,rfl,rfl⟩
  | some a =>
  cases second with
  | none =>
    have early : ∀ k, steps.prim_inputs memo p.frame es k = ok (.Err ⟨p.frame,j⟩) := by
      intro k; simp only [steps.prim_inputs,count,ite_true,i0,i1,bind_ok,getA,getB]
    simp only [steps.step_prim,early,bind_ok] at plain
    cases ok_injective plain
    exact .inl ⟨_,early false,rfl,rfl⟩
  | some b =>
  obtain ⟨pa,repA,gotA⟩ : ∃ pa, OutcomeRep ctx.program.exprs.nodes.val h a pa ∧
      Memo.ofEntries entries ⟨Φ,x⟩ = some pa := by
    cases e : Memo.ofEntries entries ⟨Φ,x⟩ <;> simp only [e] at hA
    · exact ⟨_,hA,rfl⟩
  obtain ⟨pb,repB,gotB⟩ : ∃ pb, OutcomeRep ctx.program.exprs.nodes.val h b pb ∧
      Memo.ofEntries entries ⟨Φ,y⟩ = some pb := by
    cases e : Memo.ofEntries entries ⟨Φ,y⟩ <;> simp only [e] at hB
    · exact ⟨_,hB,rfl⟩
  obtain ⟨ps,formed,list⟩ := spec_imp_exists (Lists.places_of_spec p.frame es)
  obtain ⟨rs,made,shape⟩ := spec_imp_exists (s1_two_places ⟨p.frame,i⟩ ⟨p.frame,j⟩)
  have eq : rs = ps := alloc.vec.Vec.ext _ _ (by simp [shape,list,ids])
  subst rs
  have found : ∀ k, steps.prim_inputs memo p.frame es k =
      ok (.Ok (if k then ps else alloc.vec.Vec.new _,.Pair a b)) := by
    intro k; cases k <;> simp [steps.prim_inputs,count,i0,i1,getA,getB,made]
  obtain ⟨v,answer,run⟩ := read_pair (found keep) plain
  exact .inr ⟨a,b,pa,pb,_,v,found false,repA,repB,.cons gotA (.cons gotB .nil),
    by cases keep <;> simp [formed],answer,run⟩

end Lemma.Ir.Execution
