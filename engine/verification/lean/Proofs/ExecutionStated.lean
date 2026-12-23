module
public import Proofs.ExecutionEnclosing
public import Proofs.ExecutionStatedRange
public import Proofs.ExecutionSourceRange
public import Proofs.ExecutionShapeSource

/-! Raising a single requirement can stop after its subject or source has
already been interned. Both prefixes preserve the original heap, and
a retry reuses the same IDs. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {ctx : context.Ctx}
    {c : Ctx} {f goal : Usize} {Φ : Frame} {vs : alloc.vec.Vec Usize}
    {xs : List Value} {answer : outcome.Outcome}

/-- A source can be bare, store the ordered arguments of a
requirement, retain an exact scale or describe an expected type. They share the subject and violation. -/
inductive SingleCause (host : storage.Storage M) (ctx : context.Ctx) (h : heap.Heap) (f : Usize) :
    heap.Requirement → heap.ReqDraft → Nat →
    (heap.Heap → Usize → M → Result (core.result.Result Usize storage.Stop × heap.Heap × M)) →
    (M → Result (core.result.Result outcome.Outcome storage.Stop × heap.Heap × M)) → Prop where
  | stated {goal : Usize} {vs : alloc.vec.Vec Usize} {xs : List Value}
      (values : List.Forall₂ (ValueRep ctx.program.exprs.nodes.val h) (ids vs) xs) :
      SingleCause host ctx h f (.Stated goal vs) (.Stated goal vs.deref) vs.val.length
        (fun heap owner => heap.try_stated host owner goal vs.deref)
        (outcomes.try_raise_stated host ctx h f goal vs.deref)
  | noMatch {vs : alloc.vec.Vec Usize} {xs : List Value} {arity : Nat}
      (values : List.Forall₂ (ValueRep ctx.program.exprs.nodes.val h) (ids vs) xs) (few : vs.val.length ≤ arity) :
      SingleCause host ctx h f (.Match vs) (.Match vs.deref) arity
        (fun heap owner => heap.try_match host owner vs.deref)
        (outcomes.try_raise_match host ctx h f vs.deref)
  | domain (op : ir.syntax.Op) {vs : alloc.vec.Vec Usize} {xs : List Value}
      (values : List.Forall₂ (ValueRep ctx.program.exprs.nodes.val h) (ids vs) xs) :
      SingleCause host ctx h f (.InsideDomain op vs) (.InsideDomain op vs.deref) vs.val.length
        (fun heap owner => heap.try_primitive_source host owner (.InsideDomain op vs))
        (outcomes.try_raise_primitive host ctx h f (.InsideDomain op vs))
  | precision (op : ir.syntax.Op) {vs : alloc.vec.Vec Usize} {xs : List Value}
      (values : List.Forall₂ (ValueRep ctx.program.exprs.nodes.val h) (ids vs) xs) :
      SingleCause host ctx h f (.PrecisionEnough op vs) (.PrecisionEnough op vs.deref) vs.val.length
        (fun heap owner => heap.try_primitive_source host owner (.PrecisionEnough op vs))
        (outcomes.try_raise_primitive host ctx h f (.PrecisionEnough op vs))
  | scale {measure unit : Usize} {value : math.rationals.Rational}
      (valid : Rational.Valid value) :
      SingleCause host ctx h f (.ScalePositive measure unit value)
        (.ScalePositive measure unit (numDraft value)) 1
        (fun heap owner => heap.try_scale_positive host owner measure unit value)
        (outcomes.try_raise_scale host ctx h f measure unit value)
  | count {value : Usize} {x : Value}
      (rep : ValueRep ctx.program.exprs.nodes.val h value.val x) :
      SingleCause host ctx h f (.CountWhole value) (.CountWhole value) 2
        (fun heap owner => heap.try_count_whole host owner value)
        (outcomes.try_raise_count host ctx h f value)
  | shape {program : Ctx} {t : Ty} {raw : ir.syntax.Ty} {d limit : Nat}
      (setup : Setup program program.ann) (budget : planWork program.prog program.ann ≤ limit)
      (rep : TyRep raw t) (valid : t.WF program.prog d) :
      SingleCause host ctx h f (.Shape raw) (.Shape raw) (6 * limit)
        (fun heap owner => heap.try_shape host owner raw)
        (outcomes.try_raise_shape host ctx h f raw)
  | limit (op : ir.syntax.Op) :
      SingleCause host ctx h f (.WithinExactLimit op) (.WithinExactLimit op) 0
        (fun heap owner => heap.try_exact_limit host owner op)
        (outcomes.try_raise_limit host ctx h f op)
  | exactLimit (op : ir.syntax.Op) :
      SingleCause host ctx h f (.WithinExactLimit op) (.WithinExactLimit op) 0
        (fun heap owner => heap.try_primitive_source host owner (.WithinExactLimit op))
        (outcomes.try_raise_primitive host ctx h f (.WithinExactLimit op))
  | zeroDivisor : SingleCause host ctx h f .DivisorNotZero .DivisorNotZero 0
      (fun heap owner => heap.try_primitive_source host owner .DivisorNotZero)
      (outcomes.try_raise_primitive host ctx h f .DivisorNotZero)
  | rejectedStep {value : Usize} {x : Value}
      (rep : ValueRep ctx.program.exprs.nodes.val h value.val x) :
      SingleCause host ctx h f (.StepPositive value) (.StepPositive value) 0
        (fun heap owner => heap.try_primitive_source host owner (.StepPositive value))
        (outcomes.try_raise_primitive host ctx h f (.StepPositive value))
  | present : SingleCause host ctx h f .Present .Present 0
      (fun heap owner => heap.try_present host owner)
      (outcomes.try_raise_present host ctx h f)
  | empty : SingleCause host ctx h f .ListNotEmpty .ListNotEmpty 2
      (fun heap owner => heap.try_list_not_empty host owner)
      (outcomes.try_raise_empty host ctx h f)

variable {req : heap.Requirement} {draft : heap.ReqDraft} {count : Nat}
    {write : heap.Heap → Usize → M → Result (core.result.Result Usize storage.Stop × heap.Heap × M)}
    {attempt : M → Result (core.result.Result outcome.Outcome storage.Stop × heap.Heap × M)}

private theorem SingleCause.insert (cause : SingleCause host ctx h f req draft count write attempt)
    (b : StrictHost host m live) {h1 h2 : heap.Heap} {src owner : Usize}
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (valid : WfHeap ctx.program.exprs.nodes.val h1)
    (size : h1.cells.val.length ≤ h.cells.val.length + 1)
    (room : h.cells.val.length + 4 ≤ Usize.max)
    (source : h1.intern (.Source owner draft) = ok (src,h2)) :
    ∃ writes, StrictWrites h.cells.val.length count writes ∧ ∃ next,
      (write h1 owner state = ok (.Ok src,h2,next) ∧ live next (prior ++ writes) ∧
        Passed m (prior ++ writes)) ∨
      ∃ reason, write h1 owner state = ok (.Err reason,h1,next) ∧ GrowthStop m (prior ++ writes) reason := by
  cases cause with
  | @stated goal vs xs values =>
    obtain ⟨_,charge,next,call⟩ :=
      b.collect.complete (bound := h.cells.val.length + 2) (length := vs.val.length)
        width here paid (by omega) (by omega) valid.inv.few.1
        (by simp [deref_val]) (stated_payload owner goal vs.deref) source
    exact ⟨_,.store (le_max_right _ _) (by decide) charge,next,call⟩
  | @noMatch vs xs arity values few =>
    obtain ⟨_,charge,next,call⟩ :=
      b.collect.complete (bound := h.cells.val.length + 2) (length := vs.val.length)
        width here paid (by omega) (by omega) valid.inv.few.1
        (by simp [deref_val]) (match_payload owner vs.deref) source
    exact ⟨_,.store (few.trans (le_max_right _ _)) (by decide) charge,next,call⟩
  | @domain op vs xs values =>
    obtain ⟨_,charge,next,call⟩ :=
      b.collect.complete (bound := h.cells.val.length + 2) (length := vs.val.length)
        width here paid (by omega) (by omega) valid.inv.few.1
        (by simp [deref_val]) (domain_payload owner op vs.deref) source
    exact ⟨_,.store (le_max_right _ _) (by decide) charge,next,by
      simpa only [heap.Heap.try_primitive_source,heap.req_draft,bind_ok,show vs.deref.len = vs.len by apply usize_ext; simp] using call⟩
  | @precision op vs xs values =>
    obtain ⟨_,charge,next,call⟩ :=
      b.collect.complete (bound := h.cells.val.length + 2) (length := vs.val.length)
        width here paid (by omega) (by omega) valid.inv.few.1
        (by simp [deref_val]) (precision_payload owner op vs.deref) source
    exact ⟨_,.store (le_max_right _ _) (by decide) charge,next,by
      simpa only [heap.Heap.try_primitive_source,heap.req_draft,bind_ok,show vs.deref.len = vs.len by apply usize_ext; simp] using call⟩
  | @scale measure unit value good =>
    simp only [heap.Heap.try_scale_positive,number_draft_eq,bind_ok]
    cases value with
    | Small x =>
      obtain ⟨_,charge,next,call⟩ := b.collect.single (length := 0)
        (bound := h.cells.val.length + 2)
        (d := .Source owner (.ScalePositive measure unit (.Small x)))
        width here paid trivial (by omega) (by omega) source
      exact ⟨_,.store (Nat.zero_le _) (by decide) charge,next,call⟩
    | Large parts =>
      obtain ⟨count,sum,length,le⟩ := large_count good
      have law := word_payload (original := h1.words) (.scale owner measure unit parts.negative
        parts.numerator.limbs.deref parts.denominator.limbs.deref length)
      obtain ⟨_,charge,next,call⟩ := b.magnitudes.complete (bound := h.cells.val.length + 2)
        width here paid (by omega) (by omega) valid.inv.few.2.1 rfl law source
      refine ⟨_,.magnitude le charge,next,?_⟩
      simpa only [heap.Heap.try_numeric,numDraft,sum,lift,bind_ok] using call
  | @count value =>
    obtain ⟨_,charge,next,call⟩ := b.collect.single (length := 0)
      (bound := h.cells.val.length + 2) (d := .Source owner (.CountWhole value))
      width here paid trivial (by omega) (by omega) source
    exact ⟨_,.store (Nat.zero_le _) (by decide) charge,next,call⟩

  | shape setup budget rep wf =>
    exact b.shape_source width here paid setup budget rep wf
      valid.inv.few.2.2.2.2.2.2 size room source
  | limit op | exactLimit op =>
    obtain ⟨_,charge,next,call⟩ := b.collect.single (length := 0)
      (bound := h.cells.val.length + 2) (d := .Source owner (.WithinExactLimit op))
      width here paid trivial (by omega) (by omega) source
    exact ⟨_,.store (Nat.zero_le _) (by decide) charge,next,by simpa only [heap.Heap.try_primitive_source,heap.req_draft,bind_ok,heap.Heap.try_exact_limit] using call⟩
  | zeroDivisor =>
    obtain ⟨_,charge,next,call⟩ := b.collect.single (length := 0)
      (bound := h.cells.val.length + 2) (d := .Source owner .DivisorNotZero)
      width here paid trivial (by omega) (by omega) source
    exact ⟨_,.store (Nat.zero_le _) (by decide) charge,next,by simpa only [heap.Heap.try_primitive_source,heap.req_draft,bind_ok] using call⟩
  | @rejectedStep value =>
    obtain ⟨_,charge,next,call⟩ := b.collect.single (length := 0)
      (bound := h.cells.val.length + 2) (d := .Source owner (.StepPositive value))
      width here paid trivial (by omega) (by omega) source
    exact ⟨_,.store (Nat.zero_le _) (by decide) charge,next,by simpa only [heap.Heap.try_primitive_source,heap.req_draft,bind_ok] using call⟩
  | present =>
    obtain ⟨_,charge,next,call⟩ := b.collect.single (length := 0)
      (bound := h.cells.val.length + 2) (d := .Source owner .Present)
      width here paid trivial (by omega) (by omega) source
    exact ⟨_,.store (Nat.zero_le _) (by decide) charge,next,call⟩
  | empty =>
    obtain ⟨_,charge,next,call⟩ := b.collect.single (length := 0)
      (bound := h.cells.val.length + 2) (d := .Source owner .ListNotEmpty)
      width here paid trivial (by omega) (by omega) source
    exact ⟨_,.store (Nat.zero_le _) (by decide) charge,next,call⟩

theorem StrictHost.subject (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (valid : WfHeap ctx.program.exprs.nodes.val h)
    (frame : FrameRep ctx.program.exprs.nodes.val h f.val Φ)
    (room : h.cells.val.length + 4 ≤ Usize.max) {owner : Usize} {h1 : heap.Heap}
    (subject : outcomes.subject ctx h f = ok (owner,h1)) (count : Nat) :
    ∃ w, StrictWrites h.cells.val.length count w ∧ ∃ s,
      (outcomes.try_subject host ctx h f state = ok (.Ok owner,h1,s) ∧ live s (prior ++ w) ∧
        Passed m (prior ++ w)) ∨ ∃ reason, outcomes.try_subject host ctx h f state =
        ok (.Err reason,h,s) ∧ GrowthStop m (prior ++ w) reason := by
  unfold outcomes.subject at subject
  obtain ⟨⟨path,member⟩,about,rest⟩ := (bind_eq_ok ..).mp subject
  obtain ⟨rows,inspect,intern⟩ := (bind_eq_ok ..).mp rest
  unfold cells.frame_enclosing at inspect
  obtain ⟨⟨decision,⟨⟩⟩,collect,done⟩ := (bind_eq_ok ..).mp inspect
  cases decision with
  | Err reason => simp [uncurry] at done
  | Ok rows' =>
  simp only [uncurry,ok.injEq] at done
  subst rows
  obtain ⟨en,eq,relation⟩ := spec_imp_exists (s1_frame_enclosing h valid (by omega) frame)
  simp only [cells.frame_enclosing,collect,bind_ok,uncurry,ok.injEq] at eq
  subst rows'
  have depth := s1_frame_bound_le valid.2.1 _ frame
  have lt := frame.lt
  have few : en.deref.val.length ≤ h.cells.val.length := by
    have := relation.length_eq
    simp only [Frame.enclosing,Frame.operators,Frame.positions,List.length_zip,List.length_map,
      min_self] at this
    rw [deref_val]
    omega
  simp only [outcomes.try_subject,about,bind_ok,uncurry,heap.Heap.try_subject,
    core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨w1,c1,s1,⟨a1,l1,p1⟩ | ⟨reason,a1,stop⟩⟩ :=
    b.rows (f := f) (acc := alloc.vec.Vec.new _) width here paid valid frame
      (by simp [alloc.vec.Vec.new]; omega) collect count
  case inr =>
    refine ⟨_,c1,s1,.inr ⟨reason,?_,stop⟩⟩
    simp [cells.try_enclosing,a1,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only [cells.try_enclosing,a1,uncurry,bind_ok]
  obtain ⟨w2,c2,s2,⟨a2,l2,p2⟩ | ⟨reason,a2,stop⟩⟩ :=
    b.subjects.complete width l1 p1 (by omega) (Nat.le_add_right _ 2)
      valid.inv.few.2.2.2.2.2.1 (length := en.deref.val.length) (by simp) (subject_payload path member en.deref) intern
  all_goals have paid2 := c1.append (.store (by omega) (by decide) c2)
  · refine ⟨_,paid2,s2,.inl ⟨?_,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩⟩
    exact a2
  · exact ⟨_,paid2,s2,.inr ⟨reason,a2,by rwa [← List.append_assoc]⟩⟩

theorem StrictHost.raise_single (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h)
    (frame : FrameRep ctx.program.exprs.nodes.val h f.val Φ)
    (room : h.cells.val.length + 4 ≤ Usize.max)
    (cause : SingleCause host ctx h f req draft count write attempt)
    (ordinary : outcomes.raise ctx h f req = ok (answer,out)) :
    ∃ writes, StrictWrites h.cells.val.length count writes ∧ ∃ next,
      (attempt state = ok (.Ok answer,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, attempt state = ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap ctx.program.exprs.nodes.val partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  have valid := wf.2.2.1
  obtain ⟨owner,h1,subject,d,first,_,rep⟩ := s1_spec_exists_pair
    (s1_subject env.1 wf.2.2.2.2 rfl valid wf.1.1 (by omega) frame)
  have size := first.2.2.2.1
  have converted : heap.req_draft req = ok draft := by
    cases cause <;> simp [heap.req_draft,number_draft_eq]
  have parts : ∀ j ∈ reqDraftParts draft, j < h1.cells.val.length := by
    cases cause with
    | stated values | noMatch values _ | domain _ values | precision _ values =>
      simpa [reqDraftParts,ids,deref_val] using s1_values_lt (heapExtends_values first.1 values)
    | count value | rejectedStep value =>
      simpa [reqDraftParts] using (heapExtends_value first.1 value).lt
    | empty | present | limit | shape | scale | exactLimit | zeroDivisor => simp [reqDraftParts]
  obtain ⟨src,h2,source,second⟩ := s1_intern first.2.1 (.Source owner draft)
    (fun no => False.elim no) (by
      intro i hi
      simp only [draftParts,List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact SubjectRep.lt rep
      · exact parts i hi)
    (by
      cases cause with
      | scale good => exact ⟨_,rfl,good⟩
      | _ => trivial)
    (by cases cause <;> trivial) (by cases cause <;> trivial) (by omega)
  have size2 := second.2.2.2.1
  simp only [outcomes.raise,outcomes.source,subject,converted,source,lift_ok,bind_ok,uncurry] at ordinary
  obtain ⟨⟨id,dst⟩,create,done⟩ := (bind_eq_ok ..).mp ordinary
  cases ok_injective done
  have subjectRun := b.subject width here paid valid frame room subject count
  obtain ⟨_,paid2,s2,⟨a2,l2,p2⟩ | ⟨reason,a2,stop⟩⟩ := subjectRun
  case inr =>
    refine ⟨_,paid2,s2,.inr ⟨reason,h,?_,heapExtends_refl _,valid,stop⟩⟩
    cases cause <;> simp [outcomes.try_raise_stated,outcomes.try_raise_match,
      outcomes.try_raise_empty,outcomes.try_raise_present,outcomes.try_raise_count,
      outcomes.try_raise_shape,outcomes.try_raise_scale,outcomes.try_raise_limit,
      outcomes.try_raise_primitive,a2,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  obtain ⟨_,c3,s3,⟨a3,l3,p3⟩ | ⟨reason,a3,stop⟩⟩ :=
    cause.insert b width l2 p2 first.2.1 size room source
  all_goals have paid3 := paid2.append c3
  case inr =>
    refine ⟨_,paid3,s3,.inr ⟨reason,h1,?_,first.1,first.2.1,by rwa [← List.append_assoc]⟩⟩
    cases cause <;> simp [outcomes.try_raise_stated,outcomes.try_raise_match,
      outcomes.try_raise_empty,outcomes.try_raise_present,outcomes.try_raise_count,
      outcomes.try_raise_shape,outcomes.try_raise_scale,outcomes.try_raise_limit,
      outcomes.try_raise_primitive,a2,a3,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  rw [List.append_assoc] at l3 p3
  let ids := Array.to_slice (Array.make 1#usize [src])
  obtain ⟨w4,c4,s4,last⟩ := b.collect.violation (sources := ids) width l3 p3
    (by omega) second.2.1.inv.few.1 (by simp [ids,Array.to_slice,Array.make]) create
  have n : ids.val.length = 1 := rfl
  refine ⟨_,paid3.append (.store (by omega) (by decide) (c4.mono (by omega))),s4,?_⟩
  rw [← List.append_assoc]
  rcases last with ⟨a4,l4,p4⟩ | ⟨reason,a4,stop⟩
  all_goals dsimp only [ids] at a4
  · refine .inl ⟨?_,l4,p4⟩
    cases cause <;> simp [outcomes.try_raise_stated,outcomes.try_raise_match,
      outcomes.try_raise_empty,outcomes.try_raise_present,outcomes.try_raise_count,
      outcomes.try_raise_shape,outcomes.try_raise_scale,outcomes.try_raise_limit,
      outcomes.try_raise_primitive,a2,a3,lift_ok,a4,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch]
  · refine .inr ⟨reason,h2,?_,heapExtends_trans first.1 second.1,second.2.1,stop⟩
    cases cause <;> simp [outcomes.try_raise_stated,outcomes.try_raise_match,
      outcomes.try_raise_empty,outcomes.try_raise_present,outcomes.try_raise_count,
      outcomes.try_raise_shape,outcomes.try_raise_scale,outcomes.try_raise_limit,
      outcomes.try_raise_primitive,a2,a3,lift_ok,a4,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

theorem StrictHost.stated (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h)
    (frame : FrameRep ctx.program.exprs.nodes.val h f.val Φ)
    (room : h.cells.val.length + 4 ≤ Usize.max)
    (values : List.Forall₂ (ValueRep ctx.program.exprs.nodes.val h) (ids vs) xs)
    (ordinary : outcomes.raise ctx h f (.Stated goal vs) = ok (answer,out)) :
    ∃ writes, StrictWrites h.cells.val.length vs.val.length writes ∧ ∃ next,
      (outcomes.try_raise_stated host ctx h f goal vs.deref state = ok (.Ok answer,out,next) ∧
        Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, outcomes.try_raise_stated host ctx h f goal vs.deref state =
        ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap ctx.program.exprs.nodes.val partialHeap ∧ GrowthStop m (prior ++ writes) reason :=
  by
    obtain ⟨_,charge,next,call⟩ := b.raise_single width here paid env wf frame room
      (.stated values) ordinary
    exact ⟨_,charge,next,call.imp_left (fun h => ⟨h.1,h.2.2⟩)⟩

end Lemma.Ir.Execution
