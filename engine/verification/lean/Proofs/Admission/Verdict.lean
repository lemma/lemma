module
public import Proofs.Admission.EndsDeclarations
public import Proofs.Admission.EndsExpressions
public import Proofs.Admission.EndsEvidence
public import Proofs.Asked.Answer

/-! What `plan::admission::validate` answers, for every program and every annotations.

- `validation_returns`: the call returns. It accepts, and then the artifact is valid; or it rejects,
  and then the artifact has the defect that the reason names; or it stops at a request that the
  machine does not pass.
- `validation_accepts`: a call that returns a verdict accepts exactly the valid artifacts.
- `validation_refused`: a stop for a refusal is a call of `grow` that the host answered with
  `false`.

The premise `room` is used by the dimensions only. On a target of 32 bits
`math::naturals::bit_length` multiplies the count of the limbs by 32 without a check, and the proofs
of the dimension computation exclude that step by the room of the measures. On a target of 64 bits
`room` is a theorem (`measures_within_room`). -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.Admission
open HeapSpec PlanRoom

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {start : M} {prior : List Event}
  {s : InferenceLayout} {entry : Usize} {g : Growth}

/-- The artifact reads the definitions, the measures, the root and the nodes of a program, and
nothing else of it. -/
theorem artifactOf_same {p q : ir.program.Program} (a : ir.annotations.Annotations)
    (hd : q.definitions = p.definitions) (hm : q.measures = p.measures) (hr : q.root = p.root)
    (hn : q.exprs.nodes = p.exprs.nodes) : artifactOf q a = artifactOf p a := by
  unfold artifactOf
  rw [hd,hm,hr,hn]

/-- What a verdict says of the artifact: it is valid, and the sizes are those of its expressions,
cut at the largest number of 64 bits; or it has the defect that the reason names. -/
def VerdictSays (t : Artifact) :
    core.result.Result (alloc.vec.Vec U64) plan.admission.Invalid → Prop
  | .Ok sizes => t.Valid ∧ Capped sizes.val t.exprSizes
  | .Err reason => (defectOf reason).Holds t

/-- The three checks in sequence: each starts at the history where the one before it ended. -/
theorem validate_ends (physical : ValidationHost host m live s entry g)
    (here : live start prior) (paid : Passed m prior)
    (p : ir.program.Program) (a : ir.annotations.Annotations)
    (room : p.measures.val.length < nameLimit → p.measures.val.length ≤ measuresRoom) :
    plan.admission.validate host start p a ⦃ r =>
      EndsAt m live prior r.1 r.2.1 (VerdictSays (artifactOf p a)) ⦄ := by
  obtain ⟨⟨first,middle⟩,decl,declared⟩ := spec_imp_exists
    (declarations_ends physical here paid p a room)
  unfold plan.admission.validate
  simp only [decl,bind_ok,uncurry]
  cases first with
  | Err reason =>
    simp only [branch_err,residual_err,bind_ok,spec_ok]
    exact declared.stopped
  | Ok found =>
    simp only [branch_ok,bind_ok]
    cases found with
    | some reason =>
      simp only [spec_ok]
      exact declared.kept fun h => h
    | none =>
      obtain ⟨events,alive,passed,declarations⟩ := declared.opened
      obtain ⟨⟨second,indexed,e⟩,expr,scanned,nodes⟩ := spec_imp_exists
        (expressions_ends physical alive passed p.exprs (artifactOf p a) rfl)
      simp only [expr,bind_ok,uncurry]
      cases second with
      | Err reason =>
        simp only [branch_err,residual_err,bind_ok,spec_ok]
        exact scanned.stopped.extend
      | Ok verdict =>
        simp only [branch_ok,bind_ok]
        cases verdict with
        | Err i =>
          simp only [spec_ok]
          exact (scanned.kept fun h => .inl h).extend
        | Ok sizes =>
          obtain ⟨more,alive',passed',ok_,capped,_⟩ := scanned.opened
          obtain ⟨⟨third,last⟩,ev,checked⟩ := spec_imp_exists
            (evidence_ends physical alive' passed' p { p with exprs := e } a rfl
              (alloc.vec.Vec.deref sizes) (by simpa [alloc.vec.Vec.deref] using capped))
          simp only [ev,bind_ok,uncurry]
          cases third with
          | Err reason =>
            simp only [branch_err,residual_err,bind_ok,spec_ok]
            exact checked.stopped.extend.extend
          | Ok result =>
            simp only [branch_ok,bind_ok]
            cases result with
            | some reason =>
              simp only [spec_ok]
              have rejected : EndsAt m live _ (.Ok (.Err reason)) last
                  (VerdictSays (artifactOf p a)) := checked.kept fun h => h
              exact rejected.extend.extend
            | none =>
              simp only [spec_ok]
              refine (checked.kept fun (h : EvidenceValid (artifactOf p a)) => ?_).extend.extend
              refine ⟨{ declarations, h with nodes := ?_ },capped⟩
              intro i n get
              refine ok_ i n ?_ get
              have := (List.getElem?_eq_some_iff.mp get).1
              simpa [artifactOf] using this

/-- Structural validation returns for every program and every annotations. An accepted artifact is
valid. A rejected artifact has the defect that the reason names. A stop is a request that the
machine does not pass. -/
theorem validation_returns (physical : ValidationHost host m live s entry g)
    (here : live start prior) (paid : Passed m prior)
    (p : ir.program.Program) (a : ir.annotations.Annotations)
    (room : p.measures.val.length < nameLimit → p.measures.val.length ≤ measuresRoom) :
    ∃ (events : List Event) (finish : M) (q : ir.program.Program),
      (∃ verdict, plan.admission.validate host start p a = ok (.Ok verdict,finish,q) ∧
        live finish (prior ++ events) ∧ Passed m (prior ++ events) ∧
        VerdictSays (artifactOf p a) verdict) ∨
      ∃ reason, plan.admission.validate host start p a = ok (.Err reason,finish,q) ∧
        GrowthStop m (prior ++ events) reason := by
  obtain ⟨⟨result,finish,q⟩,run,events,granted,stopped⟩ := spec_imp_exists
    (validate_ends physical here paid p a room)
  refine ⟨events,finish,q,?_⟩
  cases result with
  | Ok verdict => exact .inl ⟨verdict,run,granted verdict rfl⟩
  | Err reason => exact .inr ⟨reason,run,stopped reason rfl⟩

/-- A call that returns a verdict accepts exactly the valid artifacts. -/
theorem validation_accepts (physical : ValidationHost host m live s entry g)
    (here : live start prior) (paid : Passed m prior)
    {p q : ir.program.Program} {a : ir.annotations.Annotations} {finish : M}
    {verdict : core.result.Result (alloc.vec.Vec U64) plan.admission.Invalid}
    (room : p.measures.val.length < nameLimit → p.measures.val.length ≤ measuresRoom)
    (returned : plan.admission.validate host start p a = ok (.Ok verdict,finish,q)) :
    (∃ sizes, verdict = .Ok sizes) ↔ (artifactOf p a).Valid := by
  have ended := validate_ends physical here paid p a room
  rw [returned,spec_ok] at ended
  obtain ⟨_,_,_,said⟩ := ended.opened
  cases verdict with
  | Ok sizes => exact iff_of_true ⟨sizes,rfl⟩ said.1
  | Err reason => exact iff_of_false (fun ⟨_,eq⟩ => by cases eq) (Defect.Holds.invalid said)

/-- On a target of 64 bits the count of the measures is within the room of the dimensions. -/
theorem measures_within_room (wide : System.Platform.numBits = 64) (n : Nat)
    (named : n < nameLimit) : n ≤ measuresRoom := by
  have : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max,Usize.numBits,UScalarTy.numBits,wide]
  unfold nameLimit at named
  omega

/-- On a target of 64 bits validation returns for every artifact, without a premise on a count. -/
theorem validation_returns_wide (wide : System.Platform.numBits = 64)
    (physical : ValidationHost host m live s entry g)
    (here : live start prior) (paid : Passed m prior)
    (p : ir.program.Program) (a : ir.annotations.Annotations) :
    ∃ (events : List Event) (finish : M) (q : ir.program.Program),
      (∃ verdict, plan.admission.validate host start p a = ok (.Ok verdict,finish,q) ∧
        live finish (prior ++ events) ∧ Passed m (prior ++ events) ∧
        VerdictSays (artifactOf p a) verdict) ∨
      ∃ reason, plan.admission.validate host start p a = ok (.Err reason,finish,q) ∧
        GrowthStop m (prior ++ events) reason :=
  validation_returns physical here paid p a (measures_within_room wide _)

/-! A refusal names a call of the host. -/

theorem FreshHost.asked {T : Type} {stride : Usize} (h : FreshHost T host m live stride) :
    FreshHost T host (asked host m live start prior) (askedLive host m live start prior)
      stride := by
  refine ⟨fun here => h.layout here.1,?_⟩
  intro s events here n positive small
  obtain ⟨next,call,resume⟩ := h.grow here.1 n positive small
  have layout := h.layout here.1
  have over : (0#usize).val < n.val := by simpa using positive
  cases decision : m.grants events (n.val * stride.val) with
  | true =>
    rw [decision] at call
    rw [asked_grants decision]
    exact ⟨next,call,fun _ => ⟨resume decision,.grow here.2 layout over small call⟩⟩
  | false =>
    rw [decision] at call
    have no : (Execution.asked host m live start prior).grants events
        (n.val * stride.val) = false := by
      simp only [Execution.asked]
      rw [ite_eq_left ⟨s,here,T,_,_,stride,n,next,layout,over,rfl,small,call⟩]
      exact decision
    rw [no]
    exact ⟨next,call,fun yes => absurd yes (by decide)⟩

theorem BinderHost.asked {b : BinderLayout} (h : BinderHost host m live b) :
    BinderHost host (asked host m live start prior) (askedLive host m live start prior) b :=
  ⟨h.ids.imp fun _ x => ⟨x.1,FreshHost.asked x.2⟩,
    h.dimensions.imp fun _ x => ⟨x.1,FreshHost.asked x.2⟩,
    h.keys.imp fun _ x => ⟨x.1,FreshHost.asked x.2⟩,
    h.binders.imp fun _ x => ⟨x.1,FreshHost.asked x.2⟩⟩

theorem ValidationHost.asked (h : ValidationHost host m live s entry g) :
    ValidationHost host (asked host m live start prior) (askedLive host m live start prior)
      s entry g where
  observed :=
    { width := h.observed.width
      words := FreshHost.asked h.observed.words
      copies := BinderHost.asked h.observed.copies
      limbs := FreshHost.asked h.observed.limbs
      dimensionRows := FreshHost.asked h.observed.dimensionRows
      operandsCopy := FreshHost.asked h.observed.operandsCopy
      pendingNames := fun q here => (h.observed.pendingNames q here.1).imp fun _ x => x.asked here
      dimensionTerms := fun q here =>
        (h.observed.dimensionTerms q here.1).imp fun _ x => x.asked here
      measureQueue := fun q here => (h.observed.measureQueue q here.1).imp fun _ x => x.asked here
      rankingQueue := fun q here =>
        (h.observed.rankingQueue q here.1).imp fun _ x => x.asked here }
  index := ⟨h.index.width,FreshHost.asked h.index.slots,
    fun e here => (h.index.entries e here.1).asked here⟩
  wide := FreshHost.asked h.wide
  flags := FreshHost.asked h.flags

/-- A stop for a refusal names a call: calls of the host reach a live state from the start of
validation, and there the host answers a growth above the reported capacity with `false`. -/
theorem validation_refused (physical : ValidationHost host m live s entry g)
    (passes : ∀ {s xs}, live s xs → Passed m xs)
    (here : live start prior)
    {p q : ir.program.Program} {a : ir.annotations.Annotations} {finish : M}
    (room : p.measures.val.length < nameLimit → p.measures.val.length ≤ measuresRoom)
    (returned : plan.admission.validate host start p a = ok (.Err .Refused,finish,q)) :
    RefusedCall host m live start prior .Refused := by
  have ended := validate_ends (physical.asked (start := start) (prior := prior)) ⟨here,.start⟩
    (asked_passed (passes here)) p a room
  rw [returned,spec_ok] at ended
  obtain ⟨_,_,stop⟩ := ended
  exact refused_growth passes (passes here) rfl (stop _ rfl)

end Lemma.Link.Admission
