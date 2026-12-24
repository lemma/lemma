module
public import Proofs.Veto.PublicInputs
public import Proofs.Veto.ScalarPartialProbe
public import Proofs.Veto.LabelExactBoundary

@[expose] public section

namespace Lemma.Ir

open ScalarRoutes

variable {c : Ctx} {A : Annotations} {D : Definition} {m : MemberDecl}
  {l out : Nat} {x : Expr} {labels : Bool → List Nat}

/-- With an unanswered guard either route can establish a Boolean.
    The rest of the partial request may already contain supplied inputs.
    Repeated guards, references and shared inspection leaves are allowed. -/
theorem ExactInputsAt.missing_probes (setup : Setup c A) (root : RootGuard c D l m)
    (missing : c.req [.label l] = none)
    (target : c.RootPlace ⟨c.rootInstance.frame out,x⟩)
    (paths : ∀ b, ProbePath D l b x (labels b)) :
    ExactInputsAt c A ⟨c.rootInstance.frame out,x⟩
      (fun k => c.req k = none ∧ ∃ b, Reads (labels b) k) (fun k => ∀ b, Reads (labels b) k) := by
  let routes : Bool → Paths := fun d => {labels d}
  have regions : ∀ d, Region c D l d x {v | ∃ b, v = .bool b} (routes d) :=
    fun d => (paths d).region
  have support : ScalarRoutes.Covered c D x routes Set.univ := by
    rintro k ⟨_,_,d,xs,mem,read⟩
    have eq : xs = labels d := mem
    subst xs
    exact (paths d).support_when root (.inl missing) read
  intro k
  simpa [Candidate,routes] using ExactInputsAt.partial_routes setup root target regions
    .unrestricted support k

/-- After supply, a missing input mentioned only in the opposite arm
    is irrelevant. The mandatory test still uses both decisions. -/
theorem ExactInputsAt.supplied_probes {b : Bool} (setup : Setup c A) (root : RootGuard c D l m)
    (supplied : c.req [.label l] = some (.bool b))
    (target : c.RootPlace ⟨c.rootInstance.frame out,x⟩)
    (paths : ∀ d, ProbePath D l d x (labels d)) :
    ExactInputsAt c A ⟨c.rootInstance.frame out,x⟩
      (fun k => c.req k = none ∧ Reads (labels b) k) (fun k => ∀ d, Reads (labels d) k) := by
  obtain ⟨r,residual,reads⟩ := (paths b).remaining root supplied
  intro k
  obtain ⟨_,semantic,required,necessary,_⟩ :=
    ScalarRoutes.supplied_probes (EmptyQuery.setup setup.planned setup.ann) setup root supplied
      target paths (Set.mem_univ _) k
  refine ⟨⟨?_,fun h => GuardedDemand.cover setup (semantic.mpr h)⟩,semantic,required,necessary⟩
  intro hit
  obtain ⟨_,_,_,_,_,missing,_⟩ := hit.source
  exact ⟨missing,reads k (residual.bound setup root.definition hit.source)⟩

/-- A precision boundary outside the compatible-route fragment.
    A supplied zero cannot change. The graph nevertheless retains the
    unanswered guard, even though neither arm can yield a value. -/
theorem Answering.supplied_zero_query {F : Functions} {W : Works} {es : List Entry}
    {graphs : KeyGraph × KeyGraph} {ty : Ty} {goal i : Nat} {n : MemberDecl}
    (answers : Answering F W) (precision : c.δ = F.precision)
    (fits : c.Representable) (setup : Setup c A) (total : F.total c A = .returned es)
    (root : RootGuard c D l m) (missing : c.req [.label l] = none)
    (member : D.member i = some n) (input : n.expr = .given i none)
    (number : n.ty = .elem .number) (zero : c.req [.label i] = some (.num 0))
    (target : c.RootPlace ⟨c.rootInstance.frame out,
      .choose (.prim .div [.number 1,.name i]) [(.name l,.violate goal [] ty)] ty⟩)
    (query : F.query c A ⟨c.rootInstance.frame out,
      .choose (.prim .div [.number 1,.name i]) [(.name l,.violate goal [] ty)] ty⟩ = .returned graphs) :
    let π : Place := ⟨c.rootInstance.frame out,
      .choose (.prim .div [.number 1,.name i]) [(.name l,.violate goal [] ty)] ty⟩
    graphs.1.Spells [.label l] ∧ NoCompletion c A π ∧ ∀ k, ¬ SemanticNeeded c A π k := by
  intro π
  obtain ⟨_,_,contract⟩ := (answers.2.2.2.2.1 c A precision fits setup).2.2.1
  have entry := (contract.sound es total).2.1 π (.root target)
  have path := ((answers.2.2.2.2.2 c A es π precision fits setup total entry).2.1.sound graphs query).1
  obtain ⟨retained,blocked,none⟩ := supplied_zero_label setup (EmptyQuery.setup setup.planned setup.ann)
    root missing member input number zero target Set.univ
  exact ⟨(path _).mp retained,blocked,none⟩

end Lemma.Ir
