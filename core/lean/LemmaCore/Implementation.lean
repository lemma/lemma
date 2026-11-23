module

public import LemmaCore.Statements

/-!
# What an implementation of the IR must satisfy, stated

The theorems that link an implementation to the specification, as propositions over any
implementation. They are written before an implementation exists; it is done when they are
proven for it. Through them it inherits the theorems of `LemmaCore.Statements`.

An implementation is a checker, an evaluator and primitives, with the data they work on and
what that data represents. A function that panics or does not return has no result, written
`none`.
-/

@[expose] public section
namespace LemmaCore

/-- The answer of an evaluator for one occurrence: its analysis (`CORE.md` 10.2) and the
occurrences it demanded, in order, each with its outcome (`CORE.md` 10.1). -/
structure Answer (C : Carrier) where
  ana : Ana C
  demanded : List (Frame C × Term C × Outcome C)

/-- An implementation of the IR. -/
structure Implementation where
  C : Carrier
  /-- Its primitives (`CORE.md` 8.1). -/
  pr : Prim C
  /-- Its programs, requests and occurrences, and what they represent. -/
  Prog : Type
  prog : Prog → Program C
  Req : Type
  req : Req → Request C
  Occurrence : Type
  frame : Occurrence → Frame C
  term : Occurrence → Term C
  /-- Its checker: accepted or rejected. -/
  check : Prog → Option Bool
  /-- Its evaluator. -/
  eval : Prog → Req → Occurrence → Option (Answer C)

namespace Implementation
variable (I : Implementation)

/-! ## 0. The data -/

/-- Every program and every request within stated limits, and every swept occurrence, has a
representation. Without it the theorems below would hold of an implementation that represents
nothing. A machine represents programs and requests of bounded size, so the limits are part
of the statement. -/
def Represents (fitsP : Program I.C → Prop) (fitsR : Request I.C → Prop) : Prop :=
  (∀ P, fitsP P → ∃ p, I.prog p = P) ∧ (∀ σ, fitsR σ → ∃ r, I.req r = σ) ∧
    ∀ p r Φ e, Swept I.pr (I.prog p) (I.req r) Φ e → ∃ o, I.frame o = Φ ∧ I.term o = e

/-! ## 1 and 2. The checker -/

/-- 1. The checker always answers. -/
def CheckTotal : Prop := ∀ p, (I.check p).isSome

/-- 2. The checker is right: it accepts exactly the accepted programs (`CORE.md` 6.5). -/
def CheckRight : Prop := ∀ p, I.check p = some true ↔ Accepted (I.prog p)

/-! ## 3, 4 and 5. The evaluator -/

/-- An accepted program, a well-formed request, and an occurrence that a response shows: a
swept occurrence, which the root results are (`CORE.md` 10.4). -/
def Asked (p : I.Prog) (r : I.Req) (o : I.Occurrence) : Prop :=
  Accepted (I.prog p) ∧ ReqOK (I.prog p) I.pr (I.req r) ∧
    Swept I.pr (I.prog p) (I.req r) (I.frame o) (I.term o)

/-- 3. The evaluator always answers. -/
def EvalTotal : Prop := ∀ p r o, I.Asked p r o → (I.eval p r o).isSome

/-- 4. The evaluator is right: its answer is the analysis the specification gives, so the
same value, or the same veto with the same reason, and the same open and asked keys. -/
def EvalRight : Prop :=
  ∀ p r o a, I.Asked p r o → I.eval p r o = some a →
    ∃ n nd, LemmaCore.eval I.pr (I.prog p) (I.req r) n (I.frame o) (I.term o) = .ok nd ∧
      a.ana.Same nd.ana

/-- 5. The explanation is right: exactly the demanded occurrences, in order, with their
outcomes (`CORE.md` 10.1). -/
def ExplanationRight : Prop :=
  ∀ p r o a, I.Asked p r o → I.eval p r o = some a →
    ∃ n nd, LemmaCore.eval I.pr (I.prog p) (I.req r) n (I.frame o) (I.term o) = .ok nd ∧
      List.Forall₂ (fun x y => x.1 = y.Φ ∧ x.2.1 = y.e ∧ x.2.2.Same y.out)
        a.demanded (nd.demanded (I.frame o) (I.term o))

/-! ## 6. The primitives -/

/-- The operators of exact arithmetic (`CORE.md` 8.2). `pow` is exact with an integer
exponent. -/
def exactOps : List Op := [.add, .sub, .mul, .div, .mod, .abs, .round, .floor, .ceil, .toNumber,
  .toRatio]

/-- The approximate functions (`CORE.md` 8.3), and `pow`. -/
def approxOps : List Op := [.sqrt, .sin, .cos, .tan, .asin, .acos, .atan, .log, .exp, .pow]

/-- The operators of `ops` are the functions of `NumDef`, on operands of the kinds the
operator table admits. -/
def Numeric (ops : List Op) : Prop :=
  ∀ op ∈ ops, ∀ ks b vs qs o, OpRow op ks b → vs.length = ks.length →
    (∀ p ∈ vs.zip ks, p.1.HasBKind p.2) → vs.mapM Value.rat? = some qs → NumDef op qs o →
    I.pr.apply op vs = o.toPrim b

/-- 6a. Exact arithmetic is exact. -/
def ExactRight : Prop := I.Numeric exactOps

/-- 6b. Approximation is correct to the last digit: the exact value when it is rational,
otherwise the nearest multiple of `10^-28`. -/
def ApproxRight : Prop := I.Numeric approxOps

/-- 6c. Order, equality, dates and the calendar follow `CORE.md` 8.1 and 8.4. With 6a and
6b, the whole primitive interface and contract. -/
def PrimitivesRight : Prop := I.pr.Interface ∧ I.pr.Contract

/-! ## The whole -/

/-- An implementation is correct, for programs and requests within the limits `fitsP` and
`fitsR`. -/
structure Correct (fitsP : Program I.C → Prop) (fitsR : Request I.C → Prop) : Prop where
  represents : I.Represents fitsP fitsR
  checkTotal : I.CheckTotal
  checkRight : I.CheckRight
  evalTotal : I.EvalTotal
  evalRight : I.EvalRight
  explanationRight : I.ExplanationRight
  exact : I.ExactRight
  approx : I.ApproxRight
  primitives : I.PrimitivesRight

end Implementation

end LemmaCore
