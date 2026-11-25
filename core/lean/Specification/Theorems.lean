import Specification.Answers
import Specification.Approximations
import Specification.Dimensions
import Specification.Explanation
import Specification.Owners
import Specification.Sources
import Specification.Typing

/-! The theorems of `CORE.md` 12, as propositions. `Proofs/Theorems.lean` has a theorem for each of
them, with the name of the proposition in lower case.

`PlanLaw`, `IntakeLaw` and `EvalLaw` (`Core.lean`), and `SweepLaw` (`Sweeps.lean`), say what
the functions do. The propositions below are about the answers that the functions give. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Specification

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout

/-! ## 1. Type soundness -/

/-- Every frame is well typed for a scope. Its instance is one of the scope's definition; it has a
binding of the declared type for every implicit parameter, the root binding for a fixed one, and
for every variable of the scope one of the variable's type. -/
def FramesTyped : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ (i : Nat) frame, answer.frames.val[i]? = some frame →
    ∃ scope, FrameOk p answer.frames.val i frame scope

/-- The frame of every entry is well typed for the scope in which its term is typed. -/
def PlacesTyped : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∃ frame node scope,
    answer.frames.val[e.place.frame.val]? = some frame ∧
    p.terms.val[e.place.term.val]? = some node ∧ frame.scope = node.scope ∧
    FrameOk p answer.frames.val e.place.frame.val frame scope ∧
    Scoped p e.place.term node ∧ Typed p node

/-- Every outcome has the type of its term. -/
def OutcomesTyped : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, WellTyped p answer.frames.val e.place e.outcome

/-- A value of a type without an owner has none. -/
def ValuesUnowned : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ node, p.terms.val[e.place.term.val]? = some node →
  ∀ m, measureOf node.ty = some m → m.owned = .None →
  ∀ v, out e.outcome = .value v → ∀ owner, HasOwner v owner → owner = none

/-- A value of a type owned by a path is owned by the instance that the path denotes. -/
def ValuesOwnedBy : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ node, p.terms.val[e.place.term.val]? = some node →
  ∀ m path, measureOf node.ty = some m → m.owned = .By path →
  ∀ v, out e.outcome = .value v → ∀ owner, HasOwner v owner →
    ∃ w, owner = some w ∧ PathAt p answer e.place.frame path w

/-- So is an element of a list that is a value. -/
def ElementsOwnedBy : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ node, p.terms.val[e.place.term.val]? = some node →
  ∀ m path, measureOf node.ty = some m → m.owned = .By path →
  ∀ es v, out e.outcome = .value (.list es) → Thunk.ready v ∈ es →
  ∀ owner, HasOwner v owner → ∃ w, owner = some w ∧ PathAt p answer e.place.frame path w

/-- So is the value of an element of a list that is a place. -/
def PlaceElementsOwnedBy : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ node, p.terms.val[e.place.term.val]? = some node →
  ∀ m path, measureOf node.ty = some m → m.owned = .By path →
  ∀ es, out e.outcome = .value (.list es) →
  ∀ x ∈ answer.entries.val, Thunk.place x.place ∈ es →
  ∀ v, out x.outcome = .value v → ∀ owner, HasOwner v owner →
    ∃ w, owner = some w ∧ PathAt p answer e.place.frame path w

/-- The owner of a value is an instance of an owner of the family, which declares every dynamic unit
of the type. -/
def OwnerDeclares : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ node, p.terms.val[e.place.term.val]? = some node →
  ∀ m, measureOf node.ty = some m → ∀ v, out e.outcome = .value v →
  ∀ w, (HasOwner v (some w) ∨ ∃ es x, v = .list es ∧ Thunk.ready x ∈ es ∧ HasOwner x (some w)) →
    ∃ f d, answer.frames.val[w.val]? = some f ∧ scopeAt p f = some (.Definition d) ∧
      IsOwner p m.family d ∧ ∀ u ∈ m.units.val, IsDeclared p m.family u d

/-- Every measure operand of a `keep` result has the owner of the result, or none. -/
def KeepOwner : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ node, p.terms.val[e.place.term.val]? = some node →
  ∀ op es j, node.term = .Sized op es (.Keep j) →
  ∀ q F owner, out e.outcome = .value (.measure q F owner) →
  ∀ x ∈ answer.entries.val, ∀ a ∈ es.val, x.place = (⟨e.place.frame, a⟩ : Place) →
  ∀ q' F' owner', out x.outcome = .value (.measure q' F' owner') →
    owner' = none ∨ owner' = owner

/-- A measure literal reads its owner, and the scale of its unit in that owner. -/
def QuantityScales : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ node, p.terms.val[e.place.term.val]? = some node →
  ∀ q, node.term = .Quantity q →
  ∀ r ∈ e.reads.val, ∀ x, answer.entries.val[r.val]? = some x →
    ∃ o, q.owner = some o ∧ (x.place = (⟨e.place.frame, o⟩ : Place) ∨
      InstanceAt answer ⟨e.place.frame, o⟩ x.place.frame ∧
        ScaleIn p answer q.family [q.unit] x.place)

/-- `e in u` reads `e`, and the scale of `u` in the owner of the value of `e`. -/
def MagnitudeScales : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ node, p.terms.val[e.place.term.val]? = some node →
  ∀ m, node.term = .Magnitude m →
  ∀ r ∈ e.reads.val, ∀ x, answer.entries.val[r.val]? = some x →
    x.place = (⟨e.place.frame, m.measure⟩ : Place) ∨
      ScaleIn p answer m.family [m.unit] x.place ∧ ∃ y ∈ answer.entries.val, ∃ q F,
        y.place = (⟨e.place.frame, m.measure⟩ : Place) ∧
        out y.outcome = .value (.measure q F (some x.place.frame))

/-- A request value reads the owner of its parameter, and the scales of the units that it is in, in
that owner. -/
def GivenScales : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ node, p.terms.val[e.place.term.val]? = some node →
  ∀ x : Usize, node.term = .Given x →
  ∀ r ∈ e.reads.val, ∀ y, answer.entries.val[r.val]? = some y →
    ∃ frame definition parameter m g o,
      answer.frames.val[e.place.frame.val]? = some frame ∧
      definitionAt p answer.frames.val e.place.frame = some definition ∧
      definition.parameters.val[x.val]? = some parameter ∧ provided request frame x = some g ∧
      measureOf parameter.declared = some m ∧ parameter.owner = some o ∧
      (y.place = (⟨e.place.frame, o⟩ : Place) ∨
        InstanceAt answer ⟨e.place.frame, o⟩ y.place.frame ∧
          ScaleIn p answer m.family (givenUnits g) y.place)

/-- `e in u` with a dynamic `u` finds the scale of `u`: the value of `e` has an owner, and its
definition gives `u` a scale term, which is read in that owner. -/
def MagnitudeFound : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ node, p.terms.val[e.place.term.val]? = some node →
  ∀ m, node.term = .Magnitude m →
  ∀ unit declarers, unitOf p m.family m.unit = some unit → unit.scale = .Dynamic declarers →
  ∀ y ∈ answer.entries.val, y.place = (⟨e.place.frame, m.measure⟩ : Place) →
  ∀ q F owner, out y.outcome = .value (.measure q F owner) →
    ∃ w f d t, owner = some w ∧ answer.frames.val[w.val]? = some f ∧
      scopeAt p f = some (.Definition d) ∧ declarerOf declarers.val d = some t ∧
      ∃ r ∈ e.reads.val, ∃ x, answer.entries.val[r.val]? = some x ∧
        x.place = (⟨w, t⟩ : Place)

/-! ## 2. The answer exists, and nothing else is evaluated -/

/-- There is an answer for the swept places, with as many entries as the bound at most. -/
def SweepExists : Prop := ∀ p rk limits plan sent request,
  planning.plan p rk limits = ok (.Accepted plan) → evaluation.intake.intake plan sent = ok (.Accepted ⟨plan, request⟩) →
  ∃ answer, evaluation.sweep.sweep ⟨plan, request⟩ = ok answer ∧ IsSweep p request answer ∧
    answer.entries.val.length ≤ plan.bound.val

/-- Every entry of an answer is of a result, or is read by a later entry. -/
def EvalNeeded : Prop := ∀ p rk limits plan sent request answer,
  planning.plan p rk limits = ok (.Accepted plan) → evaluation.intake.intake plan sent = ok (.Accepted ⟨plan, request⟩) →
  evaluation.eval ⟨plan, request⟩ = ok answer → ∀ i < answer.entries.val.length,
  (∃ n ∈ answer.outlets.val, n.val = i) ∨ ReadLater answer.entries.val i

/-- Every entry of an answer is reached from a result by what entries read. -/
def EvalReached : Prop := ∀ p rk limits plan sent request answer,
  planning.plan p rk limits = ok (.Accepted plan) → evaluation.intake.intake plan sent = ok (.Accepted ⟨plan, request⟩) →
  evaluation.eval ⟨plan, request⟩ = ok answer → ∀ i < answer.entries.val.length,
  ∃ n ∈ answer.outlets.val, ReadFrom answer n.val i

/-- Every entry of a sweep is reached from a swept entry by what entries read. -/
def SweepReached : Prop := ∀ p request answer, IsSweep p request answer →
  ∀ i < answer.entries.val.length, ∃ n ∈ answer.outlets.val, ReadFrom answer n.val i

/-! ## 3. Determinism -/

/-- The plans of one program accept a request as one. -/
def AcceptedOnce : Prop := ∀ p rk rk' limits limits' plan plan' sent request request',
  planning.plan p rk limits = ok (.Accepted plan) →
  planning.plan p rk' limits' = ok (.Accepted plan') →
  evaluation.intake.intake plan sent = ok (.Accepted ⟨plan, request⟩) →
  evaluation.intake.intake plan' sent = ok (.Accepted ⟨plan', request'⟩) → request = request'

/-- One program and one request have one answer, but for the numbers of its frames. Entries at the
same place have the same outcome, and read the same places in the same order. -/
def Determinism : Prop := ∀ p limits limits' request A A',
  Obtained p limits request A → Obtained p limits' request A' →
  ∀ e ∈ A.entries.val, ∀ e' ∈ A'.entries.val,
  SamePlace A.frames.val A'.frames.val e.place e'.place →
    SameOut A.frames.val A'.frames.val (out e.outcome) (out e'.outcome) ∧
    ∃ reads reads' : List Place,
      readPlaces A.entries.val e.reads.val = reads.map some ∧
      readPlaces A'.entries.val e'.reads.val = reads'.map some ∧
      List.Forall₂ (SamePlace A.frames.val A'.frames.val) reads reads'

/-- The swept places are determined: two sweeps of one program and one request have the same swept
entries. -/
def SweptAgree : Prop := ∀ p limits limits' request A A',
  Obtained p limits request A → Obtained p limits' request A' →
  IsSwept p A → IsSwept p A' → SameSwept A A'

/-! ## 4. Provenance -/

/-- A veto is that of an entry that is read for it, that is a site of its message, and that reads no
veto. -/
def VetoSource : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ (i : Nat) e, answer.entries.val[i]? = some e → ∀ m, out e.outcome = .veto m →
    ∃ j e' node, ReadFrom answer i j ∧ answer.entries.val[j]? = some e' ∧
      out e'.outcome = .veto m ∧
      (∀ x ∈ e'.reads.val, ∀ e'', answer.entries.val[x.val]? = some e'' →
        ¬ (out e''.outcome).IsVeto) ∧
      p.terms.val[e'.place.term.val]? = some node ∧
      Provenance.Site p request answer.frames.val (Provenance.analyses answer) node.term e'.place m

/-- What an entry waits for, has a site among what is read for it. -/
def Awaited (p : Program) (request : Request) (answer : Answer) (i : Nat) (n : Place × Lack) : Prop :=
  ∃ j e node, ReadFrom answer i j ∧ answer.entries.val[j]? = some e ∧
    p.terms.val[e.place.term.val]? = some node ∧
    Provenance.NeedSite p request answer.frames.val (Provenance.analyses answer) node.term e.place
      n

/-- The place of a key, which is that of its parameter, is among what is read for an entry. -/
def ReadsKey (answer : Answer) (i : Nat) (key : Place) : Prop :=
  ∃ j, ReadFrom answer i j ∧ (answer.entries.val[j]?).map (·.place) = some key

/-- What is waited for is some keys, and each has a site among what is read. -/
def WaitSource : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ (i : Nat) e, answer.entries.val[i]? = some e →
  ∀ N, out e.outcome = .waits N → N.Nonempty ∧ ∀ n ∈ N, Awaited p request answer i n

/-- So is the parameter of every key that is waited for, but for what the place of a request value waits
for: its parameter reads it. -/
def WaitRead : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ (i : Nat) e, answer.entries.val[i]? = some e → NotGiven p e.place →
  ∀ N, out e.outcome = .waits N → ∀ n ∈ N, ReadsKey answer i n.1

/-- A result is not at the place of a request value, so both hold of every result. -/
def ResultsWait : Prop := ∀ p rk limits plan sent request answer,
  planning.plan p rk limits = ok (.Accepted plan) →
  evaluation.intake.intake plan sent = ok (.Accepted ⟨plan, request⟩) →
  evaluation.eval ⟨plan, request⟩ = ok answer →
  ∀ n ∈ answer.outlets.val, ∀ e, answer.entries.val[n.val]? = some e →
  ∀ N, out e.outcome = .waits N → N.Nonempty ∧
    ∀ x ∈ N, Awaited p request answer n.val x ∧ ReadsKey answer n.val x.1

/-- Nor is a swept place, so both hold of every swept place. -/
def SweptWait : Prop := ∀ p limits request answer, Obtained p limits request answer →
  IsSwept p answer → ∀ n ∈ answer.outlets.val, ∀ e, answer.entries.val[n.val]? = some e →
  ∀ N, out e.outcome = .waits N → N.Nonempty ∧
    ∀ x ∈ N, Awaited p request answer n.val x ∧ ReadsKey answer n.val x.1

/-! ## 5. Explanation faithfulness -/

/-- The outcome of a place, and what it reads, in order, are determined by the outcomes of what it
reads. -/
def RuleReads : Prop := ∀ p request frames α β place a a' reads reads' term,
  Explanation.Once frames → Explanation.ListsWithin α →
  Rule p request frames α place a reads term → Rule p request frames β place a' reads' term →
  (∀ pl ∈ reads, α pl = β pl) → a = a' ∧ reads = reads'

/-- The explanation of an entry gives its outcome, and what it reads: analyses that are by the rules at
the places of the explanation do, whatever they are elsewhere. -/
def Explained : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ β (i : Nat) e, answer.entries.val[i]? = some e → Explanation.Explains p request answer β i →
    β e.place = out e.outcome ∧
    ∀ node reads, p.terms.val[e.place.term.val]? = some node →
      Rule p request answer.frames.val β e.place (β e.place) reads node.term →
      readPlaces answer.entries.val e.reads.val = reads.map some

/-! ## 6. Dimension soundness -/

/-- The measure values that an operator of one family reads are of one family, and for `e in u` it
is that of `u`. -/
def OneFamily : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ node, p.terms.val[e.place.term.val]? = some node →
  TakesOneFamily node.term →
    ∃ F, ReadsFamily answer e F ∧ ∀ m, node.term = .Magnitude m → F = m.family

/-- The two ends of a range of measures are of one family. -/
def RangeFamily : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ v a b, out e.outcome = .value v →
  IsOrHolds v (.range a b) → ∀ F G, HasFamily a F → HasFamily b G → F = G

/-! ## 7. Stability

`Stability` (`Stability.lean`) is the theorem for any two answers whose frames are made as those of
an evaluation; `AnswersStable` is for answers of the functions. -/

/-- More data never changes what is determined: a value stays the same value, and a veto stays a
veto. -/
def AnswersStable : Prop := ∀ p limits request request' answer answer',
  Obtained p limits request answer → Obtained p limits request' answer' →
  More p request request' answer answer' →
  ∀ e ∈ answer.entries.val, ∀ e' ∈ answer'.entries.val,
  SamePlace answer.frames.val answer'.frames.val e.place e'.place →
  SameAt p request request' answer answer' e.place e'.place →
    Stays answer.frames.val answer'.frames.val (out e.outcome) (out e'.outcome)

/-! ## 8. The approximate functions (8.3) -/

def SqrtApproximates : Prop := ∀ (kind : ℚ → Val) (q : ℚ), Fits q →
  Approximated kind √(q : ℝ) (0 ≤ q) (approximated kind (math.approximate.sqrt (representation q))) ∧
    approximated kind (math.approximate.sqrt (representation q)) ≠ .veto .NotDecided

def SinApproximates : Prop := ∀ (kind : ℚ → Val) (q : ℚ), Fits q →
  Approximated kind (Real.sin q) True (approximated kind (math.approximate.sin (representation q)))

def CosApproximates : Prop := ∀ (kind : ℚ → Val) (q : ℚ), Fits q →
  Approximated kind (Real.cos q) True (approximated kind (math.approximate.cos (representation q)))

def TanApproximates : Prop := ∀ (kind : ℚ → Val) (q : ℚ), Fits q →
  Approximated kind (Real.tan q) True (approximated kind (math.approximate.tan (representation q))) ∨
    approximated kind (math.approximate.tan (representation q)) = .veto .NotDecided ∧
      Approximate.NearPole q

def AsinApproximates : Prop := ∀ (kind : ℚ → Val) (q : ℚ), Fits q →
  Approximated kind (Real.arcsin q) (|q| ≤ 1)
    (approximated kind (math.approximate.asin (representation q)))

def AcosApproximates : Prop := ∀ (kind : ℚ → Val) (q : ℚ), Fits q →
  Approximated kind (Real.arccos q) (|q| ≤ 1)
    (approximated kind (math.approximate.acos (representation q)))

def AtanApproximates : Prop := ∀ (kind : ℚ → Val) (q : ℚ), Fits q →
  Approximated kind (Real.arctan q) True (approximated kind (math.approximate.atan (representation q)))

def LogApproximates : Prop := ∀ (kind : ℚ → Val) (q : ℚ), Fits q →
  Approximated kind (Real.log q) (0 < q) (approximated kind (math.approximate.log (representation q)))

def ExpApproximates : Prop := ∀ (kind : ℚ → Val) (q : ℚ), Fits q →
  Approximated kind (Real.exp q) True (approximated kind (math.approximate.exp (representation q)))

/-- A power of two rational numbers. -/
def PowerApproximates : Prop := ∀ (kind : ℚ → Val) (x y : ℚ), Fits x → Fits y →
  if x = 0 ∧ y < 0 then
    approximated kind (math.approximate.power (representation x) (representation y)) =
      .veto .DivisionByZero
  else Approximated kind (Approximate.realPower x y) (¬ (x < 0 ∧ Even y.den))
    (approximated kind (math.approximate.power (representation x) (representation y)))

/-! ## 9. List keys -/

/-- Every key of an index contains a value: some values match it. -/
def KeysContain : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ es, out e.outcome = .value (.index es) →
  ∀ k ∈ es, ∃ vs, KeyMatches k.2 vs

/-- No values match the keys of two entries of an index. -/
def KeysDistinct : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ es, out e.outcome = .value (.index es) →
  ∀ (i j : Nat) a b vs, es[i]? = some a → es[j]? = some b → KeyMatches a.2 vs → KeyMatches b.2 vs →
    i = j

/-- A lookup that gives a value gives the instance of an entry of the index whose key matches the
values. By `KeysDistinct` there is only one. -/
def LookupFinds : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ node, p.terms.val[e.place.term.val]? = some node →
  ∀ operands, node.term = .Primitive .Lookup operands →
  ∀ v, out e.outcome = .value v →
    ∃ a rest es vs key row k, operands.val = a :: rest ∧
      analysisAt answer.entries.val ⟨e.place.frame, a⟩ = .value (.index es) ∧
      List.Forall₂ (fun x w =>
        analysisAt answer.entries.val ⟨e.place.frame, x⟩ = .value w) rest vs ∧
      (vs.map base).mapM keyPart = some key ∧ v = .instance row ∧ (row, k) ∈ es ∧
      KeyMatches k key

/-- An index of a list holds the entries of every element, in order. -/
def IndexHolds : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ node, p.terms.val[e.place.term.val]? = some node →
  ∀ each, node.term = .Each each → each.operator = .Index →
  ∀ v, out e.outcome = .value v →
    ∃ elements ks vs,
      analysisAt answer.entries.val ⟨e.place.frame, each.list⟩ = .value (.list elements) ∧
      AreElements answer.frames.val ks e.place each.scope elements ∧
      List.Forall₂ (fun k w =>
        analysisAt answer.entries.val ⟨k, each.body⟩ = .value w) ks vs ∧
      v = .index (vs.flatMap entriesOf)

end Lemma.Specification
