import Specification.Answers
import Specification.Approximations
import Specification.Dimensions
import Specification.Explanation
import Specification.Owners
import Specification.Sources
import Specification.Typing

/-! The theorems of `CORE.md` 12, as propositions. `Proofs/Theorems.lean` has a theorem for each of
them, with the name of the proposition in lower case.

`PlanLaw`, `IntakeLaw` and `EvalLaw` (`Core.lean`), and `SweepLaw` (`ChangePoints.lean`), say what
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
  ∀ e ∈ answer.entries.val, WellTyped p answer.frames.val e.place e.analysis.outcome

/-- A value of a type without an owner has none. -/
def ValuesUnowned : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ node, p.terms.val[e.place.term.val]? = some node →
  ∀ m, measureOf node.ty = some m → m.owned = .None →
  ∀ v, out e.analysis.outcome = .value v → ∀ owner, HasOwner v owner → owner = none

/-- A value of a type owned by a path is owned by the instance that the path denotes. -/
def ValuesOwnedBy : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ node, p.terms.val[e.place.term.val]? = some node →
  ∀ m path, measureOf node.ty = some m → m.owned = .By path →
  ∀ v, out e.analysis.outcome = .value v → ∀ owner, HasOwner v owner →
    ∃ w, owner = some w ∧ PathAt p answer e.place.frame path w

/-- So is an element of a list that is a value. -/
def ElementsOwnedBy : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ node, p.terms.val[e.place.term.val]? = some node →
  ∀ m path, measureOf node.ty = some m → m.owned = .By path →
  ∀ es v, out e.analysis.outcome = .value (.list es) → Thunk.ready v ∈ es →
  ∀ owner, HasOwner v owner → ∃ w, owner = some w ∧ PathAt p answer e.place.frame path w

/-- So is the value of an element of a list that is a place. -/
def PlaceElementsOwnedBy : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ node, p.terms.val[e.place.term.val]? = some node →
  ∀ m path, measureOf node.ty = some m → m.owned = .By path →
  ∀ es, out e.analysis.outcome = .value (.list es) →
  ∀ x ∈ answer.entries.val, Thunk.place x.place ∈ es →
  ∀ v, out x.analysis.outcome = .value v → ∀ owner, HasOwner v owner →
    ∃ w, owner = some w ∧ PathAt p answer e.place.frame path w

/-- The owner of a value is an instance of an owner of the family, which declares every dynamic unit
of the type. -/
def OwnerDeclares : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ node, p.terms.val[e.place.term.val]? = some node →
  ∀ m, measureOf node.ty = some m → ∀ v, out e.analysis.outcome = .value v →
  ∀ w, (HasOwner v (some w) ∨ ∃ es x, v = .list es ∧ Thunk.ready x ∈ es ∧ HasOwner x (some w)) →
    ∃ f d, answer.frames.val[w.val]? = some f ∧ scopeAt p f = some (.Definition d) ∧
      IsOwner p m.family d ∧ ∀ u ∈ m.units.val, IsDeclared p m.family u d

/-- Every measure operand of a `keep` result has the owner of the result, or none. -/
def KeepOwner : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ node, p.terms.val[e.place.term.val]? = some node →
  ∀ op es j, node.term = .Sized op es (.Keep j) →
  ∀ q F owner, out e.analysis.outcome = .value (.measure q F owner) →
  ∀ x ∈ answer.entries.val, ∀ a ∈ es.val, x.place = (⟨e.place.frame, a⟩ : Place) →
  ∀ q' F' owner', out x.analysis.outcome = .value (.measure q' F' owner') →
    owner' = none ∨ owner' = owner

/-- A measure literal reads its owner, and the scale of its unit in that owner. -/
def QuantityScales : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ node, p.terms.val[e.place.term.val]? = some node →
  ∀ q, node.term = .Quantity q →
  ∀ r ∈ e.reads.val, ∀ x, answer.entries.val[r.entry.val]? = some x →
    ∃ o, q.owner = some o ∧ (x.place = (⟨e.place.frame, o⟩ : Place) ∨
      InstanceAt answer ⟨e.place.frame, o⟩ x.place.frame ∧
        ScaleIn p answer q.family [q.unit] x.place)

/-- `e in u` reads `e`, and the scale of `u` in the owner of the value of `e`. -/
def MagnitudeScales : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ node, p.terms.val[e.place.term.val]? = some node →
  ∀ m, node.term = .Magnitude m →
  ∀ r ∈ e.reads.val, ∀ x, answer.entries.val[r.entry.val]? = some x →
    x.place = (⟨e.place.frame, m.measure⟩ : Place) ∨
      ScaleIn p answer m.family [m.unit] x.place ∧ ∃ y ∈ answer.entries.val, ∃ q F,
        y.place = (⟨e.place.frame, m.measure⟩ : Place) ∧
        out y.analysis.outcome = .value (.measure q F (some x.place.frame))

/-- A request value reads the owner of its parameter, and the scales of the units that it is in, in
that owner. -/
def GivenScales : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ node, p.terms.val[e.place.term.val]? = some node →
  ∀ x : Usize, node.term = .Given x →
  ∀ r ∈ e.reads.val, ∀ y, answer.entries.val[r.entry.val]? = some y →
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
  ∀ q F owner, out y.analysis.outcome = .value (.measure q F owner) →
    ∃ w f d t, owner = some w ∧ answer.frames.val[w.val]? = some f ∧
      scopeAt p f = some (.Definition d) ∧ declarerOf declarers.val d = some t ∧
      ∃ r ∈ e.reads.val, ∃ x, answer.entries.val[r.entry.val]? = some x ∧
        x.place = (⟨w, t⟩ : Place)

/-! ## 2. The answer exists, and nothing else is evaluated -/

/-- There is an answer for the swept places, with as many entries as the bound at most. -/
def SweepExists : Prop := ∀ p rk limits plan request,
  planning.plan p rk limits = ok (.Accepted plan) → evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩) →
  ∃ answer, evaluation.change_points.sweep plan request = ok answer ∧ IsSweep p request answer ∧
    answer.entries.val.length ≤ plan.bound.val

/-- Each segment has an answer for the swept places at the instant where it starts, with as many
entries as the bound at most. -/
def SegmentExists : Prop := ∀ p rk limits plan request upTo segments g,
  planning.plan p rk limits = ok (.Accepted plan) → evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩) →
  evaluation.change_points.change_points ⟨plan, request⟩ upTo = ok (.Segments segments) → g ∈ segments.val →
  IsSweep p (atInstant request g.from) g.answer ∧
    g.answer.entries.val.length ≤ plan.bound.val

/-- Every entry of an answer is of a result, or is read by a later entry. -/
def EvalNeeded : Prop := ∀ p rk limits plan request answer,
  planning.plan p rk limits = ok (.Accepted plan) → evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩) →
  evaluation.eval ⟨plan, request⟩ = ok answer → ∀ i < answer.entries.val.length,
  (∃ n ∈ answer.outlets.val, n.val = i) ∨ ReadLater answer.entries.val i

/-- Every entry of an answer is reached from a result by what entries read. -/
def EvalReached : Prop := ∀ p rk limits plan request answer,
  planning.plan p rk limits = ok (.Accepted plan) → evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩) →
  evaluation.eval ⟨plan, request⟩ = ok answer → ∀ i < answer.entries.val.length,
  ∃ n ∈ answer.outlets.val, ReadFrom answer n.val i

/-- Every entry of a sweep is reached from a swept entry by what entries read. -/
def SweepReached : Prop := ∀ p request answer, IsSweep p request answer →
  ∀ i < answer.entries.val.length, ∃ n ∈ answer.outlets.val, ReadFrom answer n.val i

/-! ## 3. Determinism -/

/-- One program and one request have one answer, but for the numbers of its frames. Entries at the
same place have the same outcome, the same open and asked keys, and read the same places in the same
order, with the same demand. -/
def Determinism : Prop := ∀ p limits limits' request A A',
  Obtained p limits request A → Obtained p limits' request A' →
  ∀ e ∈ A.entries.val, ∀ e' ∈ A'.entries.val,
  SamePlace A.frames.val A'.frames.val e.place e'.place →
    SameOut A.frames.val A'.frames.val (out e.analysis.outcome) (out e'.analysis.outcome) ∧
    SameKeys A.frames.val A'.frames.val (reading e.analysis).openKeys
      (reading e'.analysis).openKeys ∧
    SameKeys A.frames.val A'.frames.val (reading e.analysis).askedKeys
      (reading e'.analysis).askedKeys ∧
    ∃ reads reads' : List (Place × Bool),
      readPlaces A.entries.val e.reads.val = reads.map (fun r => (some r.1, r.2)) ∧
      readPlaces A'.entries.val e'.reads.val = reads'.map (fun r => (some r.1, r.2)) ∧
      List.Forall₂ (fun x x' => SamePlace A.frames.val A'.frames.val x.1 x'.1 ∧ x.2 = x'.2)
        reads reads'

/-- The swept places are determined: two sweeps of one program and one request have the same swept
entries. -/
def SweptAgree : Prop := ∀ p limits limits' request A A',
  Obtained p limits request A → Obtained p limits' request A' →
  IsSwept p A → IsSwept p A' → SameSwept A A'

/-! ## 4. Veto provenance -/

/-- A veto with a reason other than `missing` is that of a demanded entry that is a site of its
reason, and that demands no entry with that veto. -/
def VetoSource : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ (i : Nat) e, answer.entries.val[i]? = some e →
  ∀ r, (reading e.analysis).outcome = .veto r → (∀ K, r ≠ .missing K) →
    ∃ j e' node, Provenance.Demands answer i j ∧ answer.entries.val[j]? = some e' ∧
      (reading e'.analysis).outcome = .veto r ∧
      (∀ x ∈ e'.reads.val, x.demanded = true → ∀ e'', answer.entries.val[x.entry.val]? = some e'' →
        (reading e''.analysis).outcome ≠ .veto r) ∧
      p.terms.val[e'.place.term.val]? = some node ∧
      Provenance.Site p request answer.frames.val (Provenance.analyses answer) node.term e'.place r

/-- The keys of a veto for missing data are some, and they are those of demanded places of request
values that are not given. -/
def MissingSource : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ (i : Nat) e, answer.entries.val[i]? = some e →
  ∀ K, (reading e.analysis).outcome = .veto (.missing K) →
    K.Nonempty ∧ ∃ S : List Nat, S ≠ [] ∧
      (∀ j ∈ S, Provenance.Demands answer i j ∧
        ∃ key, Provenance.IsMissingSite p request answer j key) ∧
      K = {k | ∃ j ∈ S, Provenance.IsMissingSite p request answer j k}

/-- Every key of a veto for missing data is of a required parameter that nothing binds and the
request does not provide, and its place is demanded. -/
def MissingRequired : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ (i : Nat) e, answer.entries.val[i]? = some e → NotGiven p e.place →
  ∀ K, (reading e.analysis).outcome = .veto (.missing K) → ∀ k ∈ K,
    RequiredKey p request answer k ∧
    ∃ j, Provenance.Demands answer i j ∧ (answer.entries.val[j]?).map (·.place) = some k

/-- A result is not at the place of a request value, so that holds of every result. -/
def ResultsRequired : Prop := ∀ p rk limits plan request answer,
  planning.plan p rk limits = ok (.Accepted plan) → evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩) →
  evaluation.eval ⟨plan, request⟩ = ok answer →
  ∀ n ∈ answer.outlets.val, ∀ e, answer.entries.val[n.val]? = some e →
  ∀ K, (reading e.analysis).outcome = .veto (.missing K) → ∀ k ∈ K,
    RequiredKey p request answer k ∧
    ∃ j, Provenance.Demands answer n.val j ∧ (answer.entries.val[j]?).map (·.place) = some k

/-- Nor is a swept place, so that holds of every swept place. -/
def SweptRequired : Prop := ∀ p limits request answer, Obtained p limits request answer →
  IsSwept p answer → ∀ n ∈ answer.outlets.val, ∀ e, answer.entries.val[n.val]? = some e →
  ∀ K, (reading e.analysis).outcome = .veto (.missing K) → ∀ k ∈ K,
    RequiredKey p request answer k ∧
    ∃ j, Provenance.Demands answer n.val j ∧ (answer.entries.val[j]?).map (·.place) = some k

/-! ## 5. Explanation faithfulness -/

/-- The outcome of a place, and the list of its demanded reads, are determined by the outcomes of
those reads. Open keys, asked keys, and places that are not demanded do not matter. -/
def RuleDemand : Prop := ∀ p request frames α β place a a' reads reads' term,
  Explanation.Once frames → Explanation.ListsWithin α →
  Rule p request frames α place a reads term → Rule p request frames β place a' reads' term →
  (∀ pl, (pl, true) ∈ reads → (α pl).outcome = (β pl).outcome) →
  a.outcome = a'.outcome ∧ reads.filter (·.2) = reads'.filter (·.2)

/-- The explanation of an entry gives its outcome, and what it demands: analyses that are by the
rules at the places of the explanation do, whatever they are elsewhere. -/
def Explained : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ β (i : Nat) e, answer.entries.val[i]? = some e → Explanation.Explains p request answer β i →
    (β e.place).outcome = out e.analysis.outcome ∧
    ∀ node reads, p.terms.val[e.place.term.val]? = some node →
      Rule p request answer.frames.val β e.place (β e.place) reads node.term →
      (readPlaces answer.entries.val e.reads.val).filter (·.2) =
        (reads.filter (·.2)).map fun r => (some r.1, r.2)

/-! ## 6. Dimension soundness -/

/-- The measure values that an operator of one family reads are of one family, and for `e in u` it
is that of `u`. -/
def OneFamily : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ node, p.terms.val[e.place.term.val]? = some node →
  TakesOneFamily node.term →
    ∃ F, ReadsFamily answer e F ∧ ∀ m, node.term = .Magnitude m → F = m.family

/-- The two ends of a range of measures are of one family. -/
def RangeFamily : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ v a b, out e.analysis.outcome = .value v →
  IsOrHolds v (.range a b) → ∀ F G, HasFamily a F → HasFamily b G → F = G

/-! ## 7. Stability, and the open and asked keys

`Stability` (`Stability.lean`) is the theorem for any two answers whose frames are made as those of
an evaluation; `AnswersStable` is for answers of the functions. -/

/-- More data changes no settled outcome, and turns no veto that asks for nothing into a value. -/
def AnswersStable : Prop := ∀ p limits request request' answer answer' owners owners' φ,
  Obtained p limits request answer → Obtained p limits request' answer' →
  OwnersOk p limits.rows.val request owners → OwnersOk p limits.rows.val request' owners' →
  Extends p owners' φ request request' →
  ∀ e ∈ answer.entries.val, ∀ e' ∈ answer'.entries.val,
  SamePlace answer.frames.val answer'.frames.val e.place e'.place →
    ((reading e.analysis).openKeys = ∅ → SameOut answer.frames.val answer'.frames.val
      (out e.analysis.outcome) (out e'.analysis.outcome) ∧ (reading e'.analysis).openKeys = ∅) ∧
    ((∃ r, out e.analysis.outcome = .veto r) → (reading e.analysis).askedKeys = ∅ →
      ∃ r, out e'.analysis.outcome = .veto r)

/-- The asked keys are open, a value asks for nothing, and the keys of a veto for missing data are
open. -/
def Keys : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val,
    (reading e.analysis).askedKeys ⊆ (reading e.analysis).openKeys ∧
    (∀ v, (reading e.analysis).outcome = .value v → (reading e.analysis).askedKeys = ∅) ∧
    ∀ K, (reading e.analysis).outcome = .veto (.missing K) → K ⊆ (reading e.analysis).openKeys

/-- Every open key is of a required parameter that nothing binds and the request does not
provide. -/
def OpenRequired : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, NotGiven p e.place →
  ∀ k ∈ (reading e.analysis).openKeys, RequiredKey p request answer k

/-- That holds of every result. -/
def ResultsOpen : Prop := ∀ p rk limits plan request answer,
  planning.plan p rk limits = ok (.Accepted plan) → evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩) →
  evaluation.eval ⟨plan, request⟩ = ok answer →
  ∀ n ∈ answer.outlets.val, ∀ e, answer.entries.val[n.val]? = some e →
  ∀ k ∈ (reading e.analysis).openKeys, RequiredKey p request answer k

/-- That holds of every swept place. -/
def SweptOpen : Prop := ∀ p limits request answer, Obtained p limits request answer →
  IsSwept p answer → ∀ n ∈ answer.outlets.val, ∀ e, answer.entries.val[n.val]? = some e →
  ∀ k ∈ (reading e.analysis).openKeys, RequiredKey p request answer k

/-! ## 8. Change points

`NothingChanges` (`ChangePoints.lean`) is the theorem for two instants and one answer; the
propositions below are on the functions. -/

/-- 7.2: a request is accepted at every instant when it is at one. -/
def IntakeAtInstant : Prop := ∀ p rk limits plan request s,
  planning.plan p rk limits = ok (.Accepted plan) → evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩) →
  Calendar.ValidDate s → evaluation.intake.intake plan (atInstant request s) =
      ok (.Accepted ⟨plan, atInstant request s⟩)

/-- Between two change points, a sweep has the swept entries of the segment: at the same places,
with the same outcomes and the same open and asked keys. -/
def NothingChangesBetween : Prop := ∀ p rk limits plan request upTo segments (i : Nat) g s,
  planning.plan p rk limits = ok (.Accepted plan) → evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩) →
  evaluation.change_points.change_points ⟨plan, request⟩ upTo = ok (.Segments segments) →
  segments.val[i]? = some g → Calendar.ValidDate s → offsetOf s = offsetOf request.instant →
  Calendar.instant g.from ≤ Calendar.instant s →
  Calendar.instant s < Calendar.instant (segmentEnd segments.val upTo i) →
  ∃ a, evaluation.change_points.sweep plan (atInstant request s) = ok a ∧ SameSwept g.answer a

/-- Between two change points, an evaluation gives every result the outcome and the open and asked
keys that it has in the segment. -/
def ResultsBetween : Prop := ∀ p rk limits plan request upTo segments (i : Nat) g s,
  planning.plan p rk limits = ok (.Accepted plan) → evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩) →
  evaluation.change_points.change_points ⟨plan, request⟩ upTo = ok (.Segments segments) →
  segments.val[i]? = some g → Calendar.ValidDate s → offsetOf s = offsetOf request.instant →
  Calendar.instant g.from ≤ Calendar.instant s →
  Calendar.instant s < Calendar.instant (segmentEnd segments.val upTo i) →
  ∃ a, evaluation.eval ⟨plan, atInstant request s⟩ = ok a ∧
    ∀ d, p.definitions.val[p.root.val]? = some d →
      a.outlets.val.length = d.outlets.val.length ∧
      ∀ (k : Nat) (o : Outlet), d.outlets.val[k]? = some o → ∃ n e m e',
        SweptEntry g.answer n e ∧ a.outlets.val[k]? = some m ∧ a.entries.val[m.val]? = some e' ∧
        e.place = (⟨2#usize, o.body⟩ : Place) ∧ e'.place = e.place ∧
        SameEntry g.answer a e e'

/-! ## 9. The approximate functions (8.3) -/

def SqrtApproximates : Prop := ∀ (kind : ℚ → Val) (q : ℚ), Fits q →
  Approximated kind √(q : ℝ) (0 ≤ q) (approximated kind (math.approximate.sqrt (representation q))) ∧
    approximated kind (math.approximate.sqrt (representation q)) ≠ .veto (.computation .NotDecided)

def SinApproximates : Prop := ∀ (kind : ℚ → Val) (q : ℚ), Fits q →
  Approximated kind (Real.sin q) True (approximated kind (math.approximate.sin (representation q)))

def CosApproximates : Prop := ∀ (kind : ℚ → Val) (q : ℚ), Fits q →
  Approximated kind (Real.cos q) True (approximated kind (math.approximate.cos (representation q)))

def TanApproximates : Prop := ∀ (kind : ℚ → Val) (q : ℚ), Fits q →
  Approximated kind (Real.tan q) True (approximated kind (math.approximate.tan (representation q))) ∨
    approximated kind (math.approximate.tan (representation q)) = .veto (.computation .NotDecided) ∧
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
      .veto (.computation .DivisionByZero)
  else Approximated kind (Approximate.realPower x y) (¬ (x < 0 ∧ Even y.den))
    (approximated kind (math.approximate.power (representation x) (representation y)))

/-! ## 10. List keys -/

/-- Every key of an index contains a value: some values match it. -/
def KeysContain : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ es, out e.analysis.outcome = .value (.index es) →
  ∀ k ∈ es, ∃ vs, KeyMatches k.2 vs

/-- No values match the keys of two entries of an index. -/
def KeysDistinct : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ es, out e.analysis.outcome = .value (.index es) →
  ∀ (i j : Nat) a b vs, es[i]? = some a → es[j]? = some b → KeyMatches a.2 vs → KeyMatches b.2 vs →
    i = j

/-- A lookup that gives a value gives the instance of an entry of the index whose key matches the
values. By `KeysDistinct` there is only one. -/
def LookupFinds : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ node, p.terms.val[e.place.term.val]? = some node →
  ∀ operands, node.term = .Primitive .Lookup operands →
  ∀ v, out e.analysis.outcome = .value v →
    ∃ a rest es vs key row k, operands.val = a :: rest ∧
      (analysisAt answer.entries.val ⟨e.place.frame, a⟩).outcome = .value (.index es) ∧
      List.Forall₂ (fun x w =>
        (analysisAt answer.entries.val ⟨e.place.frame, x⟩).outcome = .value w) rest vs ∧
      (vs.map base).mapM keyPart = some key ∧ v = .instance row ∧ (row, k) ∈ es ∧
      KeyMatches k key

/-- An index of a list holds the entries of every element, in order. -/
def IndexHolds : Prop := ∀ p limits request answer, Obtained p limits request answer →
  ∀ e ∈ answer.entries.val, ∀ node, p.terms.val[e.place.term.val]? = some node →
  ∀ each, node.term = .Each each → each.operator = .Index →
  ∀ v, out e.analysis.outcome = .value v →
    ∃ elements ks vs,
      (analysisAt answer.entries.val ⟨e.place.frame, each.list⟩).outcome = .value (.list elements) ∧
      AreElements answer.frames.val ks e.place each.scope elements ∧
      List.Forall₂ (fun k w =>
        (analysisAt answer.entries.val ⟨k, each.body⟩).outcome = .value w) ks vs ∧
      v = .index (vs.flatMap entriesOf)

end Lemma.Specification
