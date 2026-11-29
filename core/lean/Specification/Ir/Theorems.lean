module
public import Specification.Ir.Answers
public import Specification.Ir.Reports

/-! The guarantees of the IR as propositions (`CORE.md` 12, theorems 0, 2 to 5, 7, 9 and 10; the
theorems of types and of units are in `Soundness.lean`). A proposition is proven in `Proofs`; the
Rust is proven to meet the laws of the functions. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- What planning and evaluation are given: a plan for the program with its evidence and limits,
the evidence of the sites and of the applications, and an accepted request (7.2, 6.6). -/
structure Setup (c : Ctx) (A : Annotations) (L : Limits) : Prop where
  planned : Planned c.prog A L
  agrees : c.evidence.Agrees c.prog A
  sites : c.evidence.SitesRight c.prog
  intake : c.Intake L.rows

/-! ## The functions -/

/-- The functions of the core, as what a program gives of them (12, theorem 0). -/
structure Functions where
  /-- `plan`: a plan, or the reports of the rejection. -/
  plan : Program → Annotations → Limits → Except (List Report) Unit
  /-- `intake`: whether a request is accepted by a plan. -/
  intake : Ctx → Limits → Bool
  /-- `eval`: the answer for the root places. -/
  eval : Ctx → Annotations → Limits → List Entry
  /-- `sweep`: the answer for the swept places. -/
  sweep : Ctx → Annotations → Limits → List Entry
  /-- `explain`: the answer for a place with its reads. -/
  explain : Ctx → Annotations → Limits → Place → List Entry

/-- Theorem 0, answering: `plan` gives a plan exactly when the program is planned and otherwise every
report of 6.6, each once, and none when the program is planned; `intake` accepts exactly the accepted requests; `eval` and `sweep` give the answers
of their laws, within the bound; and `explain` gives the explanation of every reachable place. -/
def Answering (F : Functions) : Prop :=
  (∀ P A L, (F.plan P A L = .ok () ↔ Planned P A L) ∧
    ∀ rs, F.plan P A L = .error rs ↔
      rs.Nodup ∧ rs ≠ [] ∧ ∀ r, r ∈ rs ↔ r ∈ Reports P A L) ∧
  (∀ c L, F.intake c L = true ↔ c.Intake L.rows) ∧
  (∀ c A L, Setup c A L → EvalLaw c (c.prog.bound A L.rows) (F.eval c A L)) ∧
  (∀ c A L, Setup c A L → SweepLaw c (c.prog.bound A L.rows) (F.sweep c A L)) ∧
  (∀ c A L π, Setup c A L → Swept c (Memo.ofEntries (F.sweep c A L)) π →
    ExplainLaw c π (F.explain c A L π))

/-! ## Determinism (theorem 3) -/

/-- Two answers for the same program and request give every place they share the same outcome and
the same reads. -/
def Determinism (c : Ctx) : Prop :=
  ∀ es es', IsAnswer c es → IsAnswer c es' → ∀ e ∈ es, ∀ e' ∈ es', e.place = e'.place →
    e.outcome = e'.outcome ∧ e.reads = e'.reads

/-! ## Explanation faithfulness (theorem 5) -/

/-- The outcome of a place and the places it reads, in order, are determined by the outcomes of the
places it reads. -/
def Explains (c : Ctx) : Prop :=
  ∀ M M' π rs o rs' o', Step c M π rs o → Step c M' π rs' o' → (∀ r ∈ rs, M r = M' r) →
    rs = rs' ∧ o = o'

/-! ## Provenance (theorem 4) -/

/-- The requirement is one that a primitive raises, for some operator and operands (8). -/
def Requirement.IsPrimitive (r : Requirement) : Prop :=
  ∃ (cause : Cause) (op : Op) (vs : List Value), r = cause.requirement op vs

/-- The requirements that an expression can raise (3.2). -/
def Expr.CanRaise : Expr → Requirement → Prop
  | .prim .., r => r.IsPrimitive
  | .sum .., r => r.IsPrimitive
  | .product .., r => r.IsPrimitive ∨ r = .listNotEmpty
  | .unit _, r => r.IsPrimitive ∨ ∃ m u q, r = .scalePositive m u q
  | .given _ _, r => r.IsPrimitive ∨ (∃ m u q, r = .scalePositive m u q) ∨ (∃ T, r = .shape T) ∨
      r = .present
  | .first _, r => r = .listNotEmpty
  | .last _, r => r = .listNotEmpty
  | .top .., r => ∃ n, r = .countWhole n
  | .find .., r => ∃ vs, r = .match_ vs
  | .lookup .., r => ∃ vs, r = .match_ vs
  | .unique _, r => ∃ v, r = .keyContainsValue v
  | .index _, r => (∃ v, r = .keyContainsValue v) ∨ ∃ k k', r = .keysDistinct k k'
  | .violate g _ _, r => ∃ vs, r = .stated g vs
  | _, _ => False

/-- A rule raises a source: it has the subject of the place, it is a requirement that the expression
can raise, and no place that the rule reads holds it (3.2, 7.3). -/
def Raises (c : Ctx) (M : Memo) (e : Entry) (s : Source) : Prop :=
  s.subject = c.subject e.place.frame ∧ e.place.expr.CanRaise s.requirement ∧
    ∀ r ∈ e.reads, ∀ o, M r = some o → s ∉ o.sources

/-- The sources of a violation (3.2, 7.3, theorem 4):

- **passed on:** a source of a violation that a rule does not raise is among the sources it read, in
  the places it reads;
- **raised:** every other source is of a requirement that fails where the rule is, with the subject
  of its place;
- **found:** so every source of a place is raised at a place of its trace, that holds it and reads no
  place that holds it;
- **present:** a source with the requirement `present` names a `given` without a fallback that
  nothing supplies and that no argument binds. -/
def Provenance (c : Ctx) (es : List Entry) : Prop :=
  ∀ i e, es[i]? = some e →
    let M := Memo.ofEntries (es.take i)
    (∀ s ∈ e.outcome.sources, (∃ r ∈ e.reads, ∃ o, M r = some o ∧ s ∈ o.sources) ∨
      Raises c M e s) ∧
    (∀ s ∈ e.outcome.sources, ∃ e' ∈ es, Reached es e.place e'.place ∧ s ∈ e'.outcome.sources ∧
      Raises c (Memo.ofEntries es) e' s) ∧
    (∀ s ∈ e.outcome.sources, s.requirement = .present → ∃ e' ∈ es, Reached es e.place e'.place ∧
      ∃ Φ l, e'.place = ⟨Φ, .given l none⟩ ∧ Φ.instance.argument l = none ∧
        c.req (Φ.instance.path ++ [.label l]) = none ∧ s.subject = c.subject Φ)

/-! ## A final violation is final (theorem 10) -/

/-- The expressions that a final violation does not decide: `and`, `or`, `any` and `all`. -/
def Expr.IsJunction : Expr → Prop
  | .and _ => True
  | .or _ => True
  | .any .. => True
  | .all .. => True
  | _ => False

/-- If the rule of a place reads a violation with a final source, the place is a violation that holds
that source, with the exceptions for `and`, `or`, `any` and `all`: when an operand decides it, the
place is that value, and otherwise it is a violation with a `present` source (7.5). -/
def FinalIsFinal (es : List Entry) : Prop :=
  ∀ i e, es[i]? = some e →
    let M := Memo.ofEntries (es.take i)
    ∀ r ∈ e.reads, ∀ o, M r = some o → ∀ s ∈ o.sources, s.IsFinal = true →
      s ∈ e.outcome.sources ∨
        (e.place.expr.IsJunction ∧ ((∃ b, e.outcome = .val (.bool b)) ∨
          ∃ s' ∈ e.outcome.sources, s'.IsFinal = false))

/-! ## Stability (theorem 7) -/

/-- The key is of a member that has no fallback (7.2). -/
def Evidence.KeyOfNoFallback (ev : Evidence) (P : Program) (k : Key) : Prop :=
  ∃ (p : Key) (l d : Nat) (D : Definition) (m : MemberDecl), k = p ++ [.label l] ∧
    ev.site p = some d ∧ P.definitions[d]? = some D ∧ D.member l = some m ∧
    m.expr = .given l none

/-- A request `c'` extends `c`: it keeps all of `c` and adds only keys of members without a fallback
(7.2). -/
def Extends (c c' : Ctx) : Prop :=
  c'.prog = c.prog ∧ c'.δ = c.δ ∧ c'.evidence = c.evidence ∧
    (∀ k v, c.req k = some v → c'.req k = some v) ∧
    ∀ k, c.req k = none → c'.req k ≠ none → c.evidence.KeyOfNoFallback c.prog k

/-- Under extension a value stays the same value, and the final sources of a violation stay among
those of the new one. It is stated for the answers for the swept places of an accepted request and of
its extension, the places that evaluation reaches (12, theorem 7). -/
def Stability (c c' : Ctx) (A : Annotations) (L : Limits) (es es' : List Entry) : Prop :=
  Setup c A L → Setup c' A L → SweepLaw c (c.prog.bound A L.rows) es →
    SweepLaw c' (c'.prog.bound A L.rows) es' → Extends c c' → ∀ e ∈ es, ∀ e' ∈ es',
    e.place = e'.place →
      (∀ v, e.outcome = .val v → e'.outcome = .val v) ∧
      (∀ s ∈ e.outcome.sources, s.IsFinal = true → s ∈ e'.outcome.sources)

/-! ## The answer exists (theorem 2) -/

/-- For every accepted request there is an answer for the swept places, with at most as many entries
as the bound, each of them swept or read by a later one. -/
def AnswerExists (c : Ctx) (A : Annotations) (L : Limits) : Prop :=
  Setup c A L → ∃ es, SweepLaw c (c.prog.bound A L.rows) es

/-! ## List keys (theorem 9) -/

/-- Every key of a keyed table matches some values, and no values match the keys of two of its rows;
an `index` that gives a value holds the rows of every element, in order; a `lookup` that gives a
value gives the instance of the row whose key matches. -/
def ListKeys (es : List Entry) : Prop :=
  ∀ i e, es[i]? = some e →
    let M := Memo.ofEntries (es.take i)
    (∀ rows, e.outcome = .val (.keyed rows) → Distinct rows ∧ ∀ r ∈ rows, ∀ p ∈ r.2, ¬ EmptyPart p) ∧
    (∀ Φ l rows, e.place = ⟨Φ, .index l⟩ → e.outcome = .val (.keyed rows) →
      ∃ ts, M ⟨Φ, l⟩ = some (.val (.list ts)) ∧ ts.length = rows.length ∧
        ∀ p ∈ ts.zip rows, ∃ rs, Forces M p.1 rs (.val (.inst p.2.1))) ∧
    (∀ Φ t ks j, e.place = ⟨Φ, .lookup t ks⟩ → e.outcome = .val (.inst j) →
      ∃ (rows : List (Instance × List Value)) (key : List Value) (vs : List Value), M ⟨Φ, t⟩ = some (.val (.keyed rows)) ∧ (j, key) ∈ rows ∧
        Gets M (ks.map fun k => ⟨Φ, k⟩) (vs.map Outcome.val) ∧
        List.Forall₂ partMatches key (vs.filterMap scOf))

end Lemma.Ir
