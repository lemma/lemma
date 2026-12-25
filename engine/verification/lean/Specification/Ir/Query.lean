module
public import Specification.Ir.QueryWorld
public import Specification.Ir.KeyGraph

/-! Querying with a partial request: what the answer for a place may still
need, as two sets of keys, and the theorems Covering, Shrinking, Irrelevance and Done.

What a place may yet be is followed in the world of the requests that widen the request
(`Ctx.widening`, `QueryWorld.lean`), over places whose positions may be unknown, with the places
that may change in it (`chOf`). Both sets are of keys of requests: a key of the world stands for
every key it matches (`Key.Matches`), so a row that the request does not yet make stands for its row
at every position. The Rust gives the keys of the world, and `Answering` says that they stand for
exactly these keys.

The sets are an upper bound: every place that the answer may still read is followed on its own, so
two unknown conditions are not related. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- The keys of lists whose rows a supplied value names: for every path of an amount, every list it
passes through a row of. Reading the value consults them (`Ctx.PathMade`, `Ctx.PathPending`). -/
inductive ReqVal.RowKey : ReqVal → Key → Prop where
  | amount {n : ℚ} {fs : List (Key × Nat × Nat × Int)} {f : Key × Nat × Nat × Int} {q rest : Key}
      {l j : Nat} (hf : f ∈ fs) (hq : f.1 = q ++ [.label l, .position j] ++ rest) :
      ReqVal.RowKey (.amount n fs) (q ++ [.label l])
  | rangeLo {a b : ReqVal} {k : Key} (h : ReqVal.RowKey a k) : ReqVal.RowKey (.range a b) k
  | rangeHi {a b : ReqVal} {k : Key} (h : ReqVal.RowKey b k) : ReqVal.RowKey (.range a b) k
  | item {items : List ReqVal} {x : ReqVal} {k : Key} (hx : x ∈ items) (h : ReqVal.RowKey x k) :
      ReqVal.RowKey (.list items) k

/-- A key has a value in a request: the request supplies it, or its member has a fallback. -/
def Ctx.HasValue (c : Ctx) (k : Key) : Prop :=
  c.req k ≠ none ∨ c.evidence.KeyOfFallback c.prog k

/-- The keys that the rule of a place consults, in the request `c` or in one that widens it: the key
of a `given` that no argument binds, and the keys of the lists whose rows a value supplied for it
names, when the value has the shape of the member (a value of another shape is the violation
`shape` and reads nothing, `ReadsSup.wrong`). The key of a `given` in an instance at a path with an
unknown position is a key of the world; the values supplied for it are those supplied for a key it
matches. A value may name a unit at a path through any number of rows. -/
def Ctx.Consults (c : Ctx) (π : Place) (κ : Key) : Prop :=
  ∃ Φ l fb, π = ⟨Φ, .given l fb⟩ ∧ Φ.instance.argument l = none ∧
    (κ = Φ.keyOf l ∨
      ∃ c' K rv D m, Widens c c' ∧ Key.Matches (Φ.keyOf l) K ∧ c'.req K = some rv ∧
        c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
        Shape c' Φ.instance.definition l m.ty rv ∧ ReqVal.RowKey rv κ)

/-! ## The query -/

/-- The reach of the answer for `π` (RFC §7): the keys that the places it reads or may still read
consult, in the world of the requests that widen `c`. -/
def Reach (c : Ctx) (A : Annotations) (π : Place) (k : Key) : Prop :=
  ∃ ρ κ, Reaches (c.widening A) π ρ ∧ c.Consults ρ κ ∧ Key.Matches κ k

/-- The rows on a key are rows of sites: every path through a row that the key starts with is the
path of a site. Every key of a request is such a key (`Ctx.Intake`), and so is the key of every
`given` of a place of an answer. -/
def Ctx.RowsSited (c : Ctx) (k : Key) : Prop :=
  ∀ (a : Key) (l j : Nat) (rest : Key), k = a ++ [.label l, .position j] ++ rest →
    ∃ d, c.evidence.site (a ++ [.label l, .position j]) = some d

/-- Missing keys that may contribute to an explanation, even on a path that
cannot yield a value. A position must belong to a row site. -/
def SourceDemand (c : Ctx) (A : Annotations) (π : Place) (k : Key) : Prop :=
  ∃ Φ l, Pending (c.widening A) π ⟨Φ, .given l none⟩ ∧ Φ.instance.argument l = none ∧
    Key.Matches (Φ.keyOf l) k ∧ c.req k = none ∧ c.RowsSited k

/-- `known`: the keys of the reach that have a value, supplied by the request or by a fallback. -/
def Known (c : Ctx) (A : Annotations) (π : Place) (k : Key) : Prop :=
  Reach c A π k ∧ c.HasValue k

/-! ## The required keys (RFC §5) -/

/-- The requests that a plan of the program of `c` may accept: the same program, precision and
annotations, and keys of members that a request can supply. -/
def Ctx.Accepts (c c' : Ctx) : Prop :=
  c'.prog = c.prog ∧ c'.δ = c.δ ∧ c'.ann = c.ann ∧
    ∀ k, c'.req k ≠ none → c'.evidence.KeyOf c'.prog k

/-- The instances that a place may be in any request of the program of `c` (`Ctx.accepting`): an
instance at a path with an unknown position stands for the instances at every path it matches. -/
def Ctx.MayInst (c : Ctx) (A : Annotations) (π : Place) (j : Instance) : Prop :=
  MayOut (c.accepting A) π (.val (.inst j))

/-- An expression whose outcome needs a value of each of its strict parts (`Expr.strictParts`) and of
nothing else: every form but those that `RequiredByFormFor` and `CanValueFor` have a rule of their own for. -/
def Expr.IsStrictForm : Expr → Prop
  | .given .. => False
  | .name _ => False
  | .binder _ => False
  | .and _ => False
  | .or _ => False
  | .choose .. => False
  | .project .. => False
  | .violate .. => False
  | _ => True

/-- The parts of an expression that its outcome needs a value of, whatever the others are: every
operand of a strict operator, and the list of a list operator. -/
def Expr.strictParts (e : Expr) : List Expr :=
  match e with
  | .prim _ es => es
  | .range lo hi => [lo, hi]
  | .lower x => [x]
  | .upper x => [x]
  | .member x r => [x, r]
  | .append a b => [a, b]
  | .top l n => [l, n]
  | .lookup t ks => t :: ks
  | .unit fs => fs.map (·.1)
  | .first l => [l]
  | .last l => [l]
  | .unique l => [l]
  | .index l => [l]
  | _ => match e.bodyOp? with
    | some (l, _) => [l]
    | none => []

mutual

/-- A place may have a value, by its form alone: the least set that the rules below close. It is the
complement of what gives a place every key in `RequiredByFormFor`: a `given` that an argument binds as its
argument, a name as its member, a binder at a known position as its element, a strict operator when
every operand may, `and` and `or` when some operand may or there is none, a `choose` when its first
condition read may and its way or a way onward may, a projection when its operand may and the member
may in some instance that the operand may be, `violate` never. A place that reads only itself, as the
member of a row of rows of its own definition does, has no value in any request, as a request has
finitely many rows: it is not in the least set. -/
inductive CanValueFor (c : Ctx) (receivers : Place → Instance → Prop) : Place → Prop where
  | given {Φ : Frame} {l : Nat} {fb : Option Expr}
      (h : ∀ e Φ', Φ.instance.argument l = some (.pending e Φ') → CanValueFor c receivers ⟨Φ', e⟩) :
      CanValueFor c receivers ⟨Φ, .given l fb⟩
  | name {Φ : Frame} {l : Nat}
      (h : ∀ D m, c.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m →
        CanValueFor c receivers ⟨Φ.instance.frame l, m.expr⟩) : CanValueFor c receivers ⟨Φ, .name l⟩
  | binder {Φ : Frame} {i : Nat}
      (h : ∀ e Φ', Φ.binders[i]? = some (.pending e Φ') → Φ.positions[i]? ≠ some 0 →
        CanValueFor c receivers ⟨Φ', e⟩) : CanValueFor c receivers ⟨Φ, .binder i⟩
  | strict {Φ : Frame} {e : Expr} (hf : e.IsStrictForm)
      (h : ∀ p ∈ e.strictParts, CanValueFor c receivers ⟨Φ, p⟩) : CanValueFor c receivers ⟨Φ, e⟩
  | andNone {Φ : Frame} : CanValueFor c receivers ⟨Φ, .and []⟩
  | orNone {Φ : Frame} : CanValueFor c receivers ⟨Φ, .or []⟩
  | and {Φ : Frame} {es : List Expr} {p : Expr} (hp : p ∈ es) (h : CanValueFor c receivers ⟨Φ, p⟩) :
      CanValueFor c receivers ⟨Φ, .and es⟩
  | or {Φ : Frame} {es : List Expr} {p : Expr} (hp : p ∈ es) (h : CanValueFor c receivers ⟨Φ, p⟩) :
      CanValueFor c receivers ⟨Φ, .or es⟩
  | choose {Φ : Frame} {d : Expr} {bs : List (Expr × Expr)} {ty : Ty}
      (h : CanChooseFor c receivers Φ bs.reverse d) : CanValueFor c receivers ⟨Φ, .choose d bs ty⟩
  | project {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {j : Instance}
      {D : Definition} {m : MemberDecl} (ho : CanValueFor c receivers ⟨Φ, e⟩)
      (hj : receivers ⟨Φ, e⟩ j) (hD : c.prog.definitions[j.definition]? = some D)
      (hm : D.member l = some m) (h : CanValueFor c receivers ⟨j.frame l, m.expr⟩) :
      CanValueFor c receivers ⟨Φ, .project e l ds ty⟩

/-- A `choose` may have a value, its branches in the order they are read: the default when there is
no branch; otherwise the first condition may, and its way or a way onward may. -/
inductive CanChooseFor (c : Ctx) (receivers : Place → Instance → Prop) :
    Frame → List (Expr × Expr) → Expr → Prop where
  | default {Φ : Frame} {d : Expr} (h : CanValueFor c receivers ⟨Φ, d⟩) :
      CanChooseFor c receivers Φ [] d
  | body {Φ : Frame} {cond body d : Expr} {rest : List (Expr × Expr)}
      (hc : CanValueFor c receivers ⟨Φ, cond⟩) (hb : CanValueFor c receivers ⟨Φ, body⟩) :
      CanChooseFor c receivers Φ ((cond, body) :: rest) d
  | rest {Φ : Frame} {cond body d : Expr} {rest : List (Expr × Expr)}
      (hc : CanValueFor c receivers ⟨Φ, cond⟩) (hr : CanChooseFor c receivers Φ rest d) :
      CanChooseFor c receivers Φ ((cond, body) :: rest) d

end

mutual

/-- `required` (RFC §5): the keys without which the place never has a value, in any request of the
program of `c`. A `given` that no argument binds and that has no fallback must have its key, when its
instance is at a path with no unknown position (an instance at an unknown position stands for many,
and none of their keys is one that all of them must have); a bound one what its argument must have; a
binder bound to an element at a known position what the element must have (the unknown element of a
list must have nothing); a strict operator what any operand must have, a list operator what its list
must have; `and` and `or` what every operand must have; a `choose` what its first condition read
must have, and what every way onward must have; a projection what its operand must have, and what
the member must have in every instance the operand may be; `violate` every key, as it never gives a
value; and a place that may have no value (`CanValueFor`) every key. An instance that stands for the
rows that a request may yet give is at a path with the position `0` (`rowPath`), so a place below it
must have every key or none. -/
inductive RequiredByFormFor (c : Ctx) (receivers : Place → Instance → Prop) : Place → Key → Prop where
  | given {Φ : Frame} {l : Nat} (hb : Φ.instance.argument l = none)
      (hp : Segment.position 0 ∉ Φ.instance.path) :
      RequiredByFormFor c receivers ⟨Φ, .given l none⟩ (Φ.keyOf l)
  | bound {Φ Φ' : Frame} {l : Nat} {fb : Option Expr} {e : Expr} {k : Key}
      (hb : Φ.instance.argument l = some (.pending e Φ')) (h : RequiredByFormFor c receivers ⟨Φ', e⟩ k) :
      RequiredByFormFor c receivers ⟨Φ, .given l fb⟩ k
  | name {Φ : Frame} {l : Nat} {D : Definition} {m : MemberDecl} {k : Key}
      (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
      (h : RequiredByFormFor c receivers ⟨Φ.instance.frame l, m.expr⟩ k) : RequiredByFormFor c receivers ⟨Φ, .name l⟩ k
  | binder {Φ Φ' : Frame} {i : Nat} {e : Expr} {k : Key}
      (ht : Φ.binders[i]? = some (.pending e Φ')) (hj : Φ.positions[i]? ≠ some 0)
      (h : RequiredByFormFor c receivers ⟨Φ', e⟩ k) :
      RequiredByFormFor c receivers ⟨Φ, .binder i⟩ k
  | strict {Φ : Frame} {e p : Expr} {k : Key} (hp : p ∈ e.strictParts) (h : RequiredByFormFor c receivers ⟨Φ, p⟩ k) :
      RequiredByFormFor c receivers ⟨Φ, e⟩ k
  | and {Φ : Frame} {es : List Expr} {k : Key} (hne : es ≠ [])
      (h : ∀ p ∈ es, RequiredByFormFor c receivers ⟨Φ, p⟩ k) :
      RequiredByFormFor c receivers ⟨Φ, .and es⟩ k
  | or {Φ : Frame} {es : List Expr} {k : Key} (hne : es ≠ [])
      (h : ∀ p ∈ es, RequiredByFormFor c receivers ⟨Φ, p⟩ k) :
      RequiredByFormFor c receivers ⟨Φ, .or es⟩ k
  | choose {Φ : Frame} {d : Expr} {bs : List (Expr × Expr)} {ty : Ty} {k : Key}
      (h : RequiredChooseFor c receivers Φ bs.reverse d k) : RequiredByFormFor c receivers ⟨Φ, .choose d bs ty⟩ k
  | operand {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {k : Key}
      (h : RequiredByFormFor c receivers ⟨Φ, e⟩ k) : RequiredByFormFor c receivers ⟨Φ, .project e l ds ty⟩ k
  | member {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {k : Key}
      (h : ∀ j, receivers ⟨Φ, e⟩ j → ∀ D m, c.prog.definitions[j.definition]? = some D →
        D.member l = some m → RequiredByFormFor c receivers ⟨j.frame l, m.expr⟩ k) :
      RequiredByFormFor c receivers ⟨Φ, .project e l ds ty⟩ k
  | violate {Φ : Frame} {g : Nat} {es : List Expr} {ty : Ty} {k : Key} :
      RequiredByFormFor c receivers ⟨Φ, .violate g es ty⟩ k
  | never {π : Place} {k : Key} (h : ¬ CanValueFor c receivers π) : RequiredByFormFor c receivers π k

/-- What a `choose` must have, its branches in the order they are read: the default when there is no
branch; otherwise what the first condition must have, or what both its body and the rest must have. -/
inductive RequiredChooseFor (c : Ctx) (receivers : Place → Instance → Prop) :
    Frame → List (Expr × Expr) → Expr → Key → Prop where
  | default {Φ : Frame} {d : Expr} {k : Key} (h : RequiredByFormFor c receivers ⟨Φ, d⟩ k) : RequiredChooseFor c receivers Φ [] d k
  | cond {Φ : Frame} {cond body d : Expr} {rest : List (Expr × Expr)} {k : Key}
      (h : RequiredByFormFor c receivers ⟨Φ, cond⟩ k) : RequiredChooseFor c receivers Φ ((cond, body) :: rest) d k
  | ways {Φ : Frame} {cond body d : Expr} {rest : List (Expr × Expr)} {k : Key}
      (hb : RequiredByFormFor c receivers ⟨Φ, body⟩ k) (hr : RequiredChooseFor c receivers Φ rest d k) :
      RequiredChooseFor c receivers Φ ((cond, body) :: rest) d k

end

abbrev RequiredByForm (c : Ctx) (A : Annotations) := RequiredByFormFor c (c.MayInst A)

abbrev RequiredChoose (c : Ctx) (A : Annotations) := RequiredChooseFor c (c.MayInst A)

/-- A place may have a value in some request of the program of `c`, by its form (`CanValueFor`). -/
abbrev CanValue (c : Ctx) (A : Annotations) := CanValueFor c (c.MayInst A)

/-! ## The theorems (RFC §7) -/

/-- The key that a `present` source names: the path of its subject, then its member. -/
def Source.keyOf (s : Source) : Option Key :=
  s.subject.member.map fun l => s.subject.path ++ [.label l]

/-- An accepted request where the outcome at the place meets a given
criterion, for example yielding a value or establishing a veto. -/
def InputFor (accept : Outcome → Prop) (c : Ctx) (A : Annotations)
    (π : Place) (w : Ctx) : Prop :=
  Setup w A ∧ w.prog = c.prog ∧ w.δ = c.δ ∧ w.ann = c.ann ∧
  ∃ es, TotalLaw w es ∧ ∃ e ∈ es, e.place = π ∧ accept e.outcome

/-- The outcome observed at a place has a value. Ordinary evaluation
observes the outcome itself. Inspection observes whether a veto is established. -/
def SuccessfulAfter (observe : Outcome → Outcome) (c : Ctx) (A : Annotations)
    (π : Place) (w : Ctx) : Prop :=
  InputFor (fun o => ∃ v, observe o = .val v) c A π w

/-- An input gives the specified place a value in the admitted program. -/
def SuccessfulInput (c : Ctx) (A : Annotations) (π : Place) (w : Ctx) : Prop :=
  SuccessfulAfter id c A π w

/-- A semantic requirement relative to any family of successful inputs. -/
def RequiredInput (success : Ctx → Prop) (k : Key) : Prop :=
  ∀ w, success w → w.req k ≠ none

/-- The semantic requirement is vacuous if the place has no successful input. -/
abbrev SemanticRequired (c : Ctx) (A : Annotations) (π : Place) :=
  RequiredInput (SuccessfulInput c A π)

/-- A completion succeeds and the key is indispensable to that success.
Quantifying over valid intermediate requests allows a row count and its
dependent inputs to be supplied together. -/
def EnablesFor (accept : Outcome → Prop) (r : Ctx) (A : Annotations)
    (π : Place) (k : Key) : Prop :=
  ∃ t, Extends r t ∧ InputFor accept r A π t ∧
    ∀ u, Extends r u → Extends u t → InputFor accept r A π u → u.req k ≠ none

def EnablesValue (r : Ctx) (A : Annotations) (π : Place) (k : Key) : Prop :=
  EnablesFor (fun o => ∃ v, o = .val v) r A π k

/-- Use the same observation both for the missing source and for success
on an extension. A source may enable inspection of a failed calculation
even when it cannot enable the calculation itself. -/
def OpenAfter (observe : Outcome → Outcome) (c : Ctx) (A : Annotations)
    (π : Place) (k : Key) : Prop :=
  ∃ r es, Extends c r ∧ Setup r A ∧ TotalLaw r es ∧ r.req k = none ∧
    (∃ e ∈ es, e.place = π ∧ ∃ s ∈ (observe e.outcome).sources,
      s.requirement = .present ∧ s.keyOf = some k) ∧
    EnablesFor (fun o => ∃ v, observe o = .val v) r A π k

/-- Some extension exposes the missing input on a path to a value.
An operand of x - x qualifies even though its value cancels. An operand
which can only explain an unavoidable final failure does not. -/
def SemanticOpen (c : Ctx) (A : Annotations) (π : Place) (k : Key) : Prop :=
  OpenAfter id c A π k

/-- The query covers every missing key that can enable a value. -/
def Covering (c : Ctx) (A : Annotations) : Prop :=
  Setup c A → ∀ π k, SemanticOpen c A π k → SourceDemand c A π k

/-- Explanation dependencies cover all missing causes, including those
that accompany a final violation. -/
def SourceCoverage (c c' : Ctx) (A : Annotations) (es' : List Entry) : Prop :=
  Setup c A → Setup c' A → TotalLaw c' es' → Extends c c' →
    ∀ e' ∈ es', ∀ s ∈ e'.outcome.sources, s.requirement = .present →
      ∃ k, s.keyOf = some k ∧ SourceDemand c A e'.place k

/-- Shrinking: under an extension `open` gains nothing, and `needed ∪ known` gains only keys of the
reach that had no value and that the extension supplies. A row that the earlier request did not make
stood for its row at every position, so it becoming concrete is no gain. -/
def Shrinking (c c' : Ctx) (A : Annotations) : Prop :=
  Setup c A → Setup c' A → Extends c c' → ∀ π,
    (∀ k, SourceDemand c' A π k → SourceDemand c A π k) ∧
    ∀ k, SourceDemand c' A π k ∨ Known c' A π k →
      SourceDemand c A π k ∨ Known c A π k ∨ (Reach c A π k ∧ ¬ c.HasValue k ∧ c'.req k ≠ none)

/-- Agreement on query keys preserves the value or its absence. -/
def Irrelevance (c τ : Ctx) (A : Annotations) (es esτ : List Entry) : Prop :=
  Setup c A → Setup τ A → TotalLaw c es →
    TotalLaw τ esτ → τ.prog = c.prog → τ.δ = c.δ → τ.ann = c.ann →
    ∀ e ∈ es, ∀ eτ ∈ esτ, e.place = eτ.place →
    (∀ k, SourceDemand c A e.place k ∨ Known c A e.place k → τ.req k = c.req k) →
    eτ.outcome.value? = e.outcome.value?

/-- Agreement on explanation inputs also preserves every ordered source. -/
def ExplanationIrrelevance (c τ : Ctx) (A : Annotations) (es esτ : List Entry) : Prop :=
  Setup c A → Setup τ A → TotalLaw c es →
    TotalLaw τ esτ → τ.prog = c.prog → τ.δ = c.δ → τ.ann = c.ann →
    ∀ e ∈ es, ∀ eτ ∈ esτ, e.place = eτ.place →
    (∀ k, SourceDemand c A e.place k ∨ Known c A e.place k → τ.req k = c.req k) →
    eτ.outcome = e.outcome

/-- A complete explanation mentions no missing source. -/
def SourcesComplete (c : Ctx) (A : Annotations) (es : List Entry) : Prop :=
  Setup c A → TotalLaw c es → ∀ e ∈ es,
    ((∀ k, ¬ SourceDemand c A e.place k) ↔ ¬ e.outcome.HasPresent)

/-- A complete explanation needs no inputs. Once the query is empty,
no missing input can enable a value, even if the explanation is incomplete. -/
def Done (c : Ctx) (A : Annotations) (es : List Entry) : Prop :=
  Setup c A → TotalLaw c es → ∀ e ∈ es,
    (¬ e.outcome.HasPresent → ∀ k, ¬ SourceDemand c A e.place k) ∧
    ((∀ k, ¬ SourceDemand c A e.place k) → ∀ k, ¬ SemanticOpen c A e.place k)

/-- Unavoidable: no accepted request of the program that leaves a `required` key of a place unsupplied
gives the place a value; so no extension that leaves it unsupplied does. -/
def Unavoidable (c c' : Ctx) (A : Annotations) (es' : List Entry) : Prop :=
  Setup c' A → TotalLaw c' es' → c'.prog = c.prog → c'.δ = c.δ →
    c'.ann = c.ann → ∀ e' ∈ es', ∀ k, RequiredByForm c A e'.place k → c'.req k = none → e'.outcome.NoValue

end Lemma.Ir
