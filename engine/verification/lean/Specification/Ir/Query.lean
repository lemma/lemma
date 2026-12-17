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

/-- The key of a member whose `given` has a fallback. -/
def Evidence.KeyOfFallback (ev : Evidence) (P : Program) (k : Key) : Prop :=
  ∃ (p : Key) (l d : Nat) (D : Definition) (m : MemberDecl) (e : Expr), k = p ++ [.label l] ∧
    ev.site p = some d ∧ P.definitions[d]? = some D ∧ D.member l = some m ∧
    m.expr = .given l (some e)

/-- A key has a value in a request: the request supplies it, or its member has a fallback. -/
def Ctx.HasValue (c : Ctx) (k : Key) : Prop :=
  c.req k ≠ none ∨ c.evidence.KeyOfFallback c.prog k

/-- The keys that the rule of a place consults, in the request `c` or in one that widens it: the key
of a `given` that no argument binds, and the keys of the lists whose rows a value supplied for it
names, when the value has the shape of the member (a value of another shape is the violation
`shape` and reads nothing, `ReadsSup.wrong`), on paths through at most `L.rows` rows. The key of a
`given` in an instance at a path with an unknown position is a key of the world; the values supplied
for it are those supplied for a key it matches. A value may name a unit at a path through any number
of rows, but no request that a plan accepts gives a key on a path through more than `L.rows` rows
(`Ctx.Intake`), so two such requests agree on every key of a longer path: reading it tells them
apart from none. -/
def Ctx.Consults (c : Ctx) (L : Limits) (π : Place) (κ : Key) : Prop :=
  ∃ Φ l fb, π = ⟨Φ, .given l fb⟩ ∧ Φ.instance.argument l = none ∧
    (κ = Φ.keyOf l ∨
      ∃ c' K rv D m, Widens c c' ∧ Key.Matches (Φ.keyOf l) K ∧ c'.req K = some rv ∧
        c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
        Shape c' Φ.instance.definition l m.ty rv ∧ ReqVal.RowKey rv κ ∧ Key.rows κ ≤ L.rows)

/-! ## The query -/

/-- The reach of the answer for `π` (RFC §7): the keys that the places it reads or may still read
consult, in the world of the requests that widen `c`. -/
def Reach (c : Ctx) (A : Annotations) (L : Limits) (π : Place) (k : Key) : Prop :=
  ∃ ρ κ, Reaches (c.widening A L) π ρ ∧ c.Consults L ρ κ ∧ Key.Matches κ k

/-- `needed`: the keys without a value, the key of a `given` with no fallback that no argument binds
and that the request does not supply, that a `present` source of the answer for `π` may still come
from. -/
def Needed (c : Ctx) (A : Annotations) (L : Limits) (π : Place) (k : Key) : Prop :=
  ∃ Φ l, Pending (c.widening A L) π ⟨Φ, .given l none⟩ ∧ Φ.instance.argument l = none ∧
    Key.Matches (Φ.keyOf l) k ∧ c.req k = none

/-- `known`: the keys of the reach that have a value, supplied by the request or by a fallback. -/
def Known (c : Ctx) (A : Annotations) (L : Limits) (π : Place) (k : Key) : Prop :=
  Reach c A L π k ∧ c.HasValue k

/-! ## Must (RFC §5) -/

/-- The requests that a plan of the program of `c` may accept: the same program, precision and
annotations, and keys of members that a request can supply. -/
def Ctx.Accepts (c c' : Ctx) : Prop :=
  c'.prog = c.prog ∧ c'.δ = c.δ ∧ c'.ann = c.ann ∧
    ∀ k, c'.req k ≠ none → c'.evidence.KeyOf c'.prog k

/-- The instances that a place may be in any request of the program of `c` (`Ctx.accepting`): an
instance at a path with an unknown position stands for the instances at every path it matches. -/
def Ctx.MayInst (c : Ctx) (A : Annotations) (L : Limits) (π : Place) (j : Instance) : Prop :=
  MayOut (c.accepting A L) π (.val (.inst j))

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

/-- `must` (RFC §5): the keys without which the place never has a value, in any request of the
program of `c`. A `given` that no argument binds and that has no fallback must have its key, when its
instance is at a path with no unknown position (an instance at an unknown position stands for many,
and none of their keys is one that all of them must have); a bound one what its argument must have; a
binder bound to an element at a known position what the element must have (the unknown element of a
list must have nothing); a strict operator what any operand must have, a list operator what its list
must have; `and` and `or` what every operand must have; a `choose` what its first condition read
must have, and what every way onward must have; a projection what its operand must have, and what
the member must have in every instance the operand may be; `violate` every key, as it never gives a
value. -/
inductive MustFor (c : Ctx) (receivers : Place → Instance → Prop) : Place → Key → Prop where
  | given {Φ : Frame} {l : Nat} (hb : Φ.instance.argument l = none)
      (hp : Segment.position 0 ∉ Φ.instance.path) :
      MustFor c receivers ⟨Φ, .given l none⟩ (Φ.keyOf l)
  | bound {Φ Φ' : Frame} {l : Nat} {fb : Option Expr} {e : Expr} {k : Key}
      (hb : Φ.instance.argument l = some (.pending e Φ')) (h : MustFor c receivers ⟨Φ', e⟩ k) :
      MustFor c receivers ⟨Φ, .given l fb⟩ k
  | name {Φ : Frame} {l : Nat} {D : Definition} {m : MemberDecl} {k : Key}
      (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
      (h : MustFor c receivers ⟨Φ.instance.frame l, m.expr⟩ k) : MustFor c receivers ⟨Φ, .name l⟩ k
  | binder {Φ Φ' : Frame} {i : Nat} {e : Expr} {k : Key}
      (ht : Φ.binders[i]? = some (.pending e Φ')) (hj : Φ.positions[i]? ≠ some 0)
      (h : MustFor c receivers ⟨Φ', e⟩ k) :
      MustFor c receivers ⟨Φ, .binder i⟩ k
  | strict {Φ : Frame} {e p : Expr} {k : Key} (hp : p ∈ e.strictParts) (h : MustFor c receivers ⟨Φ, p⟩ k) :
      MustFor c receivers ⟨Φ, e⟩ k
  | and {Φ : Frame} {es : List Expr} {k : Key} (hne : es ≠ [])
      (h : ∀ p ∈ es, MustFor c receivers ⟨Φ, p⟩ k) :
      MustFor c receivers ⟨Φ, .and es⟩ k
  | or {Φ : Frame} {es : List Expr} {k : Key} (hne : es ≠ [])
      (h : ∀ p ∈ es, MustFor c receivers ⟨Φ, p⟩ k) :
      MustFor c receivers ⟨Φ, .or es⟩ k
  | choose {Φ : Frame} {d : Expr} {bs : List (Expr × Expr)} {ty : Ty} {k : Key}
      (h : MustChooseFor c receivers Φ bs.reverse d k) : MustFor c receivers ⟨Φ, .choose d bs ty⟩ k
  | operand {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {k : Key}
      (h : MustFor c receivers ⟨Φ, e⟩ k) : MustFor c receivers ⟨Φ, .project e l ds ty⟩ k
  | member {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {k : Key}
      (h : ∀ j, receivers ⟨Φ, e⟩ j → ∀ D m, c.prog.definitions[j.definition]? = some D →
        D.member l = some m → MustFor c receivers ⟨j.frame l, m.expr⟩ k) :
      MustFor c receivers ⟨Φ, .project e l ds ty⟩ k
  | violate {Φ : Frame} {g : Nat} {es : List Expr} {ty : Ty} {k : Key} :
      MustFor c receivers ⟨Φ, .violate g es ty⟩ k

/-- What a `choose` must have, its branches in the order they are read: the default when there is no
branch; otherwise what the first condition must have, or what both its body and the rest must have. -/
inductive MustChooseFor (c : Ctx) (receivers : Place → Instance → Prop) :
    Frame → List (Expr × Expr) → Expr → Key → Prop where
  | default {Φ : Frame} {d : Expr} {k : Key} (h : MustFor c receivers ⟨Φ, d⟩ k) : MustChooseFor c receivers Φ [] d k
  | cond {Φ : Frame} {cond body d : Expr} {rest : List (Expr × Expr)} {k : Key}
      (h : MustFor c receivers ⟨Φ, cond⟩ k) : MustChooseFor c receivers Φ ((cond, body) :: rest) d k
  | ways {Φ : Frame} {cond body d : Expr} {rest : List (Expr × Expr)} {k : Key}
      (hb : MustFor c receivers ⟨Φ, body⟩ k) (hr : MustChooseFor c receivers Φ rest d k) :
      MustChooseFor c receivers Φ ((cond, body) :: rest) d k

end

abbrev Must (c : Ctx) (A : Annotations) (L : Limits) := MustFor c (c.MayInst A L)

abbrev MustChoose (c : Ctx) (A : Annotations) (L : Limits) := MustChooseFor c (c.MayInst A L)

/-! ## Key graphs -/

/-- The expression occurrences of a program: the sum over its definitions of their occurrences, as
`TooLarge` counts them, so that a plan bounds it by `largest`. -/
noncomputable def Program.occurrences (P : Program) (A : Annotations) : Nat :=
  ((P.definitions.zipIdx).map fun p => (p.1.occs A p.2 0).length).sum

/-- The weight of the world of a query: the places of the answer, and for each definition and each
number of rows up to `L.rows` the expressions of the program. -/
noncomputable def queryWeight (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) : Nat :=
  es.length + c.prog.definitions.length * (L.rows + 1) * c.prog.occurrences A

/-- Key graphs: for a program and its annotations there is a factor such that, for every request and
limits of a plan of it, the keys of `needed` and of `known` of a place of an answer are those that
key graphs spell, of a size at most the factor times the weight of the world. The factor depends on
the program and its annotations only, not on the request, the limits or the answer. -/
def KeyGraphs (P : Program) (A : Annotations) : Prop :=
  ∃ F : Nat, ∀ (c : Ctx) (L : Limits) (es : List Entry), c.prog = P → Setup c A L →
    TotalLaw c (c.prog.bound A L.rows) es → ∀ e ∈ es,
      ∃ gn gk : KeyGraph,
        (∀ k, Needed c A L e.place k ↔ gn.Spells k) ∧ (∀ k, Known c A L e.place k ↔ gk.Spells k) ∧
        gn.size + gk.size ≤ F * queryWeight c A L es

/-- Input paths charged once each. Include every supplied key and every row key through
the allowed depth named by a supplied value, even if the value is ill shaped or never read. -/
def Ctx.SuppliedPath (c : Ctx) (L : Limits) (k : Key) : Prop :=
  c.req k ≠ none ∨ ∃ K rv, c.req K = some rv ∧ ReqVal.RowKey rv k ∧ Key.rows k ≤ L.rows

/-- Total length of the distinct input paths. Under intake the set of sums is a singleton,
since the request has finite support and each value names finitely many rows. -/
noncomputable def suppliedPathWeight (c : Ctx) (L : Limits) : Nat :=
  sSup {n | ∃ ks : Finset Key, (∀ k, k ∈ ks ↔ c.SuppliedPath L k) ∧ n = ∑ k ∈ ks, k.length}

/-- Compactness accounting for supplied paths. The two direct passes may each spend
one node and one edge per part. Only the original world weight needs a program factor. -/
def KeyGraphsWithPaths (P : Program) (A : Annotations) : Prop :=
  ∃ F : Nat, ∀ (c : Ctx) (L : Limits) (es : List Entry), c.prog = P → Setup c A L →
    TotalLaw c (c.prog.bound A L.rows) es → ∀ e ∈ es,
      ∃ gn gk : KeyGraph,
        (∀ k, Needed c A L e.place k ↔ gn.Spells k) ∧ (∀ k, Known c A L e.place k ↔ gk.Spells k) ∧
        gn.size + gk.size ≤ F * queryWeight c A L es + 4 * suppliedPathWeight c L

/-! ## The theorems (RFC §7) -/

/-- The key that a `present` source names: the path of its subject, then its member. -/
def Source.keyOf (s : Source) : Option Key :=
  s.subject.member.map fun l => s.subject.path ++ [.label l]

/-- Covering: under an extension, every `present` source of the answer for a place names a key of the
earlier `needed`. -/
def Covering (c c' : Ctx) (A : Annotations) (L : Limits) (es' : List Entry) : Prop :=
  Setup c A L → Setup c' A L → TotalLaw c' (c'.prog.bound A L.rows) es' → Extends c c' →
    ∀ e' ∈ es', ∀ s ∈ e'.outcome.sources, s.requirement = .present →
      ∃ k, s.keyOf = some k ∧ Needed c A L e'.place k

/-- Shrinking: under an extension `needed` gains nothing, and `needed ∪ known` gains only keys of the
reach that had no value and that the extension supplies. A row that the earlier request did not make
stood for its row at every position, so it becoming concrete is no gain. -/
def Shrinking (c c' : Ctx) (A : Annotations) (L : Limits) : Prop :=
  Setup c A L → Setup c' A L → Extends c c' → ∀ π,
    (∀ k, Needed c' A L π k → Needed c A L π k) ∧
    ∀ k, Needed c' A L π k ∨ Known c' A L π k →
      Needed c A L π k ∨ Known c A L π k ∨ (Reach c A L π k ∧ ¬ c.HasValue k ∧ c'.req k ≠ none)

/-- Irrelevance: a request that agrees with `c` on `needed ∪ known` of a place gives it the same
outcome. -/
def Irrelevance (c τ : Ctx) (A : Annotations) (L : Limits) (es esτ : List Entry) : Prop :=
  Setup c A L → Setup τ A L → TotalLaw c (c.prog.bound A L.rows) es →
    TotalLaw τ (τ.prog.bound A L.rows) esτ → τ.prog = c.prog → τ.δ = c.δ → τ.ann = c.ann →
    ∀ e ∈ es, ∀ eτ ∈ esτ, e.place = eτ.place →
    (∀ k, Needed c A L e.place k ∨ Known c A L e.place k → τ.req k = c.req k) →
    eτ.outcome = e.outcome

/-- Done: `needed` is empty exactly when the answer has no `present` source. -/
def Done (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) : Prop :=
  Setup c A L → TotalLaw c (c.prog.bound A L.rows) es → ∀ e ∈ es,
    ((∀ k, ¬ Needed c A L e.place k) ↔ ¬ e.outcome.HasPresent)

/-- Unavoidable: no accepted request of the program that leaves a `must` key of a place unsupplied
gives the place a value; so no extension that leaves it unsupplied does. -/
def Unavoidable (c c' : Ctx) (A : Annotations) (L : Limits) (es' : List Entry) : Prop :=
  Setup c' A L → TotalLaw c' (c'.prog.bound A L.rows) es' → c'.prog = c.prog → c'.δ = c.δ →
    c'.ann = c.ann → ∀ e' ∈ es', ∀ k, Must c A L e'.place k → c'.req k = none → e'.outcome.NoValue

end Lemma.Ir
