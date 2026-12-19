module
public import Specification.Ir.Steps
public import Specification.Ir.Static

/-! Requests, answers, swept places and the laws of the functions.

The functions `plan`, `intake`, `eval`, `sweep` and `explain` are given here by what they must
satisfy, not by how they compute it: a law says which answers are right. The Rust is proven to
satisfy them. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## Instance sites and request keys -/

/-- A key is of a member: the path of an instance at a site, then the label of one of its
members that has a `given`, that no application binds, and that a request can supply. -/
def Evidence.KeyOf (ev : Evidence) (P : Program) (k : Key) : Prop :=
  ∃ (p : Key) (l d : Nat) (D : Definition) (m : MemberDecl), k = p ++ [.label l] ∧
    ev.site p = some d ∧ P.definitions[d]? = some D ∧ D.member l = some m ∧ m.expr.IsGiven ∧
    m.ty.Suppliable ∧ ¬ ev.Sealed p l

/-- The evidence of the sites is right: the definition of the instance at a path is that of the
site of that path, and none where there is none. -/
def Evidence.SitesRight (ev : Evidence) (P : Program) : Prop :=
  ∀ k d, ev.site k = some d ↔ Site P ev k d

/-- The key of a member whose `given` has a fallback. -/
def Evidence.KeyOfFallback (ev : Evidence) (P : Program) (k : Key) : Prop :=
  ∃ (p : Key) (l d : Nat) (D : Definition) (m : MemberDecl) (e : Expr), k = p ++ [.label l] ∧
    ev.site p = some d ∧ P.definitions[d]? = some D ∧ D.member l = some m ∧
    m.expr = .given l (some e)

/-- The key of a list that a request can supply: of a member with a `given` of a list type that no
application binds. The declared type decides this, also for a request of the wrong shape. -/
def Evidence.ListInput (ev : Evidence) (P : Program) (k : Key) : Prop :=
  ∃ (p : Key) (l d : Nat) (D : Definition) (m : MemberDecl) (e : Elem),
    k = p ++ [.label l] ∧ ev.site p = some d ∧ P.definitions[d]? = some D ∧
    D.member l = some m ∧ m.expr.IsGiven ∧ m.ty = .list e ∧
    m.ty.Suppliable ∧ ¬ ev.Sealed p l

/-- A list is never missing: every list that a request can supply has a fallback. -/
def ListsNeverMissing (P : Program) (A : Annotations) : Prop :=
  ∀ k, (Evidence.ofPlan P A).ListInput P k → (Evidence.ofPlan P A).KeyOfFallback P k

/-- A plan holds for a program and its evidence: accepted, and no list is missing. It depends on no
request and on no size. -/
structure Planned (P : Program) (A : Annotations) : Prop extends Accepted P A where
  hlists : ListsNeverMissing P A

/-- A request belongs to a plan: its keys are of members, every key below rows is of a row that the
request has, and it has finitely many keys. A value of the wrong shape does not make a request ill
formed. -/
structure Ctx.Intake (c : Ctx) : Prop where
  legal : ∀ k, c.req k ≠ none → c.evidence.KeyOf c.prog k
  made : ∀ k, c.req k ≠ none → c.PathMade k
  finite : {k | c.req k ≠ none}.Finite

/-! ## Answers -/

/-- An entry of an answer: a place, its outcome, and the places its rule reads, in order. Every entry
of an answer holds these reads. The outcome of an expression whose value is an instance or a list
covers which instance or list it is; its members and elements have outcomes of their own. -/
structure Entry where
  place : Place
  outcome : Outcome
  reads : List Place

/-- The outcomes of the places that have an entry. -/
noncomputable def Memo.ofEntries (es : List Entry) : Memo :=
  fun π => (es.find? (·.place = π)).map (·.outcome)

/-- A sequence of entries is an answer: every place has at most one entry, and the outcome of an
entry is what its rule gives from the outcomes of the places it reads, which have earlier entries. -/
def IsAnswer (c : Ctx) (es : List Entry) : Prop :=
  (es.map (·.place)).Nodup ∧
  ∀ i e, es[i]? = some e → Step c (Memo.ofEntries (es.take i)) e.place e.reads e.outcome

/-- The root instance and its places: the members of the root definition. -/
def Ctx.rootInstance (c : Ctx) : Instance := .mk c.prog.root [] []

def Ctx.RootPlace (c : Ctx) (π : Place) : Prop :=
  ∃ D m, c.prog.definitions[c.prog.root]? = some D ∧ m ∈ D.members ∧
    π = ⟨c.rootInstance.frame m.label, m.expr⟩

/-- A place has an entry. -/
def HasEntry (es : List Entry) (π : Place) : Prop := ∃ e ∈ es, e.place = π

/-- An entry is read by a later one. -/
def ReadLater (es : List Entry) (i : Nat) : Prop :=
  ∃ j e e', i < j ∧ es[i]? = some e ∧ es[j]? = some e' ∧ e.place ∈ e'.reads

/-! ## Swept places -/

mutual

/-- The least set that contains the root places and, for every swept value: for a list, each element
that is an expression in a frame; for an instance, the place of each member. -/
inductive Swept (c : Ctx) (M : Memo) : Place → Prop where
  | root {π : Place} (h : c.RootPlace π) : Swept c M π
  | list {π : Place} {ts : List Thunk} {t : Thunk} {e : Expr} {Φ : Frame}
      (hπ : Swept c M π) (hv : M π = some (.val (.list ts))) (ht : t ∈ ts)
      (he : t = .pending e Φ) : Swept c M ⟨Φ, e⟩
  | inst {π : Place} {v : Value} {j : Instance} {D : Definition} {m : MemberDecl}
      (hπ : Swept c M π) (hv : SweptValue c M v) (hj : v = .inst j)
      (hD : c.prog.definitions[j.definition]? = some D) (hm : m ∈ D.members) :
      Swept c M ⟨j.frame m.label, m.expr⟩

/-- A value of a swept place, and the values inside what it holds. -/
inductive SweptValue (c : Ctx) (M : Memo) : Value → Prop where
  | place {π : Place} {v : Value} (hπ : Swept c M π) (hv : M π = some (.val v)) :
      SweptValue c M v
  | ready {ts : List Thunk} {t : Thunk} {v : Value} (h : SweptValue c M (.list ts)) (ht : t ∈ ts)
      (hr : t = .ready v) : SweptValue c M v
  | row {rows : List (Instance × List Value)} {j : Instance} {ks : List Value}
      (h : SweptValue c M (.keyed rows)) (hr : (j, ks) ∈ rows) : SweptValue c M (.inst j)

end

/-! ## The places of a request -/

/-- The parts of an expression that are evaluated in its own frame: all its parts but the body of a
list operator, which is evaluated in the frame of each element. -/
def Expr.framedParts (e : Expr) : List Expr :=
  match e.bodyOp? with
  | some (l, _) => [l]
  | none => e.parts

/-- The places that the rule of a place may read, by the outcomes of `M`, whatever the outcomes of
the places it reads: each part of its expression in its frame (`Expr.framedParts`), the body of a list
operator in the frame of each element of its list, when the list has a value, and every place that its
rule reads. -/
inductive MayRead (c : Ctx) (M : Memo) : Place → Place → Prop where
  | part {Φ : Frame} {e p : Expr} (hp : p ∈ e.framedParts) : MayRead c M ⟨Φ, e⟩ ⟨Φ, p⟩
  | element {Φ : Frame} {e l b : Expr} {v : Value} {ts : List Thunk} {t : Thunk} {j : Nat}
      (hb : e.bodyOp? = some (l, b)) (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some ts)
      (ht : ts[j]? = some t) : MayRead c M ⟨Φ, e⟩ ⟨Φ.extend e t (j + 1), b⟩
  | read {π ρ : Place} {rs : List Place} {o : Outcome} (h : Step c M π rs o) (hr : ρ ∈ rs) :
      MayRead c M π ρ

mutual

/-- The places of a request, by the outcomes of `M`: the least set that contains the root places,
every place that the rule of one of them may read (`MayRead`), and, for every value that one of them
has: for a list, each element that is an expression in a frame; for an instance, the place of each
member and the size of each unit of its tables. Every place that can have an outcome for the request
is one of them, also when evaluation does not read it, as a branch that `choose` does not take. -/
inductive Placed (c : Ctx) (M : Memo) : Place → Prop where
  | root {π : Place} (h : c.RootPlace π) : Placed c M π
  | read {π ρ : Place} (hπ : Placed c M π) (h : MayRead c M π ρ) : Placed c M ρ
  | list {π : Place} {ts : List Thunk} {t : Thunk} {e : Expr} {Φ : Frame}
      (hπ : Placed c M π) (hv : M π = some (.val (.list ts))) (ht : t ∈ ts)
      (he : t = .pending e Φ) : Placed c M ⟨Φ, e⟩
  | inst {v : Value} {j : Instance} {D : Definition} {m : MemberDecl}
      (hv : PlacedValue c M v) (hj : v = .inst j)
      (hD : c.prog.definitions[j.definition]? = some D) (hm : m ∈ D.members) :
      Placed c M ⟨j.frame m.label, m.expr⟩
  | size {v : Value} {j : Instance} {D : Definition} {t : Table} {r : UnitRow}
      (hv : PlacedValue c M v) (hj : v = .inst j)
      (hD : c.prog.definitions[j.definition]? = some D) (ht : t ∈ D.tables) (hr : r ∈ t.rows) :
      Placed c M ⟨j.sizeFrame, .sizeOf t.measure r.name⟩

/-- A value of a place of the request, and the values inside what it holds. -/
inductive PlacedValue (c : Ctx) (M : Memo) : Value → Prop where
  | place {π : Place} {v : Value} (hπ : Placed c M π) (hv : M π = some (.val v)) :
      PlacedValue c M v
  | ready {ts : List Thunk} {t : Thunk} {v : Value} (h : PlacedValue c M (.list ts)) (ht : t ∈ ts)
      (hr : t = .ready v) : PlacedValue c M v
  | row {rows : List (Instance × List Value)} {j : Instance} {ks : List Value}
      (h : PlacedValue c M (.keyed rows)) (hr : (j, ks) ∈ rows) : PlacedValue c M (.inst j)

end

mutual

/-- The places of a request (`Placed`) that are reached from the root places through places that have
an entry in `es`: the rule of a place is read only when the place has an entry. Every swept place of an
answer is one of them, and every place of the request is one of them in an answer that gives every place
of the request an entry (`TotalLaw`). -/
inductive PlacedIn (c : Ctx) (es : List Entry) : Place → Prop where
  | root {π : Place} (h : c.RootPlace π) : PlacedIn c es π
  | read {π ρ : Place} (hπ : PlacedIn c es π) (he : HasEntry es π)
      (h : MayRead c (Memo.ofEntries es) π ρ) : PlacedIn c es ρ
  | list {π : Place} {ts : List Thunk} {t : Thunk} {e : Expr} {Φ : Frame}
      (hπ : PlacedIn c es π) (hv : Memo.ofEntries es π = some (.val (.list ts))) (ht : t ∈ ts)
      (he : t = .pending e Φ) : PlacedIn c es ⟨Φ, e⟩
  | inst {v : Value} {j : Instance} {D : Definition} {m : MemberDecl}
      (hv : PlacedInValue c es v) (hj : v = .inst j)
      (hD : c.prog.definitions[j.definition]? = some D) (hm : m ∈ D.members) :
      PlacedIn c es ⟨j.frame m.label, m.expr⟩
  | size {v : Value} {j : Instance} {D : Definition} {t : Table} {r : UnitRow}
      (hv : PlacedInValue c es v) (hj : v = .inst j)
      (hD : c.prog.definitions[j.definition]? = some D) (ht : t ∈ D.tables) (hr : r ∈ t.rows) :
      PlacedIn c es ⟨j.sizeFrame, .sizeOf t.measure r.name⟩

/-- A value of a place of `PlacedIn`, and the values inside what it holds. -/
inductive PlacedInValue (c : Ctx) (es : List Entry) : Value → Prop where
  | place {π : Place} {v : Value} (hπ : PlacedIn c es π)
      (hv : Memo.ofEntries es π = some (.val v)) : PlacedInValue c es v
  | ready {ts : List Thunk} {t : Thunk} {v : Value} (h : PlacedInValue c es (.list ts)) (ht : t ∈ ts)
      (hr : t = .ready v) : PlacedInValue c es v
  | row {rows : List (Instance × List Value)} {j : Instance} {ks : List Value}
      (h : PlacedInValue c es (.keyed rows)) (hr : (j, ks) ∈ rows) : PlacedInValue c es (.inst j)

end

/-! ## The laws of the functions (12, theorem 0) -/

/-- `eval` gives an answer for the root places, in which every entry is for a root place or read by
a later one. -/
def EvalLaw (c : Ctx) (es : List Entry) : Prop :=
  IsAnswer c es ∧ (∀ π, c.RootPlace π → HasEntry es π) ∧
    ∀ i e, es[i]? = some e → c.RootPlace e.place ∨ ReadLater es i

/-- `sweep` gives an answer for the swept places, each of them swept or read by a later one. -/
def SweepLaw (c : Ctx) (es : List Entry) : Prop :=
  IsAnswer c es ∧ (∀ π, Swept c (Memo.ofEntries es) π → HasEntry es π) ∧
    ∀ i e, es[i]? = some e → Swept c (Memo.ofEntries es) e.place ∨ ReadLater es i

/-- `total` gives an answer for every place of the request (`Placed`), each of them a place of the
request. -/
def TotalLaw (c : Ctx) (es : List Entry) : Prop :=
  IsAnswer c es ∧ (∀ π, Placed c (Memo.ofEntries es) π → HasEntry es π) ∧
    ∀ e ∈ es, Placed c (Memo.ofEntries es) e.place

/-- The places reached from a place by the reads of an answer. -/
inductive Reached (es : List Entry) (π : Place) : Place → Prop where
  | here : Reached es π π
  | read {a b : Place} {r : List Place} {o : Outcome} (h : Reached es π a)
      (he : ⟨a, o, r⟩ ∈ es.map (fun e => (e.place, e.outcome, e.reads))) (hb : b ∈ r) :
      Reached es π b

/-- `explain` gives the answer for a place in which every entry has its reads, and which holds
exactly the places reached from it by those reads: the answer for one place with its trace. -/
def ExplainLaw (c : Ctx) (π : Place) (es : List Entry) : Prop :=
  IsAnswer c es ∧ HasEntry es π ∧ ∀ e ∈ es, Reached es π e.place

/-- Two answers give every place they share the same outcome and the same reads (the places of
an explanation have the outcome that `eval` and `sweep` give them, and `sweep` takes what `eval`
does). -/
def Entries.Agree (es es' : List Entry) : Prop :=
  ∀ e ∈ es, ∀ e' ∈ es', e.place = e'.place → e.outcome = e'.outcome ∧ e.reads = e'.reads

end Lemma.Ir
