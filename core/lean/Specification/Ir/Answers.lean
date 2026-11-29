module
public import Specification.Ir.Steps
public import Specification.Ir.Static

/-! Requests, answers, swept places and the laws of the functions (`CORE.md` 7.2, 7.1, 10, 12).

The functions `plan`, `intake`, `eval`, `sweep` and `explain` are given here by what they must
satisfy, not by how they compute it: a law says which answers are right. The Rust is proven to
satisfy them. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## Instance sites and request keys (7.2) -/

/-- The instances that a request can reach: the root, an application at a site, and a row of a list
that a member of an instance at a site holds. -/
inductive Site (P : Program) (ev : Evidence) : Key → Nat → Prop where
  | root : Site P ev [] P.root
  | app {p : Key} {d n f : Nat} {args : List (Nat × Expr)} (h : Site P ev p d)
      (ha : ∃ l, ev.application d n = some (l, .apply f n args)) :
      Site P ev (p ++ [.application n]) f
  | row {p : Key} {d l f j : Nat} {D : Definition} {m : MemberDecl} (h : Site P ev p d)
      (hD : P.definitions[d]? = some D) (hm : D.member l = some m) (hg : m.expr.IsGiven)
      (ht : m.ty = .list (.inst {f}) ∨ m.ty = .list (.row f)) (hj : 1 ≤ j) :
      Site P ev (p ++ [.label l, .position j]) f

/-- The member `l` of the instance at a site is bound by the application that makes it. -/
def Evidence.Sealed (ev : Evidence) (p : Key) (l : Nat) : Prop :=
  ∃ q d n f args, p = q ++ [.application n] ∧ ev.site q = some d ∧
    (∃ o, ev.application d n = some (o, .apply f n args)) ∧ l ∈ args.map Prod.fst

/-- A key is of a member (7.2): the path of an instance at a site, then the label of one of its
members that has a `given`, that no application binds, and that a request can supply. -/
def Evidence.KeyOf (ev : Evidence) (P : Program) (k : Key) : Prop :=
  ∃ (p : Key) (l d : Nat) (D : Definition) (m : MemberDecl), k = p ++ [.label l] ∧
    ev.site p = some d ∧ P.definitions[d]? = some D ∧ D.member l = some m ∧ m.expr.IsGiven ∧
    m.ty.Suppliable ∧ ¬ ev.Sealed p l

/-- The evidence of the sites is right: the definition of the instance at a path is that of the
site of that path, and none where there is none. -/
def Evidence.SitesRight (ev : Evidence) (P : Program) : Prop :=
  ∀ k d, ev.site k = some d ↔ Site P ev k d

/-- What a request value adds to the size of a request (7.2): the rows and the elements. -/
def ReqVal.weight : ReqVal → Nat
  | .rows n => n
  | .list items => items.length
  | _ => 0

/-- A request is accepted by a plan (7.2): its keys are of members, every key below rows is of a row
that the request has, and its row counts and the lengths of its lists add up to at most `N`. A value
of the wrong shape does not make a request ill formed. -/
def Ctx.Intake (c : Ctx) (N : Nat) : Prop :=
  (∀ k, c.req k ≠ none → c.evidence.KeyOf c.prog k) ∧
  (∀ k q l j rest, c.req k ≠ none → k = q ++ [.label l, .position j] ++ rest →
    ∃ n, c.req (q ++ [.label l]) = some (.rows n) ∧ 1 ≤ j ∧ j ≤ n) ∧
  ∃ ks : Finset Key, (∀ k, c.req k ≠ none → k ∈ ks) ∧
    (ks.sum fun k => ((c.req k).map ReqVal.weight).getD 0) ≤ N

/-! ## Answers (7.1) -/

/-- An entry of an answer: a place, its outcome, and the places its rule reads, in order. -/
structure Entry where
  place : Place
  outcome : Outcome
  reads : List Place

/-- The outcomes of the places that have an entry. -/
noncomputable def Memo.ofEntries (es : List Entry) : Memo :=
  fun π => (es.find? (·.place = π)).map (·.outcome)

/-- A sequence of entries is an answer: every place has at most one entry, and the outcome of an
entry is what its rule gives from the outcomes of the places it reads, which have earlier entries
(7.1). -/
def IsAnswer (c : Ctx) (es : List Entry) : Prop :=
  (es.map (·.place)).Nodup ∧
  ∀ i e, es[i]? = some e → Step c (Memo.ofEntries (es.take i)) e.place e.reads e.outcome

/-- The root instance and its places: the members of the root definition (7.2). -/
def Ctx.rootInstance (c : Ctx) : Instance := .mk c.prog.root [] []

def Ctx.RootPlace (c : Ctx) (π : Place) : Prop :=
  ∃ D m, c.prog.definitions[c.prog.root]? = some D ∧ m ∈ D.members ∧
    π = ⟨c.rootInstance.frame m.label, m.expr⟩

/-- A place has an entry. -/
def HasEntry (es : List Entry) (π : Place) : Prop := ∃ e ∈ es, e.place = π

/-- An entry is read by a later one. -/
def ReadLater (es : List Entry) (i : Nat) : Prop :=
  ∃ j e e', i < j ∧ es[i]? = some e ∧ es[j]? = some e' ∧ e.place ∈ e'.reads

/-! ## Swept places (10.4) -/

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

/-! ## The laws of the functions (12, theorem 0) -/

/-- `eval` gives an answer for the root places, with no more entries than the bound, in which every
entry is for a root place or read by a later one. -/
def EvalLaw (c : Ctx) (bound : Nat) (es : List Entry) : Prop :=
  IsAnswer c es ∧ (∀ π, c.RootPlace π → HasEntry es π) ∧ es.length ≤ bound ∧
    ∀ i e, es[i]? = some e → c.RootPlace e.place ∨ ReadLater es i

/-- `sweep` gives an answer for the swept places, with no more entries than the bound, each of them
swept or read by a later one. -/
def SweepLaw (c : Ctx) (bound : Nat) (es : List Entry) : Prop :=
  IsAnswer c es ∧ (∀ π, Swept c (Memo.ofEntries es) π → HasEntry es π) ∧ es.length ≤ bound ∧
    ∀ i e, es[i]? = some e → Swept c (Memo.ofEntries es) e.place ∨ ReadLater es i

/-- The places reached from a place by the reads of an answer. -/
inductive Reached (es : List Entry) (π : Place) : Place → Prop where
  | here : Reached es π π
  | read {a b : Place} {r : List Place} {o : Outcome} (h : Reached es π a)
      (he : ⟨a, o, r⟩ ∈ es.map (fun e => (e.place, e.outcome, e.reads))) (hb : b ∈ r) :
      Reached es π b

/-- `explain` gives the answer for a place in which every entry has its reads, and which holds
exactly the places reached from it by those reads (7.1, 10.1). -/
def ExplainLaw (c : Ctx) (π : Place) (es : List Entry) : Prop :=
  IsAnswer c es ∧ HasEntry es π ∧ ∀ e ∈ es, Reached es π e.place

end Lemma.Ir
