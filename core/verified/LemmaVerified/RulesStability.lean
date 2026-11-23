import LemmaVerified.Trees

/-! Stability (`CORE.md` 12, theorem 7) as a statement. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open answers programs planning Rules

/-! ## Answers with the frames they make -/

/-- The place that a frame is made for. -/
def madeFor : Origin → Option Place
  | .Root => none
  | .Application pl => some pl
  | .Predicate pl => some pl
  | .Row pl _ => some pl
  | .Element pl _ => some pl

/-- A frame is one of the root, of an instance, of predicates or of an element. -/
inductive Formed (p : Program) (frames : List Frame) : Usize → Prop
  | root : Formed p frames 0#usize
  | providers {k i d origin outer part} : IsInstance p frames i d origin outer part →
      i.val = k.val + 1 → Formed p frames k
  | instance' {i d origin outer part} : IsInstance p frames i d origin outer part →
      Formed p frames i
  | predicate {k place scope v} : IsPredicate frames k place scope v → Formed p frames k
  | element {k place j scope e} : IsElement frames k place j scope e → Formed p frames k

/-- An answer whose frames are each made in one way, for a place that has an entry. -/
structure Good (p : Program) (request : Request) (answer : Answer) : Prop where
  isAnswer : IsAnswer p request answer
  tree : FrameTree p request answer.frames.val
  made : ∀ (i : Nat) f pl, answer.frames.val[i]? = some f → madeFor f.origin = some pl →
    ∃ e ∈ answer.entries.val, e.place = pl
  formed : ∀ k : Usize, k.val < answer.frames.val.length → Formed p answer.frames.val k

/-! ## Frames, places and values of two answers -/

mutual

/-- Frames of two answers that are made in the same way, with the same variables (7.1). -/
inductive Same (F F' : List Frame) : Nat → Nat → Prop
  | mk {i i' : Nat} {f f' : Frame} : F[i]? = some f → F'[i']? = some f' → f.scope = f'.scope →
      SameOrigin F F' f.origin f'.origin →
      SameThunks F F' (f.variables.val.map bound) (f'.variables.val.map bound) → Same F F' i i'

inductive SameOrigin (F F' : List Frame) : Origin → Origin → Prop
  | root : SameOrigin F F' .Root .Root
  | application {pl pl' : Place} : pl.term = pl'.term → Same F F' pl.frame.val pl'.frame.val →
      SameOrigin F F' (.Application pl) (.Application pl')
  | predicate {pl pl' : Place} : pl.term = pl'.term → Same F F' pl.frame.val pl'.frame.val →
      SameOrigin F F' (.Predicate pl) (.Predicate pl')
  | row {pl pl' : Place} {j : Usize} : pl.term = pl'.term → Same F F' pl.frame.val pl'.frame.val →
      SameOrigin F F' (.Row pl j) (.Row pl' j)
  | element {pl pl' : Place} {j : Usize} : pl.term = pl'.term →
      Same F F' pl.frame.val pl'.frame.val → SameOrigin F F' (.Element pl j) (.Element pl' j)

/-- The same value in two answers. -/
inductive SameVal (F F' : List Frame) : Val → Val → Prop
  | boolean {b} : SameVal F F' (.boolean b) (.boolean b)
  | number {q} : SameVal F F' (.number q) (.number q)
  | ratio {q} : SameVal F F' (.ratio q) (.ratio q)
  | text {t} : SameVal F F' (.text t) (.text t)
  | date {d} : SameVal F F' (.date d) (.date d)
  | time {t} : SameVal F F' (.time t) (.time t)
  | instance' {i i' : Usize} : Same F F' i.val i'.val → SameVal F F' (.instance i) (.instance i')
  | unowned {q f} : SameVal F F' (.measure q f none) (.measure q f none)
  | owned {q f} {w w' : Usize} : Same F F' w.val w'.val →
      SameVal F F' (.measure q f (some w)) (.measure q f (some w'))
  | range {a a' b b'} : SameVal F F' a a' → SameVal F F' b b' →
      SameVal F F' (.range a b) (.range a' b')
  | list {es es'} : SameThunks F F' es es' → SameVal F F' (.list es) (.list es')

inductive SameThunk (F F' : List Frame) : Thunk → Thunk → Prop
  | ready {v v'} : SameVal F F' v v' → SameThunk F F' (.ready v) (.ready v')
  | place {pl pl' : Place} : pl.term = pl'.term → Same F F' pl.frame.val pl'.frame.val →
      SameThunk F F' (.place pl) (.place pl')

inductive SameThunks (F F' : List Frame) : List Thunk → List Thunk → Prop
  | nil : SameThunks F F' [] []
  | cons {t t' ts ts'} : SameThunk F F' t t' → SameThunks F F' ts ts' →
      SameThunks F F' (t :: ts) (t' :: ts')

end

/-- The same place in two answers. -/
def SamePlace (F F' : List Frame) (pl pl' : Place) : Prop :=
  pl.term = pl'.term ∧ Same F F' pl.frame.val pl'.frame.val

/-- The same keys in two answers. -/
def SameKeys (F F' : List Frame) (K K' : Set Place) : Prop :=
  (∀ k ∈ K, ∃ k' ∈ K', SamePlace F F' k k') ∧ ∀ k' ∈ K', ∃ k ∈ K, SamePlace F F' k k'

/-- The same reason in two answers. -/
inductive SameWhy (F F' : List Frame) : Why → Why → Prop
  | missing {K K'} : SameKeys F F' K K' → SameWhy F F' (.missing K) (.missing K')
  | computation {m} : SameWhy F F' (.computation m) (.computation m)
  | invalidData {k k' m} : SamePlace F F' k k' → SameWhy F F' (.invalidData k m) (.invalidData k' m)
  | user {m} : SameWhy F F' (.user m) (.user m)

/-- The same outcome in two answers. -/
inductive SameOut (F F' : List Frame) : Out → Out → Prop
  | value {v v'} : SameVal F F' v v' → SameOut F F' (.value v) (.value v')
  | veto {r r'} : SameWhy F F' r r' → SameOut F F' (.veto r) (.veto r')

/-! ## A request with more data -/

/-- The value that a request gives a parameter of a part. -/
def valueOf (request : Request) (n : Nat) (x : Nat) : Option Given := do
  let part ← request.parts.val[n]?
  let value ← part.values.val[x]?
  value

/-- The same request value, rows being parts that correspond. -/
inductive SameGiven (φ : Nat → Nat) : Given → Given → Prop
  | item {i} : SameGiven φ (.Item i) (.Item i)
  | list {is} : SameGiven φ (.List is) (.List is)
  | rows {ns ns' : alloc.vec.Vec Usize} : ns.val.length = ns'.val.length →
      (∀ (j : Nat) (n n' : Usize), ns.val[j]? = some n → ns'.val[j]? = some n' →
        n'.val = φ n.val) → SameGiven φ (.Rows ns) (.Rows ns')

/-- 5.1: the parameter of the definition of an owner is required. -/
def RequiredAt (p : Program) (owners : List intake.Owner) (m x : Nat) : Prop :=
  ∃ owner d definition parameter, owners[m]? = some owner ∧ owner.definition = some d ∧
    p.definitions.val[d.val]? = some definition ∧ definition.parameters.val[x]? = some parameter ∧
    parameter.default = none ∧ parameter.declared.list = none

/-- The second request gives the same values as the first, and more for required parameters only.
`φ` is where the parts of the first are in the second, and `owners` are those of the second. -/
structure Extends (p : Program) (owners : List intake.Owner) (φ : Nat → Nat)
    (request request' : Request) : Prop where
  instant : request'.instant = request.instant
  root : φ 0 = 0
  instance' : φ 1 = 1
  injective : ∀ n m, φ n = φ m → n = m
  part : ∀ (n : Nat), n < request.parts.val.length → φ n < request'.parts.val.length
  child : ∀ n k c, childOf request n k = some c → ∃ c', childOf request' (φ n) k = some c' ∧
    c'.val = φ c.val
  value : ∀ n x g, valueOf request n x = some g → ∃ g', valueOf request' (φ n) x = some g' ∧
    SameGiven φ g g'
  more : ∀ m x g, valueOf request' m x = some g →
    (∃ n h, φ n = m ∧ valueOf request n x = some h) ∨ RequiredAt p owners m x
  referred : ∀ c : Usize, 2 ≤ c.val → c.val < request.parts.val.length →
    ∃ r, refOf request r = some c

/-- 12, theorem 7: without open keys, more data changes nothing; without asked keys, more data turns
no veto into a value. -/
def Stability : Prop := ∀ (p : Program) (limits : Limits) (request request' : Request)
    (owners owners' : List intake.Owner) (φ : Nat → Nat) (A A' : Answer),
  (∀ site, failing p site = none) → OwnersOk p limits.rows.val request owners →
  OwnersOk p limits.rows.val request' owners' → Extends p owners' φ request request' →
  Good p request A → Good p request' A' →
  ∀ e ∈ A.entries.val, ∀ e' ∈ A'.entries.val,
    SamePlace A.frames.val A'.frames.val e.place e'.place →
    ((reading e.analysis).openKeys = ∅ → SameOut A.frames.val A'.frames.val
      (out e.analysis.outcome) (out e'.analysis.outcome) ∧
        (reading e'.analysis).openKeys = ∅) ∧
    ((∃ r, out e.analysis.outcome = .veto r) → (reading e.analysis).askedKeys = ∅ →
      ∃ r, out e'.analysis.outcome = .veto r)

end Lemma.Proofs
