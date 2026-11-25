import Specification.Frames
import Specification.Sources

/-! Stability (`CORE.md` 12, theorem 7) as a statement. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Specification

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout

/-! ## Answers with the frames they make -/

/-- An answer whose frames are each made in one way, for a place that has an entry. -/
structure Good (p : Program) (request : Request) (answer : Answer) : Prop where
  isAnswer : IsAnswer p request answer
  tree : FrameTree p request answer.frames.val
  made : ∀ (i : Nat) f pl, answer.frames.val[i]? = some f → originPlace f.origin = some pl →
    ∃ e ∈ answer.entries.val, e.place = pl
  formed : ∀ k : Usize, k.val < answer.frames.val.length → Formed p answer.frames.val k

/-- No place that frames bind, and no element of a list, is of a request value. -/
structure HoldsNoGiven (p : Program) (frames : List Frame) (α : Analyses) : Prop where
  bindings : ∀ (i : Nat) f (g : Nat) pl, frames[i]? = some f →
    f.implicits.val[g]? = some (.Place pl) → NotGiven p pl
  bounds : ∀ (i : Nat) f (k : Nat) pl, frames[i]? = some f →
    f.variables.val[k]? = some (.Place pl) → NotGiven p pl
  elements : ∀ pl es q, α pl = .value (.list es) → .place q ∈ es → NotGiven p q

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
  | index {es es'} : SameEntries F F' es es' → SameVal F F' (.index es) (.index es')

inductive SameEntries (F F' : List Frame) : List (Usize × List Val) → List (Usize × List Val) → Prop
  | nil : SameEntries F F' [] []
  | cons {i i' : Usize} {key es es'} : Same F F' i.val i'.val → SameEntries F F' es es' →
      SameEntries F F' ((i, key) :: es) ((i', key) :: es')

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

/-- The same keys in two answers, with the same wrong there. -/
def SameNeeds (F F' : List Frame) (N N' : Needs) : Prop :=
  (∀ n ∈ N, ∃ n' ∈ N', SamePlace F F' n.1 n'.1 ∧ n.2 = n'.2) ∧
    ∀ n' ∈ N', ∃ n ∈ N, SamePlace F F' n.1 n'.1 ∧ n.2 = n'.2

/-- The same outcome in two answers. -/
inductive SameOut (F F' : List Frame) : Out → Out → Prop
  | value {v v'} : SameVal F F' v v' → SameOut F F' (.value v) (.value v')
  | veto {m} : SameOut F F' (.veto m) (.veto m)
  | waits {N N'} : SameNeeds F F' N N' → SameOut F F' (.waits N) (.waits N')

/-! ## A request with more data -/

/-- What two requests give a parameter, at one key: nothing, or the same. The rows of a list are keys of
their own, so of them only the number is the same. -/
inductive SameGiven : Option Given → Option Given → Prop
  | nothing : SameGiven none none
  | item {i} : SameGiven (some (.Item i)) (some (.Item i))
  | list {is} : SameGiven (some (.List is)) (some (.List is))
  | rows {ns ns' : alloc.vec.Vec Usize} : ns.val.length = ns'.val.length →
      SameGiven (some (.Rows ns)) (some (.Rows ns'))
  | invalid {n n'} : SameGiven (some (.Invalid n)) (some (.Invalid n'))

/-- Two requests give parameter `x` of the instances of two frames the same. -/
def GivenAlike (request request' : Request) (A A' : Answer) (φ φ' x : Usize) : Prop :=
  ∀ f f', A.frames.val[φ.val]? = some f → A'.frames.val[φ'.val]? = some f' →
    SameGiven (provided request f x) (provided request' f' x)

/-- The second request has more data than the first, for an answer of each: they have one instant, and
where they differ, every parameter that reads the key in the first answer waits for it. Then the key was
not given, or what it was given was invalid or refused. A parameter with a default or of a list type does
not wait for a key that is not given. -/
structure More (p : Program) (request request' : Request) (A A' : Answer) : Prop where
  instant : request'.instant = request.instant
  awaited : ∀ e ∈ A.entries.val, ∀ pl', SamePlace A.frames.val A'.frames.val e.place pl' →
    ∀ node x f, p.terms.val[e.place.term.val]? = some node → node.term = .Parameter x →
    A.frames.val[e.place.frame.val]? = some f → argumentPlace p f e.place.frame x = none →
    ¬ GivenAlike request request' A A' e.place.frame pl'.frame x →
    ∃ N l, out e.outcome = .waits N ∧ (e.place, l) ∈ N

/-- If the place is that of a request value, both requests give the same at its key. -/
def SameAt (p : Program) (request request' : Request) (A A' : Answer) (pl pl' : Place) : Prop :=
  ∀ node x, p.terms.val[pl.term.val]? = some node → node.term = .Given x →
    GivenAlike request request' A A' pl.frame pl'.frame x

/-- A value stays the same value, and a veto stays a veto. -/
def Stays (F F' : List Frame) (o o' : Out) : Prop :=
  (∀ v, o = .value v → SameOut F F' o o') ∧ (o.IsVeto → o'.IsVeto)

/-- 12, theorem 7: more data never changes what is determined. Of the place of a request value this is
said where its key is the same: a value there may be refused, and corrected. Only its parameter reads
it, so nothing else of the first answer holds its place. -/
def Stability : Prop := ∀ (p : Program) (limits : Limits) (request request' : Request)
    (owners owners' : List evaluation.intake.Owner) (A A' : Answer),
  Premises p → OwnersOk p limits.rows.val request owners →
  OwnersOk p limits.rows.val request' owners' → More p request request' A A' →
  Good p request A → Good p request' A' → HoldsNoGiven p A.frames.val (analysisAt A.entries.val) →
  ∀ e ∈ A.entries.val, ∀ e' ∈ A'.entries.val,
    SamePlace A.frames.val A'.frames.val e.place e'.place →
    SameAt p request request' A A' e.place e'.place →
    Stays A.frames.val A'.frames.val (out e.outcome) (out e'.outcome)

end Lemma.Specification
