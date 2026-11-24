module
public import Specification.Meaning

/-! What an evaluation reads, and the open and asked keys (`CORE.md` 10), in mathematics of its own.

A site is an occurrence: a term in a frame, or what gives a parameter its value. The rule of a site
says what it reads, in order, and what its analysis is of those. A derivation is a tree of rules. -/

@[expose] public section

namespace Lemma.Meaning

/-! ## Analyses (10.2) -/

/-- An analysis: the outcome, the open keys and the asked keys. -/
structure Analysis where
  outcome : Outcome
  opened : Set Key
  asked : Set Key

/-- The asked keys of a value are none. -/
def mk (o : Outcome) (K A : Set Key) : Analysis :=
  match o with
  | .value _ => ⟨o, K, ∅⟩
  | .veto _ => ⟨o, K, A⟩

def settledValue (v : Value) : Analysis := ⟨.value v, ∅, ∅⟩
def fixed (r : Reason) : Analysis := ⟨.veto r, ∅, ∅⟩
/-- An outcome that no key changes. -/
def constant (o : Outcome) : Analysis := ⟨o, ∅, ∅⟩

namespace Analysis

def Settled (a : Analysis) : Prop := a.opened = ∅
def IsValue (a : Analysis) : Prop := ∃ v, a.outcome = .value v
/-- If it has a value, that is a boolean. -/
def Boolean (a : Analysis) : Prop := ∀ v, a.outcome = .value v → ∃ b, v = .boolean b
/-- A veto with a reason other than `missing`. -/
def Hard (a : Analysis) : Prop := ∃ r, a.outcome = .veto r ∧ r.Hard
def Definitive (a : Analysis) : Prop := a.Settled ∧ a.Hard
def CanYield (a : Analysis) : Prop := a.IsValue ∨ a.asked ≠ ∅
/-- The outcome is an absorbing value. -/
def Absorbs (β : Bool) (a : Analysis) : Prop := a.outcome = .value (.boolean β)
/-- It is an absorbing value, and settled. -/
def Decides (β : Bool) (a : Analysis) : Prop := a.Settled ∧ a.Absorbs β

/-- The open keys of a value, the asked keys of a veto. -/
def askOrOpen (a : Analysis) : Set Key :=
  match a.outcome with
  | .value _ => a.opened
  | .veto _ => a.asked

end Analysis

/-- The union of sets of keys. -/
def union (l : List (Set Key)) : Set Key := {k | ∃ s ∈ l, k ∈ s}

/-- 7.4: the outcome of a strict operator, of analyses. -/
inductive StrictOut (f : List Value → Option Outcome) : List Analysis → Outcome → Prop
  | stop {before a after r} : (∀ b ∈ before, ¬ b.Hard) → a.outcome = .veto r → r.Hard →
      StrictOut f (before ++ a :: after) (.veto r)
  | missing {as} : (∀ a ∈ as, ¬ a.Hard) → (∃ a ∈ as, ¬ a.IsValue) →
      StrictOut f as (.veto (.missing {k | ∃ a ∈ as, ∃ K, a.outcome = .veto (.missing K) ∧ k ∈ K}))
  | value {as vs o} : as.map (·.outcome) = vs.map .value → f vs = some o → StrictOut f as o

open Classical in
/-- 10.2: `strict`, of the analyses it reads. -/
noncomputable def strictOf (as : List Analysis) (o : Outcome) : Analysis :=
  mk o (union (as.map (·.opened)))
    (if ∃ a ∈ as, a.Definitive then ∅ else union (as.map (·.askOrOpen)))

/-- 10.2: `dependent`, of a value and of what is computed from it. -/
def dependent (a b : Analysis) : Analysis :=
  mk b.outcome (a.opened ∪ b.opened) (a.opened ∪ b.asked)

/-- 7.5: the outcome of `and` or `or`, of analyses. -/
inductive JunctionOut (β : Bool) : List Analysis → Outcome → Prop
  | absorbed {before a after} : (∀ b ∈ before, b.Boolean) → a.Absorbs β →
      JunctionOut β (before ++ a :: after) (.value (.boolean β))
  | veto {before a after r} : (∀ b ∈ before ++ a :: after, b.Boolean ∧ ¬ b.Absorbs β) →
      (∀ b ∈ before, b.IsValue) → a.outcome = .veto r →
      JunctionOut β (before ++ a :: after) (.veto r)
  | all {as} : (∀ a ∈ as, a.outcome = .value (.boolean !β)) →
      JunctionOut β as (.value (.boolean !β))

open Classical in
/-- 10.2: `junction`, of the analyses it reads. -/
noncomputable def junctionOf (β : Bool) (as : List Analysis) (o : Outcome) : Analysis :=
  if ∃ a ∈ as, a.Decides β then settledValue (.boolean β)
  else mk o (union (as.map (·.opened))) (union (as.map (·.opened)))

/-- 7.6: the outcome of a branch. -/
def branchOut (c b d : Analysis) : Outcome :=
  match c.outcome with
  | .value (.boolean true) => b.outcome
  | .value _ => d.outcome
  | .veto r => .veto r

open Classical in
/-- 10.2: `branch`, for a condition that is not settled. -/
noncomputable def branchOf (c b d : Analysis) : Analysis :=
  mk (branchOut c b d) (c.opened ∪ b.opened ∪ d.opened)
    (if b.CanYield ∨ d.CanYield then
      c.opened ∪ (if b.CanYield then b.asked else ∅) ∪ (if d.CanYield then d.asked else ∅)
    else ∅)

/-- 7.7: `probe`. -/
def probe (a : Analysis) : Analysis :=
  ⟨.value (.boolean (match a.outcome with | .value _ => false | .veto _ => true)), a.opened, ∅⟩

/-- 7.8: the check of a condition: it refuses when the condition is false. -/
def checked (refusal : Reason) (a : Analysis) : Analysis :=
  match a.outcome with
  | .value (.boolean false) => ⟨.veto refusal, a.opened, a.opened⟩
  | _ => a

/-! ## Sites and reads (7.1, 10.1) -/

/-- An occurrence: a term in a frame, the place of a parameter of an instance, or that of its request
value. -/
inductive Site where
  | term (Φ : Frame) (t : Term)
  | parameter (i : Instance) (x : Nat)
  | given (i : Instance) (x : Nat)

/-- What a site reads: a site with its analysis, and whether evaluation demands it. -/
structure Read where
  site : Site
  analysis : Analysis
  demanded : Prop

/-- What a walk over sites reads: up to and including the first that stops it. Those after the first
that ends the demand are not demanded. -/
inductive Walk (stops ends : Analysis → Prop) : Prop → List Site → List Read → Prop
  | done {w} : Walk stops ends w [] []
  | stop {w s ss a} : stops a → Walk stops ends w (s :: ss) [⟨s, a, w⟩]
  | go {w s ss a rs} : ¬ stops a → Walk stops ends (w ∧ ¬ ends a) ss rs →
      Walk stops ends w (s :: ss) (⟨s, a, w⟩ :: rs)

/-- The analyses of reads. -/
def analyses (rs : List Read) : List Analysis := rs.map (·.analysis)

/-- 7.4, 10.2: a strict operator over sites. -/
inductive Strictly (ss : List Site) (f : List Value → Option Outcome) : Analysis → List Read → Prop
  | mk {rs o} : Walk Analysis.Definitive Analysis.Hard True ss rs → StrictOut f (analyses rs) o →
      Strictly ss f (strictOf (analyses rs) o) rs

/-- 7.5, 10.2: `and` or `or` over sites. -/
inductive Joined (β : Bool) (ss : List Site) : Analysis → List Read → Prop
  | mk {rs o} : Walk (Analysis.Decides β) (Analysis.Absorbs β) True ss rs →
      JunctionOut β (analyses rs) o → Joined β ss (junctionOf β (analyses rs) o) rs

/-- A site that is read first, and what depends on its value. -/
inductive Headed (s : Site) (rest : Value → Analysis → List Read → Prop) : Analysis → List Read → Prop
  | value {a b v rs} : a.outcome = .value v → rest v b rs →
      Headed s rest (dependent a b) (⟨s, a, True⟩ :: rs)
  | veto {a r} : a.outcome = .veto r → Headed s rest a [⟨s, a, True⟩]

/-- 7.6, 10.2: conditions with what they select, from the last, and what there is otherwise. `w` says
whether evaluation gets this far. -/
inductive Chosen (last : Prop → Analysis → List Read → Prop) :
    Prop → List (Site × Site) → Analysis → List Read → Prop
  | last {w a rs} : last w a rs → Chosen last w [] a rs
  | yes {w c b cs a e} : a.Settled → a.outcome = .value (.boolean true) →
      Chosen last w ((c, b) :: cs) e [⟨c, a, w⟩, ⟨b, e, w⟩]
  | no {w c b cs a e rs} : a.Settled → a.outcome = .value (.boolean false) →
      Chosen last w cs e rs → Chosen last w ((c, b) :: cs) e (⟨c, a, w⟩ :: rs)
  | fixed {w c b cs a r} : a.Settled → a.outcome = .veto r →
      Chosen last w ((c, b) :: cs) (fixed r) [⟨c, a, w⟩]
  | unsettled {w c b cs a e d rs} : ¬ a.Settled → a.Boolean →
      Chosen last (w ∧ a.outcome = .value (.boolean false)) cs d rs →
      Chosen last w ((c, b) :: cs) (branchOf a e d)
        (⟨c, a, w⟩ :: ⟨b, e, w ∧ a.outcome = .value (.boolean true)⟩ :: rs)

/-- A site that is read. -/
inductive Follows (s : Site) : Prop → Analysis → List Read → Prop
  | mk {w a} : Follows s w a [⟨s, a, w⟩]

/-- 7.1: a thunk that is forced. -/
inductive Forced : Thunk → Analysis → List Read → Prop
  | ready {v} : Forced (.ready v) (settledValue v) []
  | term {Φ t a} : Forced (.term Φ t) a [⟨.term Φ t, a, True⟩]

/-! ## The rules (7, 10.3) -/

variable (P : Program) (σ : Request)

/-- 7.9: the site of the field of an instance with a label: a parameter, or the body of a result. -/
def Program.fieldSite (i : Instance) (label : Nat) : Option Site := do
  let D ← P.definitionOf i
  match D.parameters.findIdx? (·.label = label) with
  | some x => some (.parameter i x)
  | none => (D.results.find? (·.label = label)).map fun q => .term i.frame q.body

/-- 7.11: the owner that a term is, and what depends on it. -/
inductive Owned (Φ : Frame) (ω : Option Term) (rest : Option Instance → Analysis → List Read → Prop) :
    Analysis → List Read → Prop
  | nobody {a rs} : ω = none → rest none a rs → Owned Φ ω rest a rs
  | somebody {e a rs} : ω = some e →
      Headed (.term Φ e) (fun v b rs => ∃ w, v = .instance w ∧ rest (some w) b rs) a rs →
      Owned Φ ω rest a rs

/-- 7.11: what depends on the scales of units for an owner. -/
inductive Sized (F : Nat) (us : List Nat) (f : (Nat → ℚ) → Option Outcome) :
    Option Instance → Analysis → List Read → Prop
  | literals {o} : f (P.scale F [] []) = some o → Sized F us f none (constant o) []
  | scales {w a rs} :
      Strictly ((P.scaleTerms F (P.dynamics F us) w).map fun x => .term x.1 x.2)
        (fun vs => f (P.scale F (P.dynamics F us) vs)) a rs →
      Sized F us f (some w) a rs

/-- 7.8: what gives a parameter its outcome before its predicates, and the reason of a predicate that
refuses it. -/
inductive Gives' (i : Instance) (x : Nat) (p : Parameter) : (Nat → Reason) → Analysis → List Read → Prop
  | argument {Φ t a} : i.argument x = some (Φ, t) →
      Gives' i x p ofComputation a [⟨.term Φ t, a, True⟩]
  | request {a g} : i.argument x = none → σ (i.path ++ [.label p.label]) = some g →
      Gives' i x p (ofData (i.path ++ [.label p.label])) a [⟨.given i x, a, True⟩]
  | default {t a} : i.argument x = none → σ (i.path ++ [.label p.label]) = none →
      p.default = some t → Gives' i x p ofComputation a [⟨.term i.frame t, a, True⟩]
  | nothing {a} : i.argument x = none → σ (i.path ++ [.label p.label]) = none →
      p.default = none → Gives' i x p ofComputation a [⟨.given i x, a, True⟩]

/-- 7.8, 10.3: the place of a request value. -/
inductive Provides (i : Instance) (p : Parameter) : Analysis → List Read → Prop
  | plain {g o} : σ (i.path ++ [.label p.label]) = some g → p.measure = none → g.units = [] →
      givenOut σ.instant.offset 0 none (fun _ => 0) g = some o → Provides i p (constant o) []
  | measures {g F ω a rs} : σ (i.path ++ [.label p.label]) = some g → p.measure = some (F, ω) →
      (∀ n, g ≠ .rows n) →
      Owned i.frame ω (fun w => Sized P F g.units
        (fun scale => givenOut σ.instant.offset F w scale g) w) a rs → Provides i p a rs
  | rows {n d} : σ (i.path ++ [.label p.label]) = some (.rows n) → p.rows = some d →
      p.measure = none → Provides i p (settledValue (.list (i.rows p.label d n))) []
  | noElements : σ (i.path ++ [.label p.label]) = none → p.list = true →
      Provides i p (settledValue (.list [])) []
  | nothing : σ (i.path ++ [.label p.label]) = none → p.list = false →
      Provides i p ⟨.veto (.missing {i.path ++ [.label p.label]}),
        {i.path ++ [.label p.label]}, {i.path ++ [.label p.label]}⟩ []

/-- 7.8, 10.3: predicates of a value. -/
inductive Refined (i : Instance) (refusal : Nat → Reason) (cs : List Predicate) (v : Value) :
    Analysis → List Read → Prop
  | mk {rs o} :
      (∃ checks : List Read, checks.length = rs.length ∧
        (∀ (n : Nat) (c : Predicate) (r k : Read), cs[n]? = some c → rs[n]? = some r →
          checks[n]? = some k → k.site = r.site ∧ k.demanded = r.demanded ∧
          k.analysis = checked (refusal c.message) r.analysis) ∧
        Strictly (cs.map fun c => .term (.mk i [.ready v]) c.condition) (fun _ => some (.value v)) o
          checks) →
      Refined i refusal cs v o rs

/-- 7.10, 10.3: a list operator over the elements of its list. -/
inductive Each' (Φ : Frame) (b : Term) (ls : List Thunk) : ListOperator → Analysis → List Read → Prop
  | map : Each' Φ b ls .map (settledValue (.list (ls.map fun ℓ => .term (Φ.extend ℓ) b))) []
  | collect {op a rs} : op = .filter ∨ (∃ d, op = .sort d) ∨ (∃ k, op = .sum k) ∨
        (∃ k, op = .product k) ∨ op = .unique ∨ op = .index →
      Strictly (ls.map fun ℓ => .term (Φ.extend ℓ) b) (collect P.precision op ls) a rs →
      Each' Φ b ls op a rs
  | find {a rs} :
      Chosen (fun _ a rs => a = fixed (.computation .noMatch) ∧ rs = []) True
        (ls.map fun ℓ => (.term (Φ.extend ℓ) b, .term (Φ.extend ℓ) (.binder Φ.bound.length))) a rs →
      Each' Φ b ls .find a rs
  | quantifier {β a rs} : Joined β (ls.map fun ℓ => .term (Φ.extend ℓ) b) a rs →
      Each' Φ b ls (.junction β) a rs

/-- The rule of a site: its analysis, and what it reads. -/
inductive Rule : Site → Analysis → List Read → Prop
  | boolean {Φ b} : Rule (.term Φ (.boolean b)) (settledValue (.boolean b)) []
  | number {Φ q} : Rule (.term Φ (.number q)) (settledValue (.number q)) []
  | ratio {Φ q} : Rule (.term Φ (.ratio q)) (settledValue (.ratio q)) []
  | text {Φ s} : Rule (.term Φ (.text s)) (settledValue (.text s)) []
  | date {Φ d written} : Rule (.term Φ (.date d written))
      (settledValue (.date (d.placed written σ.instant.offset))) []
  | time {Φ t written} : Rule (.term Φ (.time t written))
      (settledValue (.time (t.placed written σ.instant.offset))) []
  | instant {Φ} : Rule (.term Φ .instant) (settledValue (.date σ.instant)) []
  | self {Φ i} : Φ.inst = some i → Rule (.term Φ .self) (settledValue (.instance i)) []
  | apply {Φ f n arguments providers} : Rule (.term Φ (.apply f n arguments providers))
      (settledValue (.instance (.applied Φ f n arguments providers))) []
  | list {Φ es} : Rule (.term Φ (.list es)) (settledValue (.list (es.map fun e => .term Φ e))) []
  | user {Φ m} : Rule (.term Φ (.veto .user m)) (fixed (.user m)) []
  | computation {Φ m} :
      Rule (.term Φ (.veto .computation m)) (fixed (.computation (.program m))) []
  | binder {Φ k ℓ a rs} : Φ.bound[k]? = some ℓ → Forced ℓ a rs → Rule (.term Φ (.binder k)) a rs
  | read {Φ i x a} : Φ.inst = some i →
      Rule (.term Φ (.parameter x)) a [⟨.parameter i x, a, True⟩]
  | result {Φ i D r q a} : Φ.inst = some i → P.definitionOf i = some D → D.results[r]? = some q →
      Rule (.term Φ (.result r)) a [⟨.term i.frame q.body, a, True⟩]
  | implicit {Φ Φ' g t a} : Φ.binding P g = some (Φ', t) →
      Rule (.term Φ (.implicit g)) a [⟨.term Φ' t, a, True⟩]
  | rootBinding {Φ g t a} : Φ.binding P g = none → P.implicits[g]? = some t →
      Rule (.term Φ (.implicit g)) a [⟨.term .root t, a, True⟩]
  | parameter {i D x p refusal a rs} : P.definitionOf i = some D → D.parameters[x]? = some p →
      Gives' σ i x p refusal a rs → (¬ a.IsValue ∨ p.predicates = []) →
      Rule (.parameter i x) a rs
  | refined {i D x p refusal a b v rs rs'} : P.definitionOf i = some D → D.parameters[x]? = some p →
      Gives' σ i x p refusal a rs → a.outcome = .value v → p.predicates ≠ [] →
      Refined i refusal p.predicates v b rs' → Rule (.parameter i x) (dependent a b) (rs ++ rs')
  | given {i D x p a rs} : P.definitionOf i = some D → D.parameters[x]? = some p →
      Provides P σ i p a rs → Rule (.given i x) a rs
  | project {Φ e label a rs} : Headed (.term Φ e) (fun v b rs => ∃ i s, v = .instance i ∧
        P.fieldSite i label = some s ∧ rs = [⟨s, b, True⟩]) a rs →
      Rule (.term Φ (.project e label)) a rs
  | primitive {Φ op es a rs} : Strictly (es.map fun e => .term Φ e) (applied P.precision op) a rs →
      Rule (.term Φ (.primitive op es)) a rs
  | junction {Φ β es a rs} : Joined β (es.map fun e => .term Φ e) a rs →
      Rule (.term Φ (.junction β es)) a rs
  | choose {Φ d bs a rs} : Chosen (Follows (.term Φ d)) True
        (bs.map fun b => (.term Φ b.1, .term Φ b.2)).reverse a rs →
      Rule (.term Φ (.choose d bs)) a rs
  | probe {Φ e a} : Rule (.term Φ (.isVeto e)) (probe a) [⟨.term Φ e, a, True⟩]
  | each {Φ op e b a rs} : Headed (.term Φ e) (fun v b' rs' => ∃ ls, v = .list ls ∧
        Each' P Φ b ls op b' rs') a rs → Rule (.term Φ (.each op e b)) a rs
  | end {Φ last e a rs} : Headed (.term Φ e) (fun v b rs' => ∃ ls, v = .list ls ∧
        match (if last then ls.getLast? else ls.head?) with
        | some ℓ => Forced ℓ b rs'
        | none => b = fixed (.computation .listEmpty) ∧ rs' = []) a rs →
      Rule (.term Φ (.end last e)) a rs
  | quantity {Φ n F u ω a rs} :
      Owned Φ ω (fun w => Sized P F [u] (fun scale => some (inUnit F w n (scale u))) w) a rs →
      Rule (.term Φ (.quantity n F u ω)) a rs
  | magnitude {Φ e F u a rs} : Headed (.term Φ e) (fun v b rs' => ∃ q F' w, v = .measure q F' w ∧
        Sized P F [u] (fun scale => some (magnitudeIn q (scale u))) w b rs') a rs →
      Rule (.term Φ (.magnitude e F u)) a rs
  | keep {Φ op es j a rs} : Strictly (es.map fun e => .term Φ e) (kept' P.precision op j) a rs →
      Rule (.term Φ (.keep op es j)) a rs
  | fresh {Φ op es F ω a rs} : Owned Φ ω (fun w => Strictly (es.map fun e => .term Φ e)
        (fun vs => measured F w (applied P.precision op vs))) a rs →
      Rule (.term Φ (.fresh op es F ω)) a rs
  | total {Φ F ω e b a rs} : Headed (.term Φ e) (fun v b' rs' => ∃ ls, v = .list ls ∧
        Owned Φ ω (fun w => Strictly (ls.map fun ℓ => .term (Φ.extend ℓ) b)
          (fun vs => measured F w (fold P.precision .add (.number 0) (vs.map base)))) b' rs') a rs →
      Rule (.term Φ (.total F ω e b)) a rs

/-- A derivation: every read has one. -/
inductive Derives : Site → Analysis → Prop
  | mk {s a rs} : Rule P σ s a rs → (∀ r ∈ rs, Derives r.site r.analysis) → Derives s a

end Lemma.Meaning
