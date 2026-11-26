module
public import Specification.Meaning

/-! What an evaluation reads (`CORE.md` 7.1, 10), in mathematics of its own.

A site is an occurrence: a term in a frame, or what gives a parameter its value. The rule of a site
says what it reads, in order, and what its outcome is of the outcomes of those. A derivation is a tree
of rules. -/

@[expose] public section

namespace Lemma.Meaning

/-! ## Outcomes (3.2) -/

def Outcome.IsVeto (o : Outcome) : Prop := ∃ m, o = .veto m

/-- If it is a value, that is a boolean. -/
def Outcome.Boolean (o : Outcome) : Prop := ∀ v, o = .value v → ∃ b, v = .boolean b

/-- 7.7: whether an outcome is a veto, where there is one. -/
def probe : Outcome → Outcome
  | .value _ => .value (.boolean false)
  | .veto _ => .value (.boolean true)
  | .waits N => .waits N

/-! ## Sites and reads (7.1, 10.1) -/

/-- An occurrence: a term in a frame, the place of a parameter of an instance, or that of its request
value. -/
inductive Site where
  | term (Φ : Frame) (t : Term)
  | parameter (i : Instance) (x : Nat)
  | given (i : Instance) (x : Nat)

/-- What a site reads: a site, with its outcome. -/
structure Read where
  site : Site
  outcome : Outcome

/-- What a walk over sites reads: up to and including the first that stops it. -/
inductive Walk (stops : Outcome → Prop) : List Site → List Read → Prop
  | done : Walk stops [] []
  | stop {s ss o} : stops o → Walk stops (s :: ss) [⟨s, o⟩]
  | go {s ss o rs} : ¬ stops o → Walk stops ss rs → Walk stops (s :: ss) (⟨s, o⟩ :: rs)

/-- The outcomes of reads. -/
def outcomes (rs : List Read) : List Outcome := rs.map (·.outcome)

/-- 7.4: a strict operator over sites, up to the first veto. -/
inductive Strictly (ss : List Site) (f : List Value → Option Outcome) : Outcome → List Read → Prop
  | mk {rs o} : Walk Outcome.IsVeto ss rs → Strict f (outcomes rs) o → Strictly ss f o rs

/-- 7.5: `and` or `or` over sites, up to the first value that absorbs. -/
inductive Joined (β : Bool) (ss : List Site) : Outcome → List Read → Prop
  | mk {rs o} : Walk (· = .value (.boolean β)) ss rs → (∀ r ∈ rs, r.outcome.Boolean) →
      Junction β (outcomes rs) o → Joined β ss o rs

/-- A site that is read first, and what depends on its value. Without one, its outcome. -/
inductive Headed (s : Site) (rest : Value → Outcome → List Read → Prop) : Outcome → List Read → Prop
  | value {v o rs} : rest v o rs → Headed s rest o (⟨s, .value v⟩ :: rs)
  | without {o} : o.NoValue → Headed s rest o [⟨s, o⟩]

/-- 7.6: conditions with what they select, from the last, and what there is otherwise. -/
inductive Chosen (last : Outcome → List Read → Prop) : List (Site × Site) → Outcome → List Read → Prop
  | last {o rs} : last o rs → Chosen last [] o rs
  | yes {c b cs o} : Chosen last ((c, b) :: cs) o [⟨c, .value (.boolean true)⟩, ⟨b, o⟩]
  | no {c b cs o rs} : Chosen last cs o rs →
      Chosen last ((c, b) :: cs) o (⟨c, .value (.boolean false)⟩ :: rs)
  | stops {c b cs o} : o.NoValue → Chosen last ((c, b) :: cs) o [⟨c, o⟩]

/-- A site that is read. -/
inductive Follows (s : Site) : Outcome → List Read → Prop
  | mk {o} : Follows s o [⟨s, o⟩]

/-- 7.1: a thunk that is forced. -/
inductive Forced : Thunk → Outcome → List Read → Prop
  | ready {v} : Forced (.ready v) (.value v) []
  | term {Φ t o} : Forced (.term Φ t) o [⟨.term Φ t, o⟩]

/-! ## The rules (7, 10.3) -/

variable (P : Program) (σ : Request)

/-- 7.9: the site of the field of an instance with a label: a parameter, or the body of a result. -/
def Program.fieldSite (i : Instance) (label : Nat) : Option Site := do
  let D ← P.definitionOf i
  match D.parameters.findIdx? (·.label = label) with
  | some x => some (.parameter i x)
  | none => (D.results.find? (·.label = label)).map fun q => .term i.frame q.body

/-- 7.4: thunks that a strict operator forces, up to the first veto: their outcomes, and what is
read. -/
inductive ForcedAll : List Thunk → List Outcome → List Read → Prop
  | done : ForcedAll [] [] []
  | stop {ℓ ℓs m rs} : Forced ℓ (.veto m) rs → ForcedAll (ℓ :: ℓs) [.veto m] rs
  | go {ℓ ℓs o os rs rs'} : ¬ o.IsVeto → Forced ℓ o rs → ForcedAll ℓs os rs' →
      ForcedAll (ℓ :: ℓs) (o :: os) (rs ++ rs')

/-- 7.11, 10.3: what depends on the scales of units of a family for owners: the owners of the sizing
families of the units are read, and then the scale terms of the dynamic units in their
expansions. -/
inductive Sized (F : Nat) (W : List (Nat × Thunk)) (us : List Nat)
    (f : (Nat → Except Cause ℚ) → Option Outcome) : Outcome → List Read → Prop
  | unowned {ℓs os o rs} : (P.sizing F us).mapM (ownerOf W) = some ℓs → ForcedAll ℓs os rs →
      Strict (fun _ => none) os o → Sized F W us f o rs
  | scales {ℓs ws ts o rs rs'} : (P.sizing F us).mapM (ownerOf W) = some ℓs →
      ForcedAll ℓs (ws.map fun w => .value (.instance w)) rs →
      P.scaleTerms (P.dynamics F us) (instanceFor (P.sizing F us) ws) = some ts →
      Strictly (ts.map fun x => .term x.1 x.2) (fun vs => f (P.scale F (P.dynamics F us) vs))
        o rs' →
      Sized F W us f o (rs ++ rs')

/-- 7.8: what gives a parameter its outcome before its predicates, and the outcome of a predicate that
refuses it. -/
inductive Gives' (i : Instance) (x : Nat) (p : Parameter) :
    (Nat → Outcome) → Outcome → List Read → Prop
  | argument {Φ t o} : i.argument x = some (Φ, t) → Gives' i x p ofProgram o [⟨.term Φ t, o⟩]
  | request {o g} : i.argument x = none → σ (i.path ++ [.label p.label]) = some g →
      Gives' i x p (ofData (i.path ++ [.label p.label])) o [⟨.given i x, o⟩]
  | default {t o} : i.argument x = none → σ (i.path ++ [.label p.label]) = none →
      p.default = some t → Gives' i x p ofProgram o [⟨.term i.frame t, o⟩]
  | nothing {o} : i.argument x = none → σ (i.path ++ [.label p.label]) = none →
      p.default = none → Gives' i x p ofProgram o [⟨.given i x, o⟩]

/-- 7.8, 10.3: the place of a request value. -/
inductive Provides (i : Instance) (p : Parameter) : Outcome → List Read → Prop
  | plain {g o} : σ (i.path ++ [.label p.label]) = some g → p.measure = none → g.units = [] →
      givenOut σ.instant.offset 0 [] (fun _ => .ok 0) g = some o → Provides i p o []
  | measures {g F ω o rs} : σ (i.path ++ [.label p.label]) = some g → g.Items →
      p.measure = some (F, ω) →
      Sized P F (i.frame.named ω) g.units
        (fun scale => givenOut σ.instant.offset F (i.frame.named ω) scale g) o rs →
      Provides i p o rs
  | rows {n d} : σ (i.path ++ [.label p.label]) = some (.rows n) → p.rows = some d →
      p.measure = none → Provides i p (.value (.list (i.rows p.label d n))) []
  | invalid : σ (i.path ++ [.label p.label]) = some .invalid →
      Provides i p (.waits {(i.path ++ [.label p.label], .shape)}) []
  | noElements : σ (i.path ++ [.label p.label]) = none → p.list = true →
      Provides i p (.value (.list [])) []
  | nothing : σ (i.path ++ [.label p.label]) = none → p.list = false →
      Provides i p (.waits {(i.path ++ [.label p.label], .missing)}) []

/-- 7.8: the checks of a value by predicates, up to the first that is a veto, and the conditions that
are read for them. -/
inductive Checked (i : Instance) (refusal : Nat → Outcome) (v : Value) :
    List Predicate → List Outcome → List Read → Prop
  | done : Checked i refusal v [] [] []
  | stop {c cs o} : (check refusal c.message o).IsVeto →
      Checked i refusal v (c :: cs) [check refusal c.message o]
        [⟨.term (.mk i [.ready v]) c.condition, o⟩]
  | go {c cs o os rs} : ¬ (check refusal c.message o).IsVeto → Checked i refusal v cs os rs →
      Checked i refusal v (c :: cs) (check refusal c.message o :: os)
        (⟨.term (.mk i [.ready v]) c.condition, o⟩ :: rs)

/-- 7.8, 10.3: predicates of a value. -/
inductive Refined (i : Instance) (refusal : Nat → Outcome) (cs : List Predicate) (v : Value) :
    Outcome → List Read → Prop
  | mk {os o rs} : Checked i refusal v cs os rs → Strict (fun _ => some (.value v)) os o →
      Refined i refusal cs v o rs

/-- 7.10, 10.3: a list operator over the elements of its list. -/
inductive Each' (Φ : Frame) (b : Term) (ls : List Thunk) : ListOperator → Outcome → List Read → Prop
  | map : Each' Φ b ls .map (.value (.list (ls.map fun ℓ => .term (Φ.extend ℓ) b))) []
  | collect {op o rs} : op = .filter ∨ (∃ d, op = .sort d) ∨ (∃ k, op = .sum k) ∨
        (∃ k, op = .product k) ∨ op = .unique ∨ op = .index →
      Strictly (ls.map fun ℓ => .term (Φ.extend ℓ) b) (collect P.precision op ls) o rs →
      Each' Φ b ls op o rs
  | find {o rs} :
      Chosen (fun o rs => o = .veto .noMatch ∧ rs = [])
        (ls.map fun ℓ => (.term (Φ.extend ℓ) b, .term (Φ.extend ℓ) (.binder Φ.bound.length))) o rs →
      Each' Φ b ls .find o rs
  | quantifier {β o rs} : Joined β (ls.map fun ℓ => .term (Φ.extend ℓ) b) o rs →
      Each' Φ b ls (.junction β) o rs

/-- The rule of a site: its outcome, and what it reads. -/
inductive Rule : Site → Outcome → List Read → Prop
  | boolean {Φ b} : Rule (.term Φ (.boolean b)) (.value (.boolean b)) []
  | number {Φ q} : Rule (.term Φ (.number q)) (.value (.number q)) []
  | ratio {Φ q} : Rule (.term Φ (.ratio q)) (.value (.ratio q)) []
  | text {Φ s} : Rule (.term Φ (.text s)) (.value (.text s)) []
  | date {Φ d written} : Rule (.term Φ (.date d written))
      (.value (.date (d.placed written σ.instant.offset))) []
  | time {Φ t written} : Rule (.term Φ (.time t written))
      (.value (.time (t.placed written σ.instant.offset))) []
  | instant {Φ} : Rule (.term Φ .instant) (.value (.date σ.instant)) []
  | self {Φ i} : Φ.inst = some i → Rule (.term Φ .self) (.value (.instance i)) []
  | apply {Φ f n arguments providers} : Rule (.term Φ (.apply f n arguments providers))
      (.value (.instance (.applied Φ f n arguments providers))) []
  | list {Φ es} : Rule (.term Φ (.list es)) (.value (.list (es.map fun e => .term Φ e))) []
  | veto {Φ m} : Rule (.term Φ (.veto m)) (.veto (.program m)) []
  | binder {Φ k ℓ o rs} : Φ.bound[k]? = some ℓ → Forced ℓ o rs → Rule (.term Φ (.binder k)) o rs
  | read {Φ i x o} : Φ.inst = some i → Rule (.term Φ (.parameter x)) o [⟨.parameter i x, o⟩]
  | result {Φ i D r q o} : Φ.inst = some i → P.definitionOf i = some D → D.results[r]? = some q →
      Rule (.term Φ (.result r)) o [⟨.term i.frame q.body, o⟩]
  | implicit {Φ Φ' g t o} : Φ.binding P g = some (Φ', t) →
      Rule (.term Φ (.implicit g)) o [⟨.term Φ' t, o⟩]
  | rootBinding {Φ g t o} : Φ.binding P g = none → P.implicits[g]? = some t →
      Rule (.term Φ (.implicit g)) o [⟨.term .root t, o⟩]
  | parameter {i D x p refusal o rs} : P.definitionOf i = some D → D.parameters[x]? = some p →
      Gives' σ i x p refusal o rs → (o.NoValue ∨ p.predicates = []) → Rule (.parameter i x) o rs
  | refined {i D x p refusal v o rs rs'} : P.definitionOf i = some D → D.parameters[x]? = some p →
      Gives' σ i x p refusal (.value v) rs → p.predicates ≠ [] →
      Refined i refusal p.predicates v o rs' → Rule (.parameter i x) o (rs ++ rs')
  | given {i D x p o rs} : P.definitionOf i = some D → D.parameters[x]? = some p →
      Provides P σ i p o rs → Rule (.given i x) o rs
  | project {Φ e label o rs} : Headed (.term Φ e) (fun v o' rs' => ∃ i s, v = .instance i ∧
        P.fieldSite i label = some s ∧ rs' = [⟨s, o'⟩]) o rs →
      Rule (.term Φ (.project e label)) o rs
  | primitive {Φ op es o rs} : Strictly (es.map fun e => .term Φ e) (applied P.precision op) o rs →
      Rule (.term Φ (.primitive op es)) o rs
  | junction {Φ β es o rs} : Joined β (es.map fun e => .term Φ e) o rs →
      Rule (.term Φ (.junction β es)) o rs
  | choose {Φ d bs o rs} : Chosen (Follows (.term Φ d))
        (bs.map fun b => (.term Φ b.1, .term Φ b.2)).reverse o rs →
      Rule (.term Φ (.choose d bs)) o rs
  | probe {Φ e o} : Rule (.term Φ (.isVeto e)) (probe o) [⟨.term Φ e, o⟩]
  | each {Φ op e b o rs} : Headed (.term Φ e) (fun v o' rs' => ∃ ls, v = .list ls ∧
        Each' P Φ b ls op o' rs') o rs → Rule (.term Φ (.each op e b)) o rs
  | end {Φ last e o rs} : Headed (.term Φ e) (fun v o' rs' => ∃ ls, v = .list ls ∧
        match (if last then ls.getLast? else ls.head?) with
        | some ℓ => Forced ℓ o' rs'
        | none => o' = .veto .listEmpty ∧ rs' = []) o rs →
      Rule (.term Φ (.end last e)) o rs
  | quantity {Φ n F u ω o rs} : Sized P F (Φ.named ω) [u]
        (fun scale => some (onScale (scale u) (inUnit (.family F) (Φ.named ω) n))) o rs →
      Rule (.term Φ (.quantity n F u ω)) o rs
  | magnitude {Φ e F u o rs} : Headed (.term Φ e) (fun v o' rs' => ∃ q X W, v = .measure q X W ∧
        Sized P F W [u] (fun scale => some (onScale (scale u) (magnitudeIn q))) o' rs') o rs →
      Rule (.term Φ (.magnitude e F u)) o rs
  | measured {Φ op es X η o rs} :
      Strictly (es.map fun e => .term Φ e) (wrapped P.precision Φ op X η) o rs →
      Rule (.term Φ (.measured op es X η)) o rs
  | total {Φ F η e b o rs} : Headed (.term Φ e) (fun v o' rs' => ∃ ls, v = .list ls ∧
        Strictly (ls.map fun ℓ => .term (Φ.extend ℓ) b) (summed P.precision Φ F η) o' rs') o rs →
      Rule (.term Φ (.total F η e b)) o rs

/-- A derivation: every read has one. -/
inductive Derives : Site → Outcome → Prop
  | mk {s o rs} : Rule P σ s o rs → (∀ r ∈ rs, Derives r.site r.outcome) → Derives s o

end Lemma.Meaning
