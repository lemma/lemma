module
public import Specification.Ir.Meaning

/-! The rule of a place.

`Step c M π rs o` says that the rule of the place `π` reads the places `rs`, in order, finds their
outcomes in `M`, and gives the outcome `o`. A rule never evaluates another place: it reads it, so
what an evaluation reads is part of the relation, and an answer (`Answers.lean`) is a sequence of
places each with the outcome its rule gives from the outcomes before it. -/

@[expose] public section

namespace Lemma.Ir

/-- The outcomes of the places that have one. -/
abbrev Memo := Place → Option Outcome

/-! ## Reading places -/

/-- A veto comparison reads only the operand, even for an instance
or a lazy list. Its read stays in the explanation when it recovers. -/
def InspectsVeto (M : Memo) (operand : Place) (reads : List Place) (result : Outcome) : Prop :=
  reads = [operand] ∧ ∃ o, M operand = some o ∧ result = o.inspectVeto

/-- Forcing a thunk: a ready value reads nothing, and an expression is read at its place. -/
inductive Forces (M : Memo) : Thunk → List Place → Outcome → Prop where
  | ready {v : Value} : Forces M (.ready v) [] (.val v)
  | pending {e : Expr} {Φ : Frame} {o : Outcome} (h : M ⟨Φ, e⟩ = some o) :
      Forces M (.pending e Φ) [⟨Φ, e⟩] o

/-- Places read in order up to and including the first that decides, which is a boolean `absorbing`,
or all of them. -/
inductive GetJunction (M : Memo) (absorbing : Bool) :
    List Place → List Place → List Outcome → Prop where
  | nil : GetJunction M absorbing [] [] []
  | hit {π : Place} {ps : List Place} {o : Outcome} (h : M π = some o)
      (hd : o.IsBool absorbing = true) : GetJunction M absorbing (π :: ps) [π] [o]
  | next {π : Place} {ps rs : List Place} {o : Outcome} {os : List Outcome} (h : M π = some o)
      (hd : o.IsBool absorbing = false) (hr : GetJunction M absorbing ps rs os) :
      GetJunction M absorbing (π :: ps) (π :: rs) (o :: os)

/-- The outcomes of places, in order, all of them read. -/
inductive Gets (M : Memo) : List Place → List Outcome → Prop where
  | nil : Gets M [] []
  | cons {π : Place} {ps : List Place} {o : Outcome} {os : List Outcome} (h : M π = some o)
      (hr : Gets M ps os) : Gets M (π :: ps) (o :: os)

/-- The outcomes that `unique` and `index` read: for every element, in order, its instance and the
members of its key, all of them. -/
inductive Keys (c : Ctx) (M : Memo) : List Thunk → List Place → List Outcome → Prop where
  | nil : Keys c M [] [] []
  | cons {t : Thunk} {rest : List Thunk} {j : Instance} {ps rt rr : List Place}
      {oks os : List Outcome} (h : Forces M t rt (.val (.inst j)))
      (hp : keyPlaces c.prog j = some ps) (hk : Gets M ps oks) (hr : Keys c M rest rr os) :
      Keys c M (t :: rest) (rt ++ ps ++ rr) (.val (.inst j) :: (oks ++ os))
  | none {t : Thunk} {rest : List Thunk} {o : Outcome} {rt rr : List Place} {os : List Outcome}
      (h : Forces M t rt o) (hn : o.NoValue) (hr : Keys c M rest rr os) :
      Keys c M (t :: rest) (rt ++ rr) (o :: os)

/-- `choose`: the conditions are read from the last down. The branches are given reversed. -/
inductive Chooses (M : Memo) : Frame → List (Expr × Expr) → Expr → List Place → Outcome → Prop where
  | default {Φ : Frame} {d : Expr} {o : Outcome} (h : M ⟨Φ, d⟩ = some o) :
      Chooses M Φ [] d [⟨Φ, d⟩] o
  | isTrue {Φ : Frame} {cond body : Expr} {rest : List (Expr × Expr)} {d : Expr} {o : Outcome}
      (hc : M ⟨Φ, cond⟩ = some (.val (.bool true))) (hb : M ⟨Φ, body⟩ = some o) :
      Chooses M Φ ((cond, body) :: rest) d [⟨Φ, cond⟩, ⟨Φ, body⟩] o
  | isFalse {Φ : Frame} {cond body : Expr} {rest : List (Expr × Expr)} {d : Expr}
      {rs : List Place} {o : Outcome} (hc : M ⟨Φ, cond⟩ = some (.val (.bool false)))
      (hr : Chooses M Φ rest d rs o) :
      Chooses M Φ ((cond, body) :: rest) d (⟨Φ, cond⟩ :: rs) o
  | other {Φ : Frame} {cond body : Expr} {rest : List (Expr × Expr)} {d : Expr} {o : Outcome}
      (hc : M ⟨Φ, cond⟩ = some o) (hn : o.NoValue) :
      Chooses M Φ ((cond, body) :: rest) d [⟨Φ, cond⟩] o

/-- `find`: the conditions are read in order, from the position `k` of the first element; the first
true one gives the element. -/
inductive Finds (c : Ctx) (M : Memo) (op : Expr) :
    Frame → Expr → Nat → List Thunk → List Place → Outcome → Prop where
  | nil {Φ : Frame} {cond : Expr} {k : Nat} : Finds c M op Φ cond k [] [] (c.raise Φ (.match_ []))
  | isTrue {Φ : Frame} {cond : Expr} {k : Nat} {t : Thunk} {rest : List Thunk}
      {rt : List Place} {o : Outcome} (hc : M ⟨Φ.extend op t k, cond⟩ = some (.val (.bool true)))
      (h : Forces M t rt o) : Finds c M op Φ cond k (t :: rest) (⟨Φ.extend op t k, cond⟩ :: rt) o
  | isFalse {Φ : Frame} {cond : Expr} {k : Nat} {t : Thunk} {rest : List Thunk}
      {rs : List Place} {o : Outcome} (hc : M ⟨Φ.extend op t k, cond⟩ = some (.val (.bool false)))
      (hr : Finds c M op Φ cond (k + 1) rest rs o) :
      Finds c M op Φ cond k (t :: rest) (⟨Φ.extend op t k, cond⟩ :: rs) o
  | other {Φ : Frame} {cond : Expr} {k : Nat} {t : Thunk} {rest : List Thunk} {o : Outcome}
      (hc : M ⟨Φ.extend op t k, cond⟩ = some o) (hn : o.NoValue) :
      Finds c M op Φ cond k (t :: rest) [⟨Φ.extend op t k, cond⟩] o

/-- The instance at a path: the root, an application in an instance at a path, or a row of a
list that a member of such an instance has. The places read to find it. The path of an instance is
the path of the instance it is made in, then the application or the row. -/
inductive InstanceAt (c : Ctx) (M : Memo) : Key → Instance → List Place → Prop where
  | root {q : Key} (hq : q = []) : InstanceAt c M q (.mk c.prog.root [] []) []
  | app {q p : Key} {i j : Instance} {n : Nat} {l : Option Nat} {e : Expr} {rs : List Place}
      (hi : InstanceAt c M p i rs) (he : c.evidence.application i.definition n = some (l, e))
      (h : M ⟨i.frameOf l, e⟩ = some (.val (.inst j))) (hp : j.path = q)
      (hq : q = p ++ [.application n]) :
      InstanceAt c M q j (rs ++ [⟨i.frameOf l, e⟩])
  | row {q p : Key} {i r : Instance} {l k : Nat} {D : Definition} {m : MemberDecl}
      {ts : List Thunk} {t : Thunk} {rs rt : List Place}
      (hi : InstanceAt c M p i rs) (hD : c.prog.definitions[i.definition]? = some D)
      (hmm : D.member l = some m) (hm : M ⟨i.frame l, m.expr⟩ = some (.val (.list ts)))
      (ht : ts[k]? = some t) (h : Forces M t rt (.val (.inst r))) (hp : r.path = q)
      (hq : q = p ++ [.label l, .position (k + 1)]) :
      InstanceAt c M q r (rs ++ [⟨i.frame l, m.expr⟩] ++ rt)

/-- The instances at paths, in order. -/
inductive InstancesAt (c : Ctx) (M : Memo) : List Key → List Instance → List Place → Prop where
  | nil : InstancesAt c M [] [] []
  | cons {p : Key} {rest : List Key} {j : Instance} {js : List Instance} {r rr : List Place}
      (h : InstanceAt c M p j r) (hr : InstancesAt c M rest js rr) :
      InstancesAt c M (p :: rest) (j :: js) (r ++ rr)

/-- What a path gives when a supplied amount names it: the instance, when the request makes
every row on the way; or, when the first row on the way is of a list that the request has no key for
and that is a `given` with no fallback and no argument, the violation that the list is (`present`),
read from its place. -/
inductive PathRead (c : Ctx) (M : Memo) : Key → Outcome → List Place → Prop where
  | inst {q : Key} {i : Instance} {rs : List Place} (h : InstanceAt c M q i rs)
      (hm : c.PathMade q) : PathRead c M q (.val (.inst i)) rs
  | missing {q p : Key} {i : Instance} {rest : Key} {l j : Nat} {D : Definition} {m : MemberDecl}
      {rs : List Place} (hi : InstanceAt c M p i rs) (hm : c.PathMade p)
      (hD : c.prog.definitions[i.definition]? = some D) (hmm : D.member l = some m)
      (hg : m.expr = .given l none) (hb : i.argument l = none)
      (hr : c.req (p ++ [.label l]) = none) (hq : q = p ++ [.label l, .position j] ++ rest)
      (h : M ⟨i.frame l, m.expr⟩ = some (c.raise (i.frame l) .present)) :
      PathRead c M q (c.raise (i.frame l) .present) (rs ++ [⟨i.frame l, m.expr⟩])

/-- The outcomes of paths, in order. -/
inductive PathsRead (c : Ctx) (M : Memo) : List Key → List Outcome → List Place → Prop where
  | nil : PathsRead c M [] [] []
  | cons {p : Key} {rest : List Key} {o : Outcome} {os : List Outcome} {r rr : List Place}
      (h : PathRead c M p o r) (hr : PathsRead c M rest os rr) :
      PathsRead c M (p :: rest) (o :: os) (r ++ rr)

/-- The outcomes of the paths that an amount names, in order: a path that the request makes or may
yet make is read (`PathRead`); a path that no request can make, a row beyond the rows of its list or a
row of a list with a fallback or an argument, is the violation `w` that the amount raises for it, and
reads nothing. Every path that can be read is read, also when another is not one. -/
inductive PathsReadW (c : Ctx) (M : Memo) (w : Outcome) :
    List Key → List Outcome → List Place → Prop where
  | nil : PathsReadW c M w [] [] []
  | read {q : Key} {rest : List Key} {o : Outcome} {os : List Outcome} {r rr : List Place}
      (hok : c.PathMade q ∨ c.PathPending q) (h : PathRead c M q o r)
      (hr : PathsReadW c M w rest os rr) : PathsReadW c M w (q :: rest) (o :: os) (r ++ rr)
  | wrong {q : Key} {rest : List Key} {os : List Outcome} {rr : List Place}
      (hw : ¬ (c.PathMade q ∨ c.PathPending q)) (hr : PathsReadW c M w rest os rr) :
      PathsReadW c M w (q :: rest) (w :: os) rr

mutual

/-- A supplied value is read in the frame `Φ` of the `given`: a value of the wrong shape is
the violation `shape`; a number or a text is itself; an amount is its number times the units it
names; a range reads both ends and orders them; a list reads all its elements; a row count is the
rows. -/
inductive ReadsSup (c : Ctx) (M : Memo) :
    Frame → Instance → Nat → Ty → Ty → ReqVal → List Place → Outcome → Prop where
  | wrong {Φ : Frame} {i : Instance} {l : Nat} {Tm T : Ty} {rv : ReqVal}
      (h : ¬ Shape c i.definition l T rv) : ReadsSup c M Φ i l Tm T rv [] (c.raise Φ (.shape Tm))
  | bool {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {b : Bool} :
      ReadsSup c M Φ i l Tm (.elem .boolean) (.bool b) [] (.val (.bool b))
  | num {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {q : ℚ} (h : Fits q) :
      ReadsSup c M Φ i l Tm (.elem .number) (.num q) [] (.val (.num q))
  | text {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {s : List Nat}
      (h : Shape c i.definition l (.elem .text) (.text s)) :
      ReadsSup c M Φ i l Tm (.elem .text) (.text s) [] (.val (.text s))
  /-- An amount: what each path it names gives, the instance or a violation; then the size of
  each unit in the instances that are one, also when another path is a violation; the
  outcome of all of them is a strict one. -/
  | amount {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {M' : Meas} {n : ℚ}
      {fs : List (Key × Nat × Nat × Int)} {os osS : List Outcome} {rj : List Place} {o : Outcome}
      (hs : Shape c i.definition l (.elem (.measure M')) (.amount n fs))
      (hj : PathsReadW c M (c.raise Φ (.shape Tm)) (fs.map (·.1)) os rj)
      (h : Gets M (sizePlaces (fs.map fun f => (f.2.1, f.2.2.1)) os) osS)
      (ho : strict (os ++ osS) (fun vs => suppliedOut c Φ (fs.map fun f => (f.2.1, f.2.2.1)) n
        (fs.map fun f => f.2.2.2) (c.prog.factorsDim fs) (vs.drop fs.length)) = some o) :
      ReadsSup c M Φ i l Tm (.elem (.measure M')) (.amount n fs)
        (rj ++ sizePlaces (fs.map fun f => (f.2.1, f.2.2.1)) os) o
  | ratio {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {n : ℚ} {u : RatioUnit} {o : Outcome}
      (hs : Shape c i.definition l (.elem (.measure .ratio)) (.ratio n u))
      (ho : (primOut c Φ .mul [.num n, .num u.size]).map (fun r => match r with
          | .val (.num q) => .val (.amt q .ratio) | other => other) = some o) :
      ReadsSup c M Φ i l Tm (.elem (.measure .ratio)) (.ratio n u) [] o
  | range {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {r : RangeOf} {a b : ReqVal}
      {ra rb : List Place} {oa ob o : Outcome}
      (hs : Shape c i.definition l (.elem (.range r)) (.range a b))
      (ha : ReadsSup c M Φ i l Tm (.elem r.elem) a ra oa)
      (hb : ReadsSup c M Φ i l Tm (.elem r.elem) b rb ob)
      (ho : strict [oa, ob] rangeOut = some o) :
      ReadsSup c M Φ i l Tm (.elem (.range r)) (.range a b) (ra ++ rb) o
  | list {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {e : Elem} {items : List ReqVal} {rs : List Place}
      {os : List Outcome} {o : Outcome}
      (hs : Shape c i.definition l (.list e) (.list items))
      (h : ReadsItems c M Φ i l Tm e items rs os)
      (ho : strict os (fun vs => some (.val (.list (vs.map Thunk.ready)))) = some o) :
      ReadsSup c M Φ i l Tm (.list e) (.list items) rs o
  | rowsInst {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {S : Finset Nat} {dd n : Nat}
      (hS : S = {dd}) :
      ReadsSup c M Φ i l Tm (.list (.inst S)) (.rows n) []
        (.val (.list ((List.range n).map fun j =>
          Thunk.ready (.inst (.mk dd (i.path ++ [.label l, .position (j + 1)]) [])))))
  | rowsRow {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {dd n : Nat} :
      ReadsSup c M Φ i l Tm (.list (.row dd)) (.rows n) []
        (.val (.list ((List.range n).map fun j =>
          Thunk.ready (.inst (.mk dd (i.path ++ [.label l, .position (j + 1)]) [])))))

/-- The items of a supplied list, all read in order. -/
inductive ReadsItems (c : Ctx) (M : Memo) :
    Frame → Instance → Nat → Ty → Elem → List ReqVal → List Place → List Outcome → Prop where
  | nil {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {e : Elem} : ReadsItems c M Φ i l Tm e [] [] []
  | cons {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {e : Elem} {x : ReqVal} {rest : List ReqVal}
      {rs rr : List Place} {o : Outcome} {os : List Outcome}
      (h : ReadsSup c M Φ i l Tm (.elem e) x rs o)
      (hr : ReadsItems c M Φ i l Tm e rest rr os) :
      ReadsItems c M Φ i l Tm e (x :: rest) (rs ++ rr) (o :: os)

end

/-- The places of the elements of a list, with a given expression, each in its own frame. -/
def elementPlaces (op : Expr) (Φ : Frame) (ts : List Thunk) (e : Expr) : List Place :=
  ts.mapIdx fun j t => ⟨Φ.extend op t (j + 1), e⟩

/-! ## The rule of a place -/

/-- The rule of a place: the places it reads, in order, and the outcome it gives from their
outcomes in `M`. -/
inductive Step (c : Ctx) (M : Memo) : Place → List Place → Outcome → Prop where
  | boolean {Φ : Frame} {b : Bool} : Step c M ⟨Φ, .boolean b⟩ [] (.val (.bool b))
  | number {Φ : Frame} {q : ℚ} : Step c M ⟨Φ, .number q⟩ [] (.val (.num q))
  | text {Φ : Frame} {s : List Nat} : Step c M ⟨Φ, .text s⟩ [] (.val (.text s))
  | self {Φ : Frame} : Step c M ⟨Φ, .self⟩ [] (.val (.inst Φ.instance))
  /-- A member of the instance of the frame: the outcome of the member's place. -/
  | name {Φ : Frame} {l : Nat} {D : Definition} {m : MemberDecl} {o : Outcome}
      (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
      (h : M ⟨Φ.instance.frame l, m.expr⟩ = some o) :
      Step c M ⟨Φ, .name l⟩ [⟨Φ.instance.frame l, m.expr⟩] o
  /-- A binder: force its thunk. -/
  | binder {Φ : Frame} {k : Nat} {t : Thunk} {rs : List Place} {o : Outcome}
      (ht : Φ.binders[k]? = some t) (h : Forces M t rs o) : Step c M ⟨Φ, .binder k⟩ rs o
  | project {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {j : Instance}
      {D : Definition} {m : MemberDecl} {o : Outcome} (he : M ⟨Φ, e⟩ = some (.val (.inst j)))
      (hD : c.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
      (h : M ⟨j.frame l, m.expr⟩ = some o) :
      Step c M ⟨Φ, .project e l ds ty⟩ [⟨Φ, e⟩, ⟨j.frame l, m.expr⟩] o
  | projectNone {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {o : Outcome}
      (he : M ⟨Φ, e⟩ = some o) (hn : o.NoValue) :
      Step c M ⟨Φ, .project e l ds ty⟩ [⟨Φ, e⟩] o
  /-- An application is an instance at once, in the path of the frame, the application and the
positions of the elements that enclose it; nothing is read. -/
  | apply {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)} :
      Step c M ⟨Φ, .apply f n args⟩ []
        (.val (.inst (.mk f (Φ.instance.path ++ [.application n] ++ Φ.positions.map .position)
          (args.map fun a => (a.1, Thunk.pending a.2 Φ)))))
  /-- The `given` of a member: an argument, a supplied value, a fallback or `present`. -/
  | givenBound {Φ : Frame} {l : Nat} {fb : Option Expr} {t : Thunk} {rt : List Place}
      {o : Outcome} (hb : Φ.instance.argument l = some t) (h : Forces M t rt o) :
      Step c M ⟨Φ, .given l fb⟩ rt o
  | givenSupplied {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition} {m : MemberDecl}
      {rv : ReqVal} {rr : List Place} {o : Outcome} (hb : Φ.instance.argument l = none)
      (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
      (hr : c.req (Φ.instance.path ++ [.label l]) = some rv)
      (h : ReadsSup c M Φ Φ.instance l m.ty m.ty rv rr o) :
      Step c M ⟨Φ, .given l fb⟩ rr o
  | givenFallback {Φ : Frame} {l : Nat} {e : Expr} {o : Outcome}
      (hb : Φ.instance.argument l = none) (hr : c.req (Φ.instance.path ++ [.label l]) = none)
      (h : M ⟨Φ, e⟩ = some o) : Step c M ⟨Φ, .given l (some e)⟩ [⟨Φ, e⟩] o
  | givenPresent {Φ : Frame} {l : Nat}
      (hb : Φ.instance.argument l = none) (hr : c.req (Φ.instance.path ++ [.label l]) = none) :
      Step c M ⟨Φ, .given l none⟩ [] (c.raise Φ .present)
  /-- One unit: its instances, then the sizes in the instances that are values, all of them read. -/
  | unit {Φ : Frame} {fs : List (Expr × Nat × Nat × Int)} {os osS : List Outcome} {o : Outcome}
      (h : Gets M (fs.map fun f => ⟨Φ, f.1⟩) os)
      (hs : Gets M (sizePlaces (fs.map fun f => (f.2.1, f.2.2.1)) os) osS)
      (ho : strict (os ++ osS) (fun vs => unitOut c Φ (fs.map fun f => (f.2.1, f.2.2.1))
        (fs.map fun f => f.2.2.2)
        (c.prog.factorsDim (fs.map fun f => ([], f.2.1, f.2.2.1, f.2.2.2))) (vs.drop fs.length)) =
        some o) :
      Step c M ⟨Φ, .unit fs⟩
        ((fs.map fun f => ⟨Φ, f.1⟩) ++ sizePlaces (fs.map fun f => (f.2.1, f.2.2.1)) os) o
  /-- The size of a unit in the instance of its size frame: the outcome of its row in the table of the
  definition, a size that is not greater than zero being a violation. -/
  | sizeOf {Φ : Frame} {m u : Nat} {D : Definition} {e : Expr} {oe o : Outcome}
      (hΦ : Φ = Φ.instance.sizeFrame) (hD : c.prog.definitions[Φ.instance.definition]? = some D)
      (he : D.size m u = some e) (h : M ⟨Φ, e⟩ = some oe) (ho : sizeOut c Φ m u oe = some o) :
      Step c M ⟨Φ, .sizeOf m u⟩ [⟨Φ, e⟩] o
  | prim {Φ : Frame} {op : Op} {es : List Expr} {os : List Outcome} {o : Outcome}
      (h : Gets M (es.map fun e => ⟨Φ, e⟩) os) (ho : strict os (primOut c Φ op) = some o) :
      Step c M ⟨Φ, .prim op es⟩ (es.map fun e => ⟨Φ, e⟩) o
  | range {Φ : Frame} {lo hi : Expr} {os : List Outcome} {o : Outcome}
      (h : Gets M [⟨Φ, lo⟩, ⟨Φ, hi⟩] os) (ho : strict os rangeOut = some o) :
      Step c M ⟨Φ, .range lo hi⟩ [⟨Φ, lo⟩, ⟨Φ, hi⟩] o
  | lower {Φ : Frame} {e : Expr} {os : List Outcome} {o : Outcome}
      (h : Gets M [⟨Φ, e⟩] os) (ho : strict os (endOut false) = some o) :
      Step c M ⟨Φ, .lower e⟩ [⟨Φ, e⟩] o
  | upper {Φ : Frame} {e : Expr} {os : List Outcome} {o : Outcome}
      (h : Gets M [⟨Φ, e⟩] os) (ho : strict os (endOut true) = some o) :
      Step c M ⟨Φ, .upper e⟩ [⟨Φ, e⟩] o
  | member {Φ : Frame} {x r : Expr} {os : List Outcome} {o : Outcome}
      (h : Gets M [⟨Φ, x⟩, ⟨Φ, r⟩] os) (ho : strict os memberOut = some o) :
      Step c M ⟨Φ, .member x r⟩ [⟨Φ, x⟩, ⟨Φ, r⟩] o
  | and {Φ : Frame} {es : List Expr} {rs : List Place} {os : List Outcome} {o : Outcome}
      (h : GetJunction M false (es.map fun e => ⟨Φ, e⟩) rs os) (ho : junction false os = some o) :
      Step c M ⟨Φ, .and es⟩ rs o
  | or {Φ : Frame} {es : List Expr} {rs : List Place} {os : List Outcome} {o : Outcome}
      (h : GetJunction M true (es.map fun e => ⟨Φ, e⟩) rs os) (ho : junction true os = some o) :
      Step c M ⟨Φ, .or es⟩ rs o
  | choose {Φ : Frame} {d : Expr} {bs : List (Expr × Expr)} {ty : Ty} {rs : List Place}
      {o : Outcome} (h : Chooses M Φ bs.reverse d rs o) :
      Step c M ⟨Φ, .choose d bs ty⟩ rs o
  /-- The program states a goal: its arguments are read as by a strict operator. -/
  | violate {Φ : Frame} {g : Nat} {es : List Expr} {ty : Ty} {os : List Outcome} {o : Outcome}
      (h : Gets M (es.map fun e => ⟨Φ, e⟩) os)
      (ho : strict os (fun vs => some (c.raise Φ (.stated g vs))) = some o) :
      Step c M ⟨Φ, .violate g es ty⟩ (es.map fun e => ⟨Φ, e⟩) o
  | list {Φ : Frame} {es : List Expr} {ty : Elem} :
      Step c M ⟨Φ, .list es ty⟩ [] (.val (.list (es.map fun e => Thunk.pending e Φ)))
  | append {Φ : Frame} {a b : Expr} {os : List Outcome} {o : Outcome}
      (h : Gets M [⟨Φ, a⟩, ⟨Φ, b⟩] os) (ho : strict os appendOut = some o) :
      Step c M ⟨Φ, .append a b⟩ [⟨Φ, a⟩, ⟨Φ, b⟩] o
  | map {Φ : Frame} {l body : Expr} {ts : List Thunk}
      {v : Value} (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some ts) :
      Step c M ⟨Φ, .map l body⟩ [⟨Φ, l⟩]
        (.val (.list (ts.mapIdx fun j t => Thunk.pending body (Φ.extend (.map l body) t (j + 1)))))
  | mapNone {Φ : Frame} {l body : Expr} {o : Outcome} (hl : M ⟨Φ, l⟩ = some o) (hn : o.NoValue) :
      Step c M ⟨Φ, .map l body⟩ [⟨Φ, l⟩] o
  | filter {Φ : Frame} {l cond : Expr} {ts : List Thunk} {os : List Outcome} {o : Outcome}
      {v : Value} (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some ts) (h : Gets M (elementPlaces (.filter l cond) Φ ts cond) os)
      (ho : strict os (fun vs => some (.val (.list (keep ts vs)))) = some o) :
      Step c M ⟨Φ, .filter l cond⟩ (⟨Φ, l⟩ :: elementPlaces (.filter l cond) Φ ts cond) o
  | filterNone {Φ : Frame} {l cond : Expr} {o : Outcome} (hl : M ⟨Φ, l⟩ = some o)
      (hn : o.NoValue) : Step c M ⟨Φ, .filter l cond⟩ [⟨Φ, l⟩] o
  | sort {Φ : Frame} {l key : Expr} {dir : Direction} {ts : List Thunk} {os : List Outcome}
      {o : Outcome} {v : Value} (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some ts) (h : Gets M (elementPlaces (.sort l key dir) Φ ts key) os)
      (ho : strict os (fun vs => some (.val (.list (sortThunks (dir == .desc) ts vs)))) = some o) :
      Step c M ⟨Φ, .sort l key dir⟩ (⟨Φ, l⟩ :: elementPlaces (.sort l key dir) Φ ts key) o
  | sortNone {Φ : Frame} {l key : Expr} {dir : Direction} {o : Outcome} (hl : M ⟨Φ, l⟩ = some o)
      (hn : o.NoValue) : Step c M ⟨Φ, .sort l key dir⟩ [⟨Φ, l⟩] o
  | find {Φ : Frame} {l cond : Expr} {ts : List Thunk} {rs : List Place} {o : Outcome}
      {v : Value} (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some ts) (h : Finds c M (.find l cond) Φ cond 1 ts rs o) :
      Step c M ⟨Φ, .find l cond⟩ (⟨Φ, l⟩ :: rs) o
  | findNone {Φ : Frame} {l cond : Expr} {o : Outcome} (hl : M ⟨Φ, l⟩ = some o) (hn : o.NoValue) :
      Step c M ⟨Φ, .find l cond⟩ [⟨Φ, l⟩] o
  | any {Φ : Frame} {l cond : Expr} {ts : List Thunk} {rs : List Place} {os : List Outcome}
      {o : Outcome} {v : Value} (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some ts)
      (h : GetJunction M true (elementPlaces (.any l cond) Φ ts cond) rs os) (ho : junction true os = some o) :
      Step c M ⟨Φ, .any l cond⟩ (⟨Φ, l⟩ :: rs) o
  | anyNone {Φ : Frame} {l cond : Expr} {o : Outcome} (hl : M ⟨Φ, l⟩ = some o) (hn : o.NoValue) :
      Step c M ⟨Φ, .any l cond⟩ [⟨Φ, l⟩] o
  | all {Φ : Frame} {l cond : Expr} {ts : List Thunk} {rs : List Place} {os : List Outcome}
      {o : Outcome} {v : Value} (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some ts)
      (h : GetJunction M false (elementPlaces (.all l cond) Φ ts cond) rs os) (ho : junction false os = some o) :
      Step c M ⟨Φ, .all l cond⟩ (⟨Φ, l⟩ :: rs) o
  | allNone {Φ : Frame} {l cond : Expr} {o : Outcome} (hl : M ⟨Φ, l⟩ = some o) (hn : o.NoValue) :
      Step c M ⟨Φ, .all l cond⟩ [⟨Φ, l⟩] o
  | sum {Φ : Frame} {l body : Expr} {ty : Elem} {ts : List Thunk} {os : List Outcome}
      {o : Outcome} {v : Value} (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some ts) (h : Gets M (elementPlaces (.sum l body ty) Φ ts body) os)
      (ho : strict os (sumOut c Φ ty) = some o) :
      Step c M ⟨Φ, .sum l body ty⟩ (⟨Φ, l⟩ :: elementPlaces (.sum l body ty) Φ ts body) o
  | sumNone {Φ : Frame} {l body : Expr} {ty : Elem} {o : Outcome} (hl : M ⟨Φ, l⟩ = some o)
      (hn : o.NoValue) : Step c M ⟨Φ, .sum l body ty⟩ [⟨Φ, l⟩] o
  | product {Φ : Frame} {l body : Expr} {ts : List Thunk} {os : List Outcome}
      {o : Outcome} {v : Value} (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some ts) (h : Gets M (elementPlaces (.product l body) Φ ts body) os)
      (ho : strict os (productOut c Φ) = some o) :
      Step c M ⟨Φ, .product l body⟩ (⟨Φ, l⟩ :: elementPlaces (.product l body) Φ ts body) o
  | productNone {Φ : Frame} {l body : Expr} {o : Outcome} (hl : M ⟨Φ, l⟩ = some o)
      (hn : o.NoValue) : Step c M ⟨Φ, .product l body⟩ [⟨Φ, l⟩] o
  | top {Φ : Frame} {l n : Expr} {os : List Outcome} {o : Outcome}
      (h : Gets M [⟨Φ, l⟩, ⟨Φ, n⟩] os) (ho : strict os (topOut c Φ) = some o) :
      Step c M ⟨Φ, .top l n⟩ [⟨Φ, l⟩, ⟨Φ, n⟩] o
  | first {Φ : Frame} {l : Expr} {t : Thunk} {ts : List Thunk} {rt : List Place} {o : Outcome}
      {v : Value} (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some (t :: ts)) (h : Forces M t rt o) :
      Step c M ⟨Φ, .first l⟩ (⟨Φ, l⟩ :: rt) o
  | firstEmpty {Φ : Frame} {l : Expr} {v : Value} (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some []) :
      Step c M ⟨Φ, .first l⟩ [⟨Φ, l⟩] (c.raise Φ .listNotEmpty)
  | firstNone {Φ : Frame} {l : Expr} {o : Outcome} (hl : M ⟨Φ, l⟩ = some o) (hn : o.NoValue) :
      Step c M ⟨Φ, .first l⟩ [⟨Φ, l⟩] o
  | last {Φ : Frame} {l : Expr} {ts : List Thunk} {t : Thunk} {rt : List Place} {o : Outcome}
      {v : Value} (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some ts) (ht : ts.getLast? = some t)
      (h : Forces M t rt o) : Step c M ⟨Φ, .last l⟩ (⟨Φ, l⟩ :: rt) o
  | lastEmpty {Φ : Frame} {l : Expr} {v : Value} (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some []) :
      Step c M ⟨Φ, .last l⟩ [⟨Φ, l⟩] (c.raise Φ .listNotEmpty)
  | lastNone {Φ : Frame} {l : Expr} {o : Outcome} (hl : M ⟨Φ, l⟩ = some o) (hn : o.NoValue) :
      Step c M ⟨Φ, .last l⟩ [⟨Φ, l⟩] o
  | unique {Φ : Frame} {l : Expr} {ts : List Thunk} {rs : List Place} {os : List Outcome}
      {o : Outcome} {v : Value} (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some ts) (h : Keys c M ts rs os)
      (ho : strict os (keyedOut c Φ false) = some o) :
      Step c M ⟨Φ, .unique l⟩ (⟨Φ, l⟩ :: rs) o
  | uniqueNone {Φ : Frame} {l : Expr} {o : Outcome} (hl : M ⟨Φ, l⟩ = some o) (hn : o.NoValue) :
      Step c M ⟨Φ, .unique l⟩ [⟨Φ, l⟩] o
  | index {Φ : Frame} {l : Expr} {ts : List Thunk} {rs : List Place} {os : List Outcome}
      {o : Outcome} {v : Value} (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some ts) (h : Keys c M ts rs os)
      (ho : strict os (keyedOut c Φ true) = some o) :
      Step c M ⟨Φ, .index l⟩ (⟨Φ, l⟩ :: rs) o
  | indexNone {Φ : Frame} {l : Expr} {o : Outcome} (hl : M ⟨Φ, l⟩ = some o) (hn : o.NoValue) :
      Step c M ⟨Φ, .index l⟩ [⟨Φ, l⟩] o
  | lookup {Φ : Frame} {t : Expr} {ks : List Expr} {os : List Outcome} {o : Outcome}
      (h : Gets M ((⟨Φ, t⟩ : Place) :: ks.map fun e => ⟨Φ, e⟩) os)
      (ho : strict os (lookupOut c Φ) = some o) :
      Step c M ⟨Φ, .lookup t ks⟩ ((⟨Φ, t⟩ : Place) :: ks.map fun e => ⟨Φ, e⟩) o

  | isVeto {Φ : Frame} {e : Expr} {o : Outcome} (h : M ⟨Φ, e⟩ = some o) :
      Step c M ⟨Φ, .isVeto e⟩ [⟨Φ, e⟩] o.inspectVeto

end Lemma.Ir
