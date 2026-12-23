module
public import Specification.Ir.QueryMeasure

/-! What a place may yet be: the outcomes a place may have and the places
its rule may read, in a world of requests, over abstract places.

A list that may still change has one unknown element: the binder of its body is bound to the list
itself at position `0`, an element at an unknown position, and the rows that a request may yet give
it are one row at position `0`. Every position of a request, a row or a list element, is at least 1
(`Site.row`, `InstanceAt.row`, `elementPlaces`, `Step.map`, `Finds`), so `0` is free to stand for
every position. A list that may have no `present` source keeps its elements, each at its own
position, so that a place whose answer has no `present` source keeps the outcome that evaluation
gives it. Whether a place may have a `present` source is a fact of the world alone
(`MayBePresent`), not of the answers of the requests in it.

Every place is followed on its own: what two places may be is not related, so two conditions on the
unknown element are unrelated, and an unknown element may be anything that an element may be.

Two rules keep the world small. A list operator whose list may still change (`World.Changes`)
reads its body only at the unknown element and may be `present` or any rigid value
(`MayOut.changing`); the places that may change are those that may have a `present` source in the
world in which they change (`chOf`, `chOfA`). And the elements of a list pass only along the reads whose
value the rule puts in its own value: by the read itself (`Place.Flows`), or, for a projection, a
pick and a fallback, by how the rule takes it (`ElemFrom.member`, `ElemFrom.picked`,
`ElemFrom.head`, `ElemFrom.tail`, `ElemFrom.found`, `ElemFrom.fallback`), never by a read that only
happens to be at the same place. One element stands for every element of a list that may change, and
one instance of a definition for every row of it that a request may yet give (`rowPath`), whatever
list the row is of and however deep that list nests. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- The key of the member that a `given` in the frame `Φ` reads: the path of the instance, then the
label. -/
def Frame.keyOf (Φ : Frame) (l : Nat) : Key := Φ.instance.path ++ [.label l]

/-- A request `c'` extends `c` (`Extends`) and is one that a plan may accept: every key it gives is
the key of a member that a request can supply (`Ctx.Intake`). -/
def Widens (c c' : Ctx) : Prop :=
  Extends c c' ∧ ∀ k, c'.req k ≠ none → c'.evidence.KeyOf c'.prog k

/-! ## Keys with unknown positions -/

/-- A part of a key matches a part of a key of a request: the position `0` matches every position of
at least 1, and every other part matches itself. -/
def Segment.Matches : Segment → Segment → Prop
  | .position 0, s => ∃ j, s = .position j ∧ 1 ≤ j
  | s, s' => s = s'

/-- A key matches a key of a request: part by part. A key without the position `0` matches itself
and no other. -/
def Key.Matches (κ k : Key) : Prop := List.Forall₂ Segment.Matches κ k

/-- A binder bound to the unknown element of a list: at the position `0`. -/
def Place.IsElement (π : Place) : Prop :=
  ∃ k, π.expr = .binder k ∧ π.frame.positions[k]? = some 0

/-- The list that an expression picks an element of: `first`, `last` and `find` of their list,
`lookup` of its table. -/
def Expr.picksFrom? : Expr → Option Expr
  | .first l => some l
  | .last l => some l
  | .find l _ => some l
  | .lookup t _ => some t
  | _ => none

/-! ## What a rule puts in its value -/

/-- The places read by the rule of `π` whose value the rule puts in its own value, by the family of
the rule and the place read, so the elements of their lists are elements of the lists of `π`
(`ElemFrom.pass`):

- `name`: the member it reads; `binder`: the thunk it is bound to, or an element of its list;
- `given`: the thunk of the argument that binds it, the only place it reads when an argument binds
  it;
- `choose`: its default and its ways, never a condition;
- `append`: both operands; `filter`, `sort`, `top`: the list, whose elements they keep;
- `index`: the list, whose elements are the rows of its table;
- `product`: its body, the product of one element being that element;
- `range`, `lower`, `upper`: their operands, which a range holds.

A projection and a pick (`first`, `last`, `find`, `lookup`) put in their value what they read
through a value they read: the member of an instance that the operand may be, an element of a list
that the list may have. That member or element is told by how it is read, not by its place, as a
place at the position `0` stands for many places and may be the operand or the list too; so they
pass on elements by `ElemFrom.member`, `ElemFrom.picked`, `ElemFrom.head`, `ElemFrom.tail` and
`ElemFrom.found`, not here.

A `given` that no argument binds puts its fallback in its value only when the request does not
supply its key; what a supplied value reads (the places of units and of rows) may be the place of the
fallback too. So it passes on the elements of its fallback by `ElemFrom.fallback`, not here.

Every other rule makes its lists itself (`list`, `map`, through `ElemFrom.list` and `ElemFrom.map`)
or has no list in its value. -/
def Place.Flows (π ρ : Place) : Prop :=
  match π.expr with
  | .name _ => True
  | .binder _ => True
  | .given l _ => ∃ e Ψ, π.frame.instance.argument l = some (.pending e Ψ) ∧ ρ = ⟨Ψ, e⟩
  | .choose d bs _ => ρ.frame = π.frame ∧ (ρ.expr = d ∨ ρ.expr ∈ bs.map (·.2))
  | .append a b => ρ = ⟨π.frame, a⟩ ∨ ρ = ⟨π.frame, b⟩
  | .filter l _ => ρ = ⟨π.frame, l⟩
  | .sort l _ _ => ρ = ⟨π.frame, l⟩
  | .top l _ => ρ = ⟨π.frame, l⟩
  | .index l => ρ = ⟨π.frame, l⟩
  | .product _ b => ρ.expr = b ∧ ∃ t j, ρ.frame = π.frame.extend π.expr t j
  | .range lo hi => ρ = ⟨π.frame, lo⟩ ∨ ρ = ⟨π.frame, hi⟩
  | .lower e => ρ = ⟨π.frame, e⟩
  | .upper e => ρ = ⟨π.frame, e⟩
  | _ => False

/-! ## Rows of a path -/

/-- The kind of a part of a key: a label, an application, or a position. -/
def Segment.kind : Segment → Nat
  | .label _ => 0
  | .application _ => 1
  | .position _ => 2

/-- The rows in a list of kinds of parts, last part first: a position right after a label. -/
def Key.rowsRev : List Nat → Nat
  | 2 :: 0 :: rest => Key.rowsRev rest + 1
  | _ :: rest => Key.rowsRev rest
  | [] => 0

/-- The number of rows that a path passes through: its positions right after a label (`Site.row`,
`Ctx.Intake`). The position of an element after an application is no row. -/
def Key.rows (k : Key) : Nat := Key.rowsRev (k.reverse.map Segment.kind)

/-- An instance of the definition `d` at the path `p` is at the site of its path: every path of a
site that `p` stands for (`Key.Matches`) has the definition `d`. The path of the rows that a request
may yet give (`rowPath`) stands for the path of no site. -/
def Evidence.AtSite (ev : Evidence) (d : Nat) (p : Key) : Prop :=
  ∀ p', Key.Matches p p' → ∀ d', ev.site p' = some d' → d' = d

/-! ## Worlds -/

/-- The most rows that the path of a key of a request passes through. A request has finitely many
keys (`Ctx.Intake`), so this is a number of the request: no limit on it. -/
noncomputable def Ctx.rowDepth (c : Ctx) : Nat := sSup {n | ∃ k, c.req k ≠ none ∧ n = Key.rows k}

/-- A world of requests: the request whose rules are followed, the members that a request of the
world may yet supply, and the places whose lists may still change. A list operator whose list may
change (`Changes`) reads its body only at the unknown element (`MayOut.changing`, `MayRead'.listOf`,
`AStep.step`). -/
structure World where
  ctx : Ctx
  /-- A request of the world may yet supply the member `l` of the instance of the frame. -/
  Supplies : Frame → Nat → Prop
  /-- The instance that stands for the rows that a request may yet give (`rowPath`) is an instance
  of the world: a request of the world may give rows, at an instance at the site of its path, that
  the request of the world does not make. -/
  Rows : Prop
  Changes : Place → Prop
  /-- The rows that the path of a good instance may pass through besides those that the request of
  the world makes (`World.rowDepth`). -/
  more : Nat

/-- The most rows on the path of a good instance: one more than those of the keys of the request of the
world, as a row is below the key of its list, and `World.more`. -/
noncomputable def World.rowDepth (w : World) : Nat := w.ctx.rowDepth + 1 + w.more

/-- The requests that widen `c`, with the places `Ch` whose lists may change: the rules of `c`, and
the members whose key matches the key of a member with a `given` and no fallback, at a site, that
no application binds and that `c` does not supply. A list that a request can supply has a fallback
(`ListsNeverMissing`), so no request of this world gives a row that `c` does not make at an instance
at the site of its path (`World.Rows`, `GoodI`).
`Ctx.widening` is this world with the places that may change in it (`chOf`). -/
noncomputable def Ctx.wideningCh (c : Ctx) (Ch : Place → Prop) : World where
  ctx := c
  Supplies Φ l := ∃ k, Key.Matches (Φ.keyOf l) k ∧
    c.req k = none ∧ c.evidence.KeyOfNoFallback c.prog k ∧ c.evidence.KeyOf c.prog k
  Rows := False
  Changes := Ch
  more := 0

/-- The requests that a plan of the program of `c` may accept, with the places `Ch` whose lists may
change: the rules of the request that supplies nothing, and every member with a `given` that a
request can supply and that no argument binds, also of an instance that stands for the rows that a
request may yet give (`rowPath`). `Ctx.accepting` is this world with the places that may change in
it (`chOfA`). -/
noncomputable def Ctx.acceptingCh (c : Ctx) (Ch : Place → Prop) : World where
  ctx := { c with req := fun _ => none }
  Supplies Φ l := Φ.instance.argument l = none ∧
    ∃ D m, c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
      m.expr.IsGiven ∧ m.ty.Suppliable
  Rows := True
  Changes := Ch
  more := 0

/-- The world `w` with the places `Ch` whose lists may change. -/
def World.withChanges (w : World) (Ch : Place → Prop) : World := { w with Changes := Ch }

/-- The world `w` whose good instances may be at paths of `n` more rows (`World.more`). -/
def World.deeper (w : World) (n : Nat) : World := { w with more := n }

/-! ## Supplied values -/

/-- A request value names a unit: a factor of an amount, also in a range or a list. -/
inductive ReqVal.Names : ReqVal → (Key × Nat × Nat × Int) → Prop where
  | amount {n : ℚ} {fs : List (Key × Nat × Nat × Int)} {f : Key × Nat × Nat × Int} (hf : f ∈ fs) :
      ReqVal.Names (.amount n fs) f
  | rangeLo {a b : ReqVal} {f : Key × Nat × Nat × Int} (h : ReqVal.Names a f) :
      ReqVal.Names (.range a b) f
  | rangeHi {a b : ReqVal} {f : Key × Nat × Nat × Int} (h : ReqVal.Names b f) :
      ReqVal.Names (.range a b) f
  | item {items : List ReqVal} {x : ReqVal} {f : Key × Nat × Nat × Int} (hx : x ∈ items)
      (h : ReqVal.Names x f) : ReqVal.Names (.list items) f

/-- What the `given` of the member `l` of the instance of `Φ`, of type `T`, reads may still change in
the world: a request may yet supply it, or the request supplies a value of the shape of `T` that
names a unit at a path through a row that the request does not make (`Ctx.PathPending`). -/
def World.Unsettled (w : World) (Φ : Frame) (l : Nat) (T : Ty) : Prop :=
  w.Supplies Φ l ∨
    ∃ rv f, w.ctx.req (Φ.keyOf l) = some rv ∧ Shape w.ctx Φ.instance.definition l T rv ∧
      rv.Names f ∧ w.ctx.PathPending f.1

/-- Reading a unit along a path reads the list of the member `l` of the instance `i` that it reaches,
in a request of the world, as `PathRead` does, for the instance itself (its own key
`i.path ++ [.label l]`): no argument binds it, and the request gives its rows (`Ctx.PathMade`,
`PathRead.inst`) or its `given` has no fallback, so that a request may not give its rows
(`PathRead.missing`). A list that an argument binds, or with a fallback that the request gives no
rows of at that very key, is not read (`PathsReadW.wrong`); a key with the position `0` is no key of
the request, so a row at the position `0` reads only lists with no fallback. A list read is thus a
`given` that reads neither a fallback nor an argument. A request gives rows only of a key of a
member that no application seals (`KeyOf`), and an instance on a path that it makes has no argument
for such a member, so for an accepted request the argument condition is the concrete rule. -/
def World.RowsRead (w : World) (i : Instance) (l : Nat) (m : MemberDecl) : Prop :=
  i.argument l = none ∧
    ((∃ n, w.ctx.req (i.path ++ [.label l]) = some (.rows n)) ∨ m.expr = .given l none)

/-- The path of the rows that a request may yet give: the position `0` alone, which is the path of
no instance that a request makes, as a position of a request is at least 1 and follows a label. One
instance for each definition stands for all the rows of it that a request may yet give. -/
def rowPath : Key := [.position 0]

/-- All well-sited rows share the finite representative, as do all rows in the accepting
world. The unrestricted shrinking relation also covers frames at the wrong site. In that case
there is no new input for an inherited argument, so retain its owner at the unknown position. -/
noncomputable def World.possibleRow (w : World) (i : Instance) (l d : Nat) : Instance := by
  classical
  exact if w.Rows ∨ w.ctx.evidence.AtSite i.definition i.path then .mk d rowPath []
    else w.ctx.prog.rowInstance i l d 0

theorem World.possibleRow_eq {w : World} {i : Instance} {l d : Nat}
    (h : w.Rows ∨ w.ctx.evidence.AtSite i.definition i.path) :
    w.possibleRow i l d = .mk d rowPath [] := by
  simp [World.possibleRow, h]

/-- Outcomes of a `given` of type `T` whose value may still change, besides those of its rule: the
violation `shape`; and, for a list of rows, the list of the instance that stands for the rows that a
request may yet give (`rowPath`). A value that a request may yet supply is not one of them: the
place may have any violation and any rigid value (`MayOut.opened`), and a list operator reads its
list at the unknown element (`MayRead'.body`). -/
inductive Supplied (w : World) (Φ : Frame) (l : Nat) (T : Ty) : Outcome → Prop where
  | shape : Supplied w Φ l T (w.ctx.raise Φ (.shape T))
  | rows {dd : Nat} (hT : T = .list (.inst {dd}) ∨ T = .list (.row dd)) :
      Supplied w Φ l T (.val (.list [.ready (.inst (w.possibleRow Φ.instance l dd))]))

/-- The places that forcing a thunk reads: none for a ready value, its place for an expression. -/
def Thunk.reads : Thunk → List Place
  | .ready _ => []
  | .pending e Φ => [⟨Φ, e⟩]

/-- A value that relates only to itself: a value that a primitive reads (`view`), or a range of such
values; a flat value, with no list, instance or table anywhere inside it. Two places that the
position `0` makes one may only be told apart by such a value, and it is the only value that a place
may have out of nothing (`MayOut.free`, `split`, `opened`, `unknown`, `pickFree`): a value out of
nothing that held a list, an instance or a table would hold any thunk, and every place would be
reached. -/
inductive Value.Rigid : Value → Prop where
  | scalar {v : Value} (h : view v ≠ none) : Value.Rigid v
  | range {a b : Value} (ha : Value.Rigid a) (hb : Value.Rigid b) : Value.Rigid (.range a b)

/-- Two outcomes of one place are apart: they differ, and one of them is a rigid value. -/
def Outcome.Apart (o₁ o₂ : Outcome) : Prop :=
  o₁ ≠ o₂ ∧ ((∃ v, o₁ = .val v ∧ v.Rigid) ∨ ∃ v, o₂ = .val v ∧ v.Rigid)

/-! ## What a place may yet be -/

mutual

/-- The rule of a place in a world: the places it reads, in order, and the outcome it gives from their
outcomes in `M`.

- `step`: the rule of the place (`Step`) for the request of the world, but at an unknown element,
  and at a list operator whose list may change (`World.Changes`, read at the unknown element
  instead).
- `supplied`: a `given` whose value may still change (`World.Unsettled`) may have the outcomes
  `Supplied`.
- `openReads`: a `given` that a request of the world may yet supply reads what reading a unit
  that a value of its shape may name may read (`UnitReads`).
- `member`, `head`, `tail`, `found`, `keys`: a value that a rule reads through a value it read (the
  member of an instance, an element of a list, the members of the key of an element) is read on its
  own. The instance or the list is any that its place may be (`MayOut`), the conditions of `find`,
  the elements of `unique` and `index` and the members of their keys are any that their places may
  be, and only the last place read is in `M`. A place at the position `0` stands for many places, so
  the place of an instance and the place of its member, or of a list and of its element, may be one;
  `Step` reads one outcome of it, and these rules read each on its own. `found` reads the elements of
  a list that may not change only. -/
inductive AStep (w : World) : Memo → Place → List Place → Outcome → Prop where
  | step {M : Memo} {π : Place} {rs : List Place} {o : Outcome} (h : Step w.ctx M π rs o)
      (he : ¬ π.IsElement)
      (hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) : AStep w M π rs o
  | supplied {M : Memo} {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition}
      {m : MemberDecl} {o : Outcome} (hb : Φ.instance.argument l = none)
      (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
      (hs : w.Unsettled Φ l m.ty) (ho : Supplied w Φ l m.ty o) :
      AStep w M ⟨Φ, .given l fb⟩ [] o
  | openReads {M : Memo} {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition}
      {m : MemberDecl} {rv : ReqVal} {f : Key × Nat × Nat × Int} {rs : List Place}
      (hb : Φ.instance.argument l = none)
      (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
      (hs : w.Supplies Φ l) (hsh : Shape w.ctx Φ.instance.definition l m.ty rv)
      (hf : rv.Names f) (hu : UnitReads w f rs) :
      AStep w M ⟨Φ, .given l fb⟩ rs (w.ctx.raise Φ (.shape m.ty))
  | member {M : Memo} {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
      {j : Instance} {D : Definition} {m : MemberDecl} {o : Outcome}
      (hj : MayOut w ⟨Φ, e⟩ (.val (.inst j)))
      (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
      (h : M ⟨j.frame l, m.expr⟩ = some o) :
      AStep w M ⟨Φ, .project e l ds ty⟩ [⟨Φ, e⟩, ⟨j.frame l, m.expr⟩] o
  | head {M : Memo} {Φ : Frame} {l : Expr} {v : Value} {t : Thunk} {ts : List Thunk}
      {rt : List Place} {o : Outcome} (hl : MayOut w ⟨Φ, l⟩ (.val v))
      (hv : v.asList? = some (t :: ts)) (h : Forces M t rt o) :
      AStep w M ⟨Φ, .first l⟩ (⟨Φ, l⟩ :: rt) o
  | tail {M : Memo} {Φ : Frame} {l : Expr} {v : Value} {t : Thunk} {ts : List Thunk}
      {rt : List Place} {o : Outcome} (hl : MayOut w ⟨Φ, l⟩ (.val v))
      (hv : v.asList? = some ts) (ht : ts.getLast? = some t) (h : Forces M t rt o) :
      AStep w M ⟨Φ, .last l⟩ (⟨Φ, l⟩ :: rt) o
  | found {M : Memo} {Φ : Frame} {l cond : Expr} {v : Value} {ts : List Thunk} {k : Nat}
      {t : Thunk} {rt : List Place} {o : Outcome} (hl : MayOut w ⟨Φ, l⟩ (.val v))
      (hv : v.asList? = some ts) (ht : ts[k]? = some t)
      (hf : ∀ k' t', k' < k → ts[k']? = some t' →
        MayOut w ⟨Φ.extend (.find l cond) t' (k' + 1), cond⟩ (.val (.bool false)))
      (hc : MayOut w ⟨Φ.extend (.find l cond) t (k + 1), cond⟩ (.val (.bool true)))
      (h : Forces M t rt o) (hch : ¬ w.Changes ⟨Φ, l⟩) :
      AStep w M ⟨Φ, .find l cond⟩
        ((⟨Φ, l⟩ :: elementPlaces (.find l cond) Φ (ts.take (k + 1)) cond) ++ rt) o
  | keys {M : Memo} {Φ : Frame} {x l : Expr} {b : Bool} {v : Value} {ts : List Thunk}
      {rs : List Place} {os : List Outcome} {o : Outcome}
      (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
      (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) (h : KeysW w ts rs os)
      (ho : strict os (keyedOut w.ctx Φ b) = some o) :
      AStep w M ⟨Φ, x⟩ (⟨Φ, l⟩ :: rs) o

/-- The outcomes that `unique` and `index` read, each on its own: for every element, in order, an
instance it may be and outcomes that the members of its key may have, or an outcome with no value
that it may have. -/
inductive KeysW (w : World) : List Thunk → List Place → List Outcome → Prop where
  | nil : KeysW w [] [] []
  | cons {t : Thunk} {rest : List Thunk} {j : Instance} {ps rr : List Place}
      {oks os : List Outcome} (h : ForceOut w t (.val (.inst j)))
      (hp : keyPlaces w.ctx.prog j = some ps) (hl : oks.length = ps.length)
      (hk : ∀ (n : Nat) p x, ps[n]? = some p → oks[n]? = some x → MayOut w p x)
      (hr : KeysW w rest rr os) :
      KeysW w (t :: rest) (t.reads ++ ps ++ rr) (.val (.inst j) :: (oks ++ os))
  | none {t : Thunk} {rest : List Thunk} {o : Outcome} {rr : List Place} {os : List Outcome}
      (h : ForceOut w t o) (hn : o.NoValue) (hr : KeysW w rest rr os) :
      KeysW w (t :: rest) (t.reads ++ rr) (o :: os)

/-- The instance at a path with unknown positions, and the places read to find it: as
`InstanceAt`, but in the world: an application is an instance that its place may be, and the row at
a position is any element that its list may have (`ElemFrom`) and that may be an instance, of a list
that reading a unit along a path reads (`World.RowsRead`), so that the row at the position `0`
stands for the rows that a request may yet give. As `InstanceAt`, the instance is the one at the
path (`hp`), so the key and the instance stay tied. -/
inductive AInstanceAt (w : World) : Key → Instance → List Place → Prop where
  | root : AInstanceAt w [] (.mk w.ctx.prog.root [] []) []
  | app {p : Key} {i j : Instance} {n : Nat} {l : Option Nat} {e : Expr} {rs : List Place}
      (hi : AInstanceAt w p i rs) (he : w.ctx.evidence.application i.definition n = some (l, e))
      (h : MayOut w ⟨i.frameOf l, e⟩ (.val (.inst j))) (hp : j.path = p ++ [.application n]) :
      AInstanceAt w (p ++ [.application n]) j (rs ++ [⟨i.frameOf l, e⟩])
  | row {p : Key} {i r : Instance} {l k : Nat} {D : Definition} {m : MemberDecl} {t : Thunk}
      {rs : List Place} (hi : AInstanceAt w p i rs)
      (hD : w.ctx.prog.definitions[i.definition]? = some D) (hmm : D.member l = some m)
      (hr : w.RowsRead i l m)
      (ht : ElemFrom w ⟨i.frame l, m.expr⟩ t) (h : ForceOut w t (.val (.inst r)))
      (hp : r.path = p ++ [.label l, .position k]) :
      AInstanceAt w (p ++ [.label l, .position k]) r (rs ++ [⟨i.frame l, m.expr⟩] ++ t.reads)

/-- What reading a unit that a supplied value names may read, at a path with unknown positions that
matches its path: the places on the way to its instance and its size there; or the places on the way
to a row on its path and the list of that row, when reading a unit along a path reads it
(`World.RowsRead`: the request gives its rows, or it may not yet give them, `PathRead.missing`). -/
inductive UnitReads (w : World) : (Key × Nat × Nat × Int) → List Place → Prop where
  | size {f : Key × Nat × Nat × Int} {κ : Key} {i : Instance} {rs : List Place}
      (hκ : Key.Matches κ f.1)
      (hi : AInstanceAt w κ i rs) :
      UnitReads w f (rs ++ [⟨i.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩])
  | list {f : Key × Nat × Nat × Int} {κ q rest : Key} {i : Instance} {rs : List Place} {l j : Nat}
      {D : Definition} {m : MemberDecl} (hq : f.1 = q ++ [.label l, .position j] ++ rest) (hκ : Key.Matches κ q)
      (hi : AInstanceAt w κ i rs) (hD : w.ctx.prog.definitions[i.definition]? = some D)
      (hm : D.member l = some m) (hr : w.RowsRead i l m) :
      UnitReads w f (rs ++ [⟨i.frame l, m.expr⟩])

/-- The outcomes that a place may have in the world `w`.

- `step`: its rule gives an outcome from outcomes that the places it reads may have. Each place is
  taken on its own, so the outcomes of two places are not related.
- `free`: a place that may have a `present` source may still change: it may have any violation and
  any rigid value. Its instances are those its rule gives; the elements of its lists are
  `ElemFrom`, and a list operator reads them at the unknown element.
- `split`: a place that may have two outcomes that are apart (`Outcome.Apart`: different, one of
  them a rigid value) is not pinned: it may have any violation and any rigid value. A place at
  the position `0` stands for many places, so what they may be is one place's outcomes; its
  instances and lists are still those its rule gives.
- `opened`: a `given` that no argument binds and whose value may still change (`World.Unsettled`)
  may have any violation and any rigid value, whatever its fallback; its lists are those of
  `Supplied`, and the elements of a list a request may supply are read at the unknown element.
- `unknown`, `element`: the unknown element of a list may have any violation and any rigid value,
  and what an element of the list may be (`ForceOut`).
- `pick`: `first`, `last` and `find` of a list, and `lookup` of a table, that may still change may be
  what an element of it may be.
- `pickFree`: such a pick may also be any violation and any rigid value, as `free`: what it reads
  besides the list (the keys of `lookup`) need have no outcome. For a rigid value or a violation it
  is more than `pick` gives.
- `product`: `product` of a list that may still change may be what its body may be at the unknown
  element, which it reads there (`MayRead'.body`): the product of one element is that element.
- `changing`: a list operator whose list may change (`World.Changes`) may have any violation and
  any rigid value. It takes no outcome of its rule at the elements of the list (`AStep.step`); its
  lists are those of a place that may have a `present` source, whose elements are `ElemFrom`.

A place with no `present` source is no unknown element, no `given` whose value may still change,
and picks from (or is the `product` of) no list that may change; when its outcomes are one, it has only what its rule gives
from what its reads may have. -/
inductive MayOut (w : World) : Place → Outcome → Prop where
  | step {π : Place} {M : Memo} {rs : List Place} {o : Outcome} (h : AStep w M π rs o)
      (hr : ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') : MayOut w π o
  | free {π : Place} {o o₁ : Outcome} (h₁ : MayOut w π o₁) (hp : o₁.HasPresent)
      (hv : ∀ v, o = .val v → v.Rigid) : MayOut w π o
  | split {π : Place} {o o₁ o₂ : Outcome} (h₁ : MayOut w π o₁) (h₂ : MayOut w π o₂)
      (hne : o₁.Apart o₂) (hv : ∀ v, o = .val v → v.Rigid) :
      MayOut w π o
  | opened {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition} {m : MemberDecl}
      {o : Outcome} (hb : Φ.instance.argument l = none)
      (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
      (hs : w.Unsettled Φ l m.ty)
      (hv : ∀ v, o = .val v → v.Rigid) :
      MayOut w ⟨Φ, .given l fb⟩ o
  | unknown {π : Place} {o : Outcome} (he : π.IsElement)
      (hv : ∀ v, o = .val v → v.Rigid) : MayOut w π o
  | element {Φ : Frame} {k : Nat} {l : Expr} {Ψ : Frame} {op : Expr} {t : Thunk} {o : Outcome}
      (hk : Φ.bound[k]? = some ((.pending l Ψ, 0), op)) (ht : ElemFrom w ⟨Ψ, l⟩ t)
      (ho : ForceOut w t o) : MayOut w ⟨Φ, .binder k⟩ o
  | pick {Φ : Frame} {x l : Expr} {o₁ o : Outcome} {t : Thunk} (hx : x.picksFrom? = some l)
      (h₁ : MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent) (ht : ElemFrom w ⟨Φ, l⟩ t)
      (ho : ForceOut w t o) : MayOut w ⟨Φ, x⟩ o
  | pickFree {Φ : Frame} {x l : Expr} {o₁ o : Outcome} (hx : x.picksFrom? = some l)
      (h₁ : MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent)
      (hv : ∀ v, o = .val v → v.Rigid) : MayOut w ⟨Φ, x⟩ o
  | product {Φ : Frame} {l b : Expr} {o₁ o : Outcome} (h₁ : MayOut w ⟨Φ, l⟩ o₁)
      (hp : o₁.HasPresent)
      (ho : MayOut w ⟨Φ.extend (.product l b) (.pending l Φ) 0, b⟩ o) :
      MayOut w ⟨Φ, .product l b⟩ o
  | changing {Φ : Frame} {e l b : Expr} {o : Outcome} (hb : e.bodyOp? = some (l, b))
      (hc : w.Changes ⟨Φ, l⟩) (hv : ∀ v, o = .val v → v.Rigid) : MayOut w ⟨Φ, e⟩ o

/-- The outcomes that forcing a thunk may give: a ready value is itself, an expression what its
place may be. -/
inductive ForceOut (w : World) : Thunk → Outcome → Prop where
  | ready {v : Value} : ForceOut w (.ready v) (.val v)
  | pending {e : Expr} {Ψ : Frame} {o : Outcome} (h : MayOut w ⟨Ψ, e⟩ o) :
      ForceOut w (.pending e Ψ) o

/-- The elements that the lists of a place may have in the world `w`: those of a list it may have;
for `map` of a list that may still change, its body at the unknown element; and every element of a
place it may read whose value its rule puts in its own value, so that what a list that may still
change holds is passed on without a list:

- `pass`: a read whose value the rule puts in its own value by the read itself (`Place.Flows`);
- `member`: a projection reads the member of an instance that its operand may be (`AStep.member`);
- `picked`: `first`, `last`, `find` and `lookup` of a list that may still change may be an element
  that the lists of their list may hold, which they read there (`MayOut.pick`, `MayRead'.pick`);
- `head`, `tail`, `found`: `first`, `last` and `find` of a list value take its first element, its
  last element, and the element whose condition may be true after conditions that may be false
  (`Step.first`, `Step.last`, `Step.find`, `AStep.head`, `AStep.tail`, `AStep.found`);
- `fallback`: a `given` that no argument binds and whose key the request does not supply takes its
  fallback (`Step.givenFallback`).

These rules state the element or the place that the rule takes by how the rule takes it: the
element of the list, the member of the instance, the fallback when the key is not supplied. A read
that only happens to be at the same place (a key of `lookup`, the list itself, a condition of `find`,
the place of a unit that a supplied value reads) passes nothing on. -/
inductive ElemFrom (w : World) : Place → Thunk → Prop where
  | list {π : Place} {v : Value} {ts : List Thunk} {t : Thunk} (h : MayOut w π (.val v))
      (hv : v.asList? = some ts) (ht : t ∈ ts) : ElemFrom w π t
  | map {Φ : Frame} {l b : Expr} {o₁ : Outcome} (h₁ : MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent) :
      ElemFrom w ⟨Φ, .map l b⟩ (.pending b (Φ.extend (.map l b) (.pending l Φ) 0))
  | pass {π ρ : Place} {t : Thunk} (hr : MayRead' w π ρ) (hf : Place.Flows π ρ)
      (ht : ElemFrom w ρ t) : ElemFrom w π t
  | member {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {j : Instance}
      {D : Definition} {m : MemberDecl} {t : Thunk} (hj : MayOut w ⟨Φ, e⟩ (.val (.inst j)))
      (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
      (hr : MayRead' w ⟨Φ, .project e l ds ty⟩ ⟨j.frame l, m.expr⟩)
      (ht : ElemFrom w ⟨j.frame l, m.expr⟩ t) : ElemFrom w ⟨Φ, .project e l ds ty⟩ t
  | picked {Φ : Frame} {x l e : Expr} {Ψ : Frame} {o₁ : Outcome} {t : Thunk}
      (hx : x.picksFrom? = some l) (h₁ : MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent)
      (hl : ElemFrom w ⟨Φ, l⟩ (.pending e Ψ)) (ht : ElemFrom w ⟨Ψ, e⟩ t) : ElemFrom w ⟨Φ, x⟩ t
  | head {Φ : Frame} {l e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk} {o : Outcome}
      {t : Thunk} (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some (.pending e Ψ :: ts))
      (ho : MayOut w ⟨Ψ, e⟩ o) (ht : ElemFrom w ⟨Ψ, e⟩ t) : ElemFrom w ⟨Φ, .first l⟩ t
  | tail {Φ : Frame} {l e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk} {o : Outcome}
      {t : Thunk} (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts)
      (hlt : ts.getLast? = some (.pending e Ψ)) (ho : MayOut w ⟨Ψ, e⟩ o)
      (ht : ElemFrom w ⟨Ψ, e⟩ t) : ElemFrom w ⟨Φ, .last l⟩ t
  | found {Φ : Frame} {l cond e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk} {k : Nat}
      {o : Outcome} {t : Thunk} (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts)
      (hk : ts[k]? = some (.pending e Ψ))
      (hf : ∀ k' t', k' < k → ts[k']? = some t' →
        MayOut w ⟨Φ.extend (.find l cond) t' (k' + 1), cond⟩ (.val (.bool false)))
      (hc : MayOut w ⟨Φ.extend (.find l cond) (.pending e Ψ) (k + 1), cond⟩ (.val (.bool true)))
      (hch : ¬ w.Changes ⟨Φ, l⟩) (ho : MayOut w ⟨Ψ, e⟩ o) (ht : ElemFrom w ⟨Ψ, e⟩ t) :
      ElemFrom w ⟨Φ, .find l cond⟩ t
  | fallback {Φ : Frame} {l : Nat} {e : Expr} {o : Outcome} {t : Thunk}
      (hb : Φ.instance.argument l = none) (hr : w.ctx.req (Φ.keyOf l) = none)
      (ho : MayOut w ⟨Φ, e⟩ o) (ht : ElemFrom w ⟨Φ, e⟩ t) :
      ElemFrom w ⟨Φ, .given l (some e)⟩ t

/-- The places that the rule of a place may read in the world `w` (RFC §6).

- `step`: what its rule reads, from outcomes that the places it reads may have. A condition of a
  `choose` that may only be false is passed, one that may only be true ends the reading, and one
  that may be either is both. A list operator reads its body at every element of every list that its
  list may have, each at its position.
- `listOf`: a list operator whose list may change (`World.Changes`) reads its list.
- `body`: a list operator whose list may still change reads its body at the unknown element: the
  binder bound to the list itself at the position `0`.
- `element`: the unknown element reads an element of its list.
- `pick`: a pick from a list that may still change reads an element of it.
- `keyElem`, `keyPlace`: `unique` and `index` of a list that may still change read an element of it
  and the members of the key of an instance that an element of it may be (`keyPlaces`), as `Keys`
  reads them.
- `supplied`: a `given` that the request supplies a value of its shape reads what reading a unit
  that the value names may read (`UnitReads`), whichever rows the request makes. -/
inductive MayRead' (w : World) : Place → Place → Prop where
  | step {π ρ : Place} {M : Memo} {rs : List Place} {o : Outcome} (h : AStep w M π rs o)
      (hr : ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') (hρ : ρ ∈ rs) : MayRead' w π ρ
  | listOf {Φ : Frame} {e l b : Expr} (hb : e.bodyOp? = some (l, b)) (hc : w.Changes ⟨Φ, l⟩) :
      MayRead' w ⟨Φ, e⟩ ⟨Φ, l⟩
  | body {Φ : Frame} {e l b : Expr} {o₁ : Outcome} (hb : e.bodyOp? = some (l, b))
      (h₁ : MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent) :
      MayRead' w ⟨Φ, e⟩ ⟨Φ.extend e (.pending l Φ) 0, b⟩
  | element {Φ : Frame} {k : Nat} {l : Expr} {Ψ : Frame} {op e : Expr} {Ψ' : Frame}
      (hk : Φ.bound[k]? = some ((.pending l Ψ, 0), op)) (ht : ElemFrom w ⟨Ψ, l⟩ (.pending e Ψ')) :
      MayRead' w ⟨Φ, .binder k⟩ ⟨Ψ', e⟩
  | pick {Φ : Frame} {x l e : Expr} {Ψ' : Frame} {o₁ : Outcome} (hx : x.picksFrom? = some l)
      (h₁ : MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent) (ht : ElemFrom w ⟨Φ, l⟩ (.pending e Ψ')) :
      MayRead' w ⟨Φ, x⟩ ⟨Ψ', e⟩
  | keyElem {Φ : Frame} {x l e : Expr} {Ψ' : Frame} {o₁ : Outcome}
      (hx : x = .unique l ∨ x = .index l) (h₁ : MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent)
      (ht : ElemFrom w ⟨Φ, l⟩ (.pending e Ψ')) : MayRead' w ⟨Φ, x⟩ ⟨Ψ', e⟩
  | keyPlace {Φ : Frame} {x l : Expr} {o₁ : Outcome} {t : Thunk} {j : Instance} {ps : List Place}
      {ρ : Place} (hx : x = .unique l ∨ x = .index l) (h₁ : MayOut w ⟨Φ, l⟩ o₁)
      (hp : o₁.HasPresent) (ht : ElemFrom w ⟨Φ, l⟩ t) (hj : ForceOut w t (.val (.inst j)))
      (hk : keyPlaces w.ctx.prog j = some ps) (hρ : ρ ∈ ps) : MayRead' w ⟨Φ, x⟩ ρ
  | supplied {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition} {m : MemberDecl}
      {rv : ReqVal} {f : Key × Nat × Nat × Int} {rs : List Place} {ρ : Place}
      (hb : Φ.instance.argument l = none)
      (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
      (hr : w.ctx.req (Φ.keyOf l) = some rv) (hsh : Shape w.ctx Φ.instance.definition l m.ty rv)
      (hf : rv.Names f) (hu : UnitReads w f rs) (hρ : ρ ∈ rs) :
      MayRead' w ⟨Φ, .given l fb⟩ ρ

end

/-- A place may have a `present` source in the world `w`: it may still change. -/
def MayBePresent (w : World) (π : Place) : Prop :=
  ∃ o, MayOut w π o ∧ o.HasPresent

/-- The places that the answer for `π` reads or may still read, in the world `w`. -/
inductive Reaches (w : World) (π : Place) : Place → Prop where
  | here : Reaches w π π
  | read {ρ ρ' : Place} (h : Reaches w π ρ) (hr : MayRead' w ρ ρ') : Reaches w π ρ'

/-- The places reached from `π` through places that may have a `present` source: those that a
`present` source of the answer may still come from. -/
inductive Pending (w : World) (π : Place) : Place → Prop where
  | here (h : MayBePresent w π) : Pending w π π
  | read {ρ ρ' : Place} (h : Pending w π ρ) (hr : MayRead' w ρ ρ') (hp : MayBePresent w ρ') :
      Pending w π ρ'

/-! ## The order of the places

The places of the world are decided in an order in which every place that the rule of a place reads,
or takes as a premise, comes before it. The order is that of the program: the rank of the
expression where the place is (`Ranked`), then the rows left on the path of its instance, its layer
and the binders of its frame. It orders the places that are good (`GoodP`): tied to an occurrence
in the program, with a frame whose binders are bound to what their operators bind them to. The
places of an answer are good, and so is every place that a good place reads. -/

/-- The ranks and layers of the occurrences of a place tied to its frame: occurrences of its
expression with the operators that its frame binds and the member that owns its frame (`OccR`),
whose scope types the frame (`FrameTyW`). The place of the size of a unit has the rank of the unit
and the layer `0`. -/
def TiedW (w : World) (A : Annotations) (π : Place) (r l : Nat) : Prop :=
  ∃ (d : Nat) (Γ : Scope) (ops : List (Nat × Nat)) (a : Ann),
    d = π.frame.instance.definition ∧
    OccR w.ctx.prog A d Γ ops π.frame.operators π.frame.owner π.expr a ∧
    FrameTyW w.ctx.prog A π.frame Γ ∧
      match π.expr with
      | .sizeOf m u => r = A.unitRank π.frame.instance.definition m u ∧ l = 0
      | _ => a.rank = r ∧ a.layer = l

/-- The rank of a place: the least of its tied occurrences. -/
noncomputable def rankW (w : World) (A : Annotations) (π : Place) : Nat :=
  sInf {r | ∃ l, TiedW w A π r l}

/-- The layer of a place: the least of its tied occurrences of its rank. -/
noncomputable def layerW (w : World) (A : Annotations) (π : Place) : Nat :=
  sInf {l | TiedW w A π (rankW w A π) l}

/-- The places that read nothing and that reading a unit along a path reads (`World.RowsRead`,
`AInstanceAt.app`): an application, and a `given` of a list of rows or instances that no argument
binds, whose rows the request gives or that has no fallback. -/
def LeafW (w : World) (π : Place) : Prop :=
  (∃ f n args, π.expr = .apply f n args) ∨
    ∃ (l : Nat) (fb : Option Expr) (D : Definition) (m : MemberDecl) (dd : Nat),
      π.expr = .given l fb ∧ π.frame.instance.argument l = none ∧
      w.ctx.prog.definitions[π.frame.instance.definition]? = some D ∧ D.member l = some m ∧
      (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) ∧
      ((∃ n, w.ctx.req (π.frame.keyOf l) = some (.rows n)) ∨ fb = none)

/-- An equal-rank projection reads a child. Admission forbids equal-rank
owner captures at that rank in the same definition. -/
def Ctx.Descends (c : Ctx) (A : Annotations) (d k : Nat) : Prop :=
  ∃ Γ ops oe ow e l S T a, OccR c.prog A d Γ ops oe ow (.project e l S T) a ∧
    a.rank = k ∧ ∃ r ∈ S, (A.member r l).rank = k

/-- Equal-rank reads follow a single direction at each definition and rank.
Projections move to a deeper row. Inherited arguments move to a shallower row. -/
noncomputable def World.rowsAt (w : World) (A : Annotations) (k d : Nat) (p : Key) : Nat :=
  if w.ctx.Descends A d k then w.rowDepth - Key.rows p else Key.rows p

/-- An argument comes from a lower rank or a smaller row measure at equal rank. -/
def World.argumentBelow (w : World) (A : Annotations) (π : Place) (d : Nat) (p : Key) (k : Nat) : Prop :=
  rankW w A π < k ∨ (rankW w A π = k ∧
    w.rowsAt A k π.frame.instance.definition π.frame.instance.path < w.rowsAt A k d p)

/-- The measure of a place, compared in order: leaves first (`LeafW`), then the rank, the row measure
of its instance, the layer, and the binders of its frame. The
rank orders the parts, operands, bodies, names, fallbacks, arguments, keys and units of an
expression below it; the row measure orders equal-rank projections and inherited arguments;
the binders order a binder after its list, in the frame outside with fewer binders. -/
noncomputable def μ (w : World) (A : Annotations) (π : Place) : Nat ×ₗ Nat ×ₗ Nat ×ₗ Nat ×ₗ Nat :=
  toLex (if LeafW w π then 0 else 1, toLex (rankW w A π,
    toLex (w.rowsAt A (rankW w A π) π.frame.instance.definition π.frame.instance.path, toLex (layerW w A π, π.frame.bound.length))))

/-- The frame outside the binder `k` of a frame with instance `i`, binders `bs` and owner `ow`: the
frame in which the operator of the binder reads its list. -/
def outside (i : Instance) (bs : List ((Thunk × Nat) × Expr)) (ow : Option Nat) (k : Nat) : Frame :=
  .mk i (bs.drop (k + 1)) ow

mutual

/-- A good place: tied to its frame (`TiedW`), which is good. -/
inductive GoodP (w : World) (A : Annotations) : Place → Prop where
  | mk {π : Place} (ht : ∃ r l, TiedW w A π r l) (hf : GoodF w A π.frame) : GoodP w A π

/-- A good frame: its instance is good, and every binder is good (`GoodB`). -/
inductive GoodF (w : World) (A : Annotations) : Frame → Prop where
  | mk {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat} (hi : GoodI w A i)
      (hb : ∀ (k : Nat) (t : Thunk) (j : Nat) (op : Expr), bs[k]? = some ((t, j), op) →
        GoodB w A i bs ow k t j op) :
      GoodF w A (.mk i bs ow)

/-- The binder `k` of a frame, bound to `t` at the position `j` by the operator `op`, is good: at
the position `0` it is bound to the list operand of its operator in the frame outside, a good place;
at another position to a thunk below that operand. -/
inductive GoodB (w : World) (A : Annotations) :
    Instance → List ((Thunk × Nat) × Expr) → Option Nat → Nat → Thunk → Nat → Expr → Prop where
  | zero {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat} {k : Nat}
      {op l b : Expr} (hb : op.bodyOp? = some (l, b)) (hg : GoodP w A ⟨outside i bs ow k, l⟩) :
      GoodB w A i bs ow k (.pending l (outside i bs ow k)) 0 op
  | pos {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat} {k : Nat}
      {t : Thunk} {j : Nat} {op l b : Expr} (hb : op.bodyOp? = some (l, b)) (hj : j ≠ 0)
      (ht : GoodT w A ⟨outside i bs ow k, l⟩ t) : GoodB w A i bs ow k t j op

/-- A good instance: at a path of at most `World.rowDepth` rows, that is at or below the rows that
a request may yet give (`rowPath`) only in a world whose requests may give rows (`World.Rows`), at
the site of its path (`Evidence.AtSite`), its arguments good (`GoodA`). An instance that is not at
the site of its path is one that no request makes: the member of its definition need not be the
member that a key of its path is of. -/
inductive GoodI (w : World) (A : Annotations) : Instance → Prop where
  | mk {d : Nat} {p : Key} {args : List (Nat × Thunk)} (hr : Key.rows p ≤ w.rowDepth)
      (hz : p.head? = some (.position 0) → w.Rows) (hs : w.ctx.evidence.AtSite d p)
      (ha : ∀ x ∈ args, GoodA w A d p x) : GoodI w A (.mk d p args)

/-- A good argument of an instance of the definition `d`: pending at a good place below
the member it binds. -/
inductive GoodA (w : World) (A : Annotations) : Nat → Key → (Nat × Thunk) → Prop where
  | mk {d l : Nat} {p : Key} {e : Expr} {Ψ : Frame} (hg : GoodP w A ⟨Ψ, e⟩)
      (hr : w.argumentBelow A ⟨Ψ, e⟩ d p (A.member d l).rank) :
      GoodA w A d p (l, .pending e Ψ)

/-- A good thunk below the place `κ`: a good value, or a good place not above `κ` (`μ`). -/
inductive GoodT (w : World) (A : Annotations) : Place → Thunk → Prop where
  | ready {κ : Place} {v : Value} (h : GoodV w A κ v) : GoodT w A κ (.ready v)
  | pending {κ : Place} {e : Expr} {Ψ : Frame} (h : GoodP w A ⟨Ψ, e⟩)
      (hle : μ w A ⟨Ψ, e⟩ ≤ μ w A κ) : GoodT w A κ (.pending e Ψ)

/-- A good value below the place `κ`: its thunks are below `κ`, its instances good. -/
inductive GoodV (w : World) (A : Annotations) : Place → Value → Prop where
  | bool {κ : Place} {b : Bool} : GoodV w A κ (.bool b)
  | num {κ : Place} {q : ℚ} : GoodV w A κ (.num q)
  | amt {κ : Place} {q : ℚ} {m : Meas} : GoodV w A κ (.amt q m)
  | text {κ : Place} {s : List Nat} : GoodV w A κ (.text s)
  | range {κ : Place} {a b : Value} (ha : GoodV w A κ a) (hb : GoodV w A κ b) :
      GoodV w A κ (.range a b)
  | list {κ : Place} {ts : List Thunk} (h : ∀ t ∈ ts, GoodT w A κ t) : GoodV w A κ (.list ts)
  | inst {κ : Place} {i : Instance} (h : GoodI w A i) : GoodV w A κ (.inst i)
  | keyed {κ : Place} {rows : List (Instance × List Value)}
      (hi : ∀ r ∈ rows, GoodI w A r.1) (hv : ∀ r ∈ rows, ∀ x ∈ r.2, GoodV w A κ x) :
      GoodV w A κ (.keyed rows)

end

/-- No row of a good place stores an owner inside the finite representative. -/
theorem GoodP.possibleRow {w : World} {A : Annotations} {Φ : Frame} {e : Expr}
    (h : GoodP w A ⟨Φ, e⟩) (l d : Nat) :
    w.possibleRow Φ.instance l d = .mk d rowPath [] := by
  obtain ⟨i, bs, ow⟩ := Φ
  obtain ⟨_, hf⟩ := h
  cases hf with
  | mk hi _ =>
    cases hi with
    | mk _ _ hs _ => exact World.possibleRow_eq (Or.inr hs)

/-! ## The places that may change -/

/-- `Ch` is a fixpoint of the world `w`: a place may change exactly when it is good and may have a
`present` source in the world in which the places `Ch` may change. A place that is not good never
changes. -/
def World.IsFix (w : World) (A : Annotations) (Ch : Place → Prop) : Prop :=
  ∀ π, Ch π ↔ GoodP w A π ∧ MayBePresent (w.withChanges Ch) π

/-- The places that may change in `w`: those that change in every fixpoint of the world
(`World.IsFix`), the least one when there is one. In the world of the requests that widen a request
of a plan every place that a good place reads is lower in `μ`, so there is one fixpoint and no
other. -/
def chOfW (w : World) (A : Annotations) : Place → Prop :=
  fun π => ∀ Ch, w.IsFix A Ch → Ch π

/-- The places that may change in the world of the requests that widen `c`. -/
noncomputable def chOf (c : Ctx) (A : Annotations) : Place → Prop :=
  chOfW (c.wideningCh (fun _ => False)) A

/-- `Ch` is a fixpoint of the world `w` over places of any depth: `World.IsFix`, where a place is good
when it is for some number of rows (`World.deeper`). A request that a plan may accept may have rows of
any depth, and the request of the world of those requests has none. -/
def World.IsDeepFix (w : World) (A : Annotations) (Ch : Place → Prop) : Prop :=
  ∀ π, Ch π ↔ (∃ n, GoodP (w.deeper n) A π) ∧ MayBePresent (w.withChanges Ch) π

/-- The places that may change in the world of the requests that a plan of the program of `c` may
accept: those that change in every fixpoint (`World.IsDeepFix`), so in the least one. A row that a
request may yet give may have rows of its own definition, which are the same instance (`rowPath`), so
a place below it may read itself. -/
noncomputable def chOfA (c : Ctx) (A : Annotations) : Place → Prop :=
  fun π => ∀ Ch, (c.acceptingCh (fun _ => False)).IsDeepFix A Ch → Ch π

/-- The world of the requests that widen `c` (`Ctx.wideningCh`), with the places that may change in
it (`chOf`). -/
noncomputable def Ctx.widening (c : Ctx) (A : Annotations) : World :=
  c.wideningCh (chOf c A)

/-- The world of the requests that a plan of the program of `c` may accept (`Ctx.acceptingCh`),
with the places that may change in it (`chOfA`). -/
noncomputable def Ctx.accepting (c : Ctx) (A : Annotations) : World :=
  c.acceptingCh (chOfA c A)

end Lemma.Ir
