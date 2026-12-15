module
public import Specification.Ir.QueryWorld

/-! The records of the query (design q5, revision 3, A.1, L.3, C.2) as Lean models, the relation
that says a record is exact for a place of a world, and the decisions of L.5 as Lean functions.

The models mirror the Rust of `engine/src/core/eval/query/table.rs` one to one: a set of ids is a list,
an id of the heap is the Lean value it stands for, and an id of the table of places is the place.

A place without a `present` source has at most one outcome, and no rule of the world looks into
the lists of a place that may have one (design L.1, L.2). So a record holds the list values of a
place that is not `Top`, and none of a `Top` place: those lists are the family of the place
(`ARep.Lists`), exact by what they are. The ready elements of such a family are held by the place
(`ARec.families`, `ReadyOf`), not one by one. -/

@[expose] public section

namespace Lemma.Ir

/-! ## Records -/

/-- What a set of outcomes holds besides violations and rigid values: list and table values, instance
values, and other values that are not rigid. `Parts` of `table.rs`. -/
structure AParts where
  lists : List Value
  insts : List Instance
  other : List Value

/-- No value. -/
def AParts.empty : AParts := ⟨[], [], []⟩

/-- No list, instance or other value. -/
def AParts.isEmpty (p : AParts) : Bool := p.lists.isEmpty && p.insts.isEmpty && p.other.isEmpty

/-- The parts of the union of two sets of outcomes. -/
def AParts.join (a b : AParts) : AParts := ⟨a.lists ++ b.lists, a.insts ++ b.insts, a.other ++ b.other⟩

/-- The parts of a `Top` set: its instances and other values, and no list (its lists are the family
of its place). -/
def AParts.atTop (p : AParts) : AParts := ⟨[], p.insts, p.other⟩

/-- The outcomes a place may have, closed under `MayOut.free` and `MayOut.split`: `Rep` of
`table.rs`. `top`: every violation and rigid value, the instances and other values of the parts,
and the lists of the place; `single r`: exactly the rigid value `r`; `plain f p`: a violation with
no `present` source when `f`, and the values of `p`. -/
inductive ARep where
  | top (p : AParts)
  | single (r : Value)
  | plain (final : Bool) (p : AParts)

/-- No outcome. -/
def ARep.empty : ARep := .plain false AParts.empty

/-- The join of two closed sets of outcomes, closed again: `Rep::join`. `eqv` decides the equality
of two rigid values (heap ids in the Rust). -/
def ARep.join (eqv : Value → Value → Bool) : ARep → ARep → ARep
  | .top p, .top q => .top (p.join q).atTop
  | .top p, .single _ => .top p.atTop
  | .single _, .top q => .top q.atTop
  | .top p, .plain _ q => .top (p.join q).atTop
  | .plain _ p, .top q => .top (p.join q).atTop
  | .single r, .single s => if eqv r s then .single r else .top AParts.empty
  | .single r, .plain f q => if !f && q.isEmpty then .single r else .top q.atTop
  | .plain f p, .single s => if !f && p.isEmpty then .single s else .top p.atTop
  | .plain f p, .plain g q => .plain (f || g) (p.join q)

/-- The record of a place: its outcomes, the thunks of the elements of its lists and the `Top`
places whose lists' ready elements are elements of it, the places it may read, and whether it reads
what a value of its shape that a request may yet supply may name (the global reads). `Record` of
`table.rs`. -/
structure ARec where
  rep : ARep
  elems : List Thunk
  families : List Place
  reads : List Place
  global : Bool

/-- The table of records: `PlaceTable` of `table.rs`. -/
abbrev ATable := List (Place × ARec)

/-! ## What a record stands for -/

/-- A list or a table with keys. -/
def Value.IsListLike (v : Value) : Prop := ∃ ts, v.asList? = some ts

/-- The ready elements of the lists of a place: the family of a `Top` place, element by element. -/
def ReadyOf (w : World) (σ : Place) (t : Thunk) : Prop :=
  ∃ v ts x, MayOut w σ (.val v) ∧ v.asList? = some ts ∧ t = .ready x ∧ t ∈ ts

/-- The list values a rep stands for at a place: those of its parts, or at `top` the lists of the
place (its family). -/
def ARep.Lists (w : World) (π : Place) : ARep → Value → Prop
  | .top _, v => v.IsListLike ∧ MayOut w π (.val v)
  | .single _, _ => False
  | .plain _ p, v => v ∈ p.lists

/-- The parts of a rep. -/
def ARep.parts : ARep → AParts
  | .top p => p
  | .single _ => AParts.empty
  | .plain _ p => p

/-- A `given` that no argument binds and that a request of the world may yet supply: it reads what
a value of its shape may name (`AStep.openReads`). -/
def OpenGiven (w : World) (π : Place) : Prop :=
  ∃ Φ l fb D m, π = ⟨Φ, .given l fb⟩ ∧ Φ.instance.argument l = none ∧
    w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧ w.Supplies Φ l

/-- The places that such a `given` reads by `AStep.openReads`: the global reads. -/
def OpenRead (w : World) (π ρ : Place) : Prop :=
  ∃ Φ l fb D m rv f rs, π = ⟨Φ, .given l fb⟩ ∧ Φ.instance.argument l = none ∧
    w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
    w.Supplies Φ l ∧ Shape w.ctx Φ.instance.definition l m.ty rv ∧ rv.Names f ∧ UnitReads w f rs ∧
    ρ ∈ rs

/-- The rule of a place in a world but `AStep.openReads`: the constructors of `AStep` but that one,
each as it is. -/
inductive AStepOwn (w : World) : Memo → Place → List Place → Outcome → Prop where
  | step {M : Memo} {π : Place} {rs : List Place} {o : Outcome} (h : Step w.ctx M π rs o)
      (he : ¬ π.IsElement)
      (hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩)
      (hd : o.DepthLE w.depthLimit) : AStepOwn w M π rs o
  | supplied {M : Memo} {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition}
      {m : MemberDecl} {o : Outcome} (hb : Φ.instance.argument l = none)
      (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
      (hs : w.Unsettled Φ l m.ty) (ho : Supplied w.ctx w.rowLimit Φ l m.ty o) :
      AStepOwn w M ⟨Φ, .given l fb⟩ [] o
  | member {M : Memo} {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
      {j : Instance} {D : Definition} {m : MemberDecl} {o : Outcome}
      (hj : MayOut w ⟨Φ, e⟩ (.val (.inst j)))
      (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
      (h : M ⟨j.frame l, m.expr⟩ = some o) :
      AStepOwn w M ⟨Φ, .project e l ds ty⟩ [⟨Φ, e⟩, ⟨j.frame l, m.expr⟩] o
  | head {M : Memo} {Φ : Frame} {l : Expr} {v : Value} {t : Thunk} {ts : List Thunk}
      {rt : List Place} {o : Outcome} (hl : MayOut w ⟨Φ, l⟩ (.val v))
      (hv : v.asList? = some (t :: ts)) (h : Forces M t rt o) :
      AStepOwn w M ⟨Φ, .first l⟩ (⟨Φ, l⟩ :: rt) o
  | tail {M : Memo} {Φ : Frame} {l : Expr} {v : Value} {t : Thunk} {ts : List Thunk}
      {rt : List Place} {o : Outcome} (hl : MayOut w ⟨Φ, l⟩ (.val v))
      (hv : v.asList? = some ts) (ht : ts.getLast? = some t) (h : Forces M t rt o) :
      AStepOwn w M ⟨Φ, .last l⟩ (⟨Φ, l⟩ :: rt) o
  | found {M : Memo} {Φ : Frame} {l cond : Expr} {v : Value} {ts : List Thunk} {k : Nat}
      {t : Thunk} {rt : List Place} {o : Outcome} (hl : MayOut w ⟨Φ, l⟩ (.val v))
      (hv : v.asList? = some ts) (ht : ts[k]? = some t)
      (hf : ∀ k' t', k' < k → ts[k']? = some t' →
        MayOut w ⟨Φ.extend (.find l cond) t' (k' + 1), cond⟩ (.val (.bool false)))
      (hc : MayOut w ⟨Φ.extend (.find l cond) t (k + 1), cond⟩ (.val (.bool true)))
      (h : Forces M t rt o) (hch : ¬ w.Changes ⟨Φ, l⟩) :
      AStepOwn w M ⟨Φ, .find l cond⟩
        ((⟨Φ, l⟩ :: elementPlaces (.find l cond) Φ (ts.take (k + 1)) cond) ++ rt) o
  | keys {M : Memo} {Φ : Frame} {x l : Expr} {b : Bool} {v : Value} {ts : List Thunk}
      {rs : List Place} {os : List Outcome} {o : Outcome}
      (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
      (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) (h : KeysW w ts rs os)
      (ho : strict os (keyedOut w.ctx Φ b) = some o) :
      AStepOwn w M ⟨Φ, x⟩ (⟨Φ, l⟩ :: rs) o

/-- The reads of a place in a world but the global reads at its root: the constructors of `MayRead'`,
each as it is, with `step` over `AStepOwn`, so with no `AStep.openReads` at the root. -/
inductive MayReadOwn (w : World) : Place → Place → Prop where
  | step {π ρ : Place} {M : Memo} {rs : List Place} {o : Outcome} (h : AStepOwn w M π rs o)
      (hr : ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') (hρ : ρ ∈ rs) : MayReadOwn w π ρ
  | listOf {Φ : Frame} {e l b : Expr} (hb : e.bodyOp? = some (l, b)) (hc : w.Changes ⟨Φ, l⟩) :
      MayReadOwn w ⟨Φ, e⟩ ⟨Φ, l⟩
  | body {Φ : Frame} {e l b : Expr} {o₁ : Outcome} (hb : e.bodyOp? = some (l, b))
      (h₁ : MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent) :
      MayReadOwn w ⟨Φ, e⟩ ⟨Φ.extend e (.pending l Φ) 0, b⟩
  | element {Φ : Frame} {k : Nat} {l : Expr} {Ψ : Frame} {op e : Expr} {Ψ' : Frame}
      (hk : Φ.bound[k]? = some ((.pending l Ψ, 0), op)) (ht : ElemFrom w ⟨Ψ, l⟩ (.pending e Ψ')) :
      MayReadOwn w ⟨Φ, .binder k⟩ ⟨Ψ', e⟩
  | pick {Φ : Frame} {x l e : Expr} {Ψ' : Frame} {o₁ : Outcome} (hx : x.picksFrom? = some l)
      (h₁ : MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent) (ht : ElemFrom w ⟨Φ, l⟩ (.pending e Ψ')) :
      MayReadOwn w ⟨Φ, x⟩ ⟨Ψ', e⟩
  | keyElem {Φ : Frame} {x l e : Expr} {Ψ' : Frame} {o₁ : Outcome}
      (hx : x = .unique l ∨ x = .index l) (h₁ : MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent)
      (ht : ElemFrom w ⟨Φ, l⟩ (.pending e Ψ')) : MayReadOwn w ⟨Φ, x⟩ ⟨Ψ', e⟩
  | keyPlace {Φ : Frame} {x l : Expr} {o₁ : Outcome} {t : Thunk} {j : Instance} {ps : List Place}
      {ρ : Place} (hx : x = .unique l ∨ x = .index l) (h₁ : MayOut w ⟨Φ, l⟩ o₁)
      (hp : o₁.HasPresent) (ht : ElemFrom w ⟨Φ, l⟩ t) (hj : ForceOut w t (.val (.inst j)))
      (hk : keyPlaces w.ctx.prog j = some ps) (hρ : ρ ∈ ps) : MayReadOwn w ⟨Φ, x⟩ ρ
  | supplied {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition} {m : MemberDecl}
      {rv : ReqVal} {f : Key × Nat × Nat × Int} {rs : List Place} {ρ : Place}
      (hb : Φ.instance.argument l = none)
      (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
      (hr : w.ctx.req (Φ.keyOf l) = some rv) (hsh : Shape w.ctx Φ.instance.definition l m.ty rv)
      (hf : rv.Names f) (hu : UnitReads w f rs) (hρ : ρ ∈ rs) :
      MayReadOwn w ⟨Φ, .given l fb⟩ ρ

/-- A record is exact for a place of a world: its rep is `top` exactly when the place may have a
`present` source; `single r` exactly when its outcomes are `val r`, `r` rigid; `plain f p` when
it has no `present` source, no rigid value, and a violation exactly when `f`; its lists are those of
`ARep.Lists`, and the parts of `top` hold no list (`Parts::at_top`: the lists of a `top` place are
its family); its instances and other non-rigid values those of its parts; its elements are its
thunks and the ready elements of the lists of its `families`, which may have a `present` source;
its reads are `reads` and, when `global`, the global reads; `global` exactly when the place reads
them; every place of `reads` is read by a rule other than `AStep.openReads` (`MayReadOwn`); and
every ready element of the place is a rigid value or a value that a thunk of `elems` may force to,
so that forcing the thunks of `elems` gives every value that is not rigid of an element of the
place (`by_elements` forces only `elems`); and every place of `families` is reached from the place by
reads other than `AStep.openReads` (`MayReadOwn`), so that a renaming of the keys of a region keeps
the families of a place of the region in the region. -/
structure ARec.Rep (w : World) (π : Place) (a : ARec) : Prop where
  top : (∃ p, a.rep = .top p) ↔ MayBePresent w π
  single : ∀ r, a.rep = .single r → r.Rigid ∧ ∀ o, MayOut w π o ↔ o = .val r
  plain : ∀ f p, a.rep = .plain f p →
    (∀ v, v.Rigid → ¬ MayOut w π (.val v)) ∧ ((∃ o, MayOut w π o ∧ o.NoValue) ↔ f = true)
  lists : ∀ v, v.IsListLike → (MayOut w π (.val v) ↔ a.rep.Lists w π v)
  listsLike : ∀ v ∈ a.rep.parts.lists, v.IsListLike
  topLists : ∀ p, a.rep = .top p → p.lists = []
  insts : ∀ j, MayOut w π (.val (.inst j)) ↔ j ∈ a.rep.parts.insts
  other : ∀ v, ¬ v.Rigid → ¬ v.IsListLike → (∀ j, v ≠ .inst j) →
    (MayOut w π (.val v) ↔ v ∈ a.rep.parts.other)
  otherKind : ∀ v ∈ a.rep.parts.other, ¬ v.Rigid ∧ ¬ v.IsListLike ∧ ∀ j, v ≠ .inst j
  elems : ∀ t, ElemFrom w π t ↔ t ∈ a.elems ∨ ∃ σ ∈ a.families, ReadyOf w σ t
  families : ∀ σ ∈ a.families, MayBePresent w σ
  reads : ∀ ρ, MayRead' w π ρ ↔ ρ ∈ a.reads ∨ (a.global = true ∧ OpenRead w π ρ)
  global : a.global = true ↔ OpenGiven w π
  readsOwn : ∀ ρ ∈ a.reads, MayReadOwn w π ρ
  readyCovered : ∀ x, ElemFrom w π (.ready x) → x.Rigid ∨ ∃ t ∈ a.elems, ForceOut w t (.val x)
  familiesRead : ∀ σ ∈ a.families, Relation.ReflTransGen (MayReadOwn w) π σ

/-- Every record of a table is exact for its place. -/
def ATable.Rep (w : World) (t : ATable) : Prop := ∀ e ∈ t, ARec.Rep w e.1 e.2

/-! ## The decisions of L.5, over one concrete list -/

/-- The rep may have an outcome that is not the boolean `b` (`GetJunction.next`, `Finds.other`). -/
def ARep.mayNot (b : Bool) : ARep → Bool
  | .top _ => true
  | .single (.bool x) => x != b
  | .single _ => true
  | .plain f p => f || !p.isEmpty

/-- The rep may be the boolean `b`. -/
def ARep.mayBool (b : Bool) : ARep → Bool
  | .top _ => true
  | .single (.bool x) => x == b
  | _ => false

/-- The rep may be a violation (`Finds.other`). -/
def ARep.mayViolation : ARep → Bool
  | .top _ => true
  | .single _ => false
  | .plain f _ => f

/-- A junction over conditions with these reps, in order, may complete (`GetJunction`): the end is
reached, or a condition may be the absorbing boolean, or it may be another outcome and the rest may
complete. A condition with no outcome ends every witness that reaches it. -/
def junctionCompletes (absorbing : Bool) : List ARep → Bool
  | [] => true
  | r :: rs => r.mayBool absorbing || (r.mayNot absorbing && junctionCompletes absorbing rs)

/-- How many conditions of `any` (absorbing `true`) or `all` (absorbing `false`) may be read, given
the reps of the conditions of the elements in order: a condition is read in a witness that
completes, so the first when the junction may complete, and each next one while every earlier one
may be non-absorbing and the rest may complete. -/
def junctionReads (absorbing : Bool) : List ARep → Nat
  | [] => 0
  | r :: rs =>
    if junctionCompletes absorbing (r :: rs) then
      1 + (if r.mayNot absorbing then junctionReads absorbing rs else 0)
    else 0

/-- A `find` over conditions with these reps, and for each element whether it may be forced (a
ready thunk, or a pending one whose place may have an outcome: `Forces`), may complete (`Finds`):
the end is reached (`nil`), or a condition may be `true` and its element forced (`isTrue`), or it
may be a violation (`other`), or it may be `false` and the rest may complete (`isFalse`). A
condition with no outcome, or with only values that are no boolean, ends every witness that reaches
it. -/
def findCompletes : List ARep → List Bool → Bool
  | r :: rs, f :: fs =>
    (r.mayBool true && f) || r.mayViolation || (r.mayBool false && findCompletes rs fs)
  | _, _ => true

/-- How many conditions of `find` may be read, given the reps of the conditions and whether each
element may be forced: a condition is read in a witness that completes, so the first when the
`find` may complete, and each next one while every earlier one may be `false` and the rest may
complete. -/
def findReads : List ARep → List Bool → Nat
  | r :: rs, f :: fs =>
    if findCompletes (r :: rs) (f :: fs) then
      1 + (if r.mayBool false then findReads rs fs else 0)
    else 0
  | _, _ => 0

/-- The element at the position `k` (from 0) may be found (`AStep.found`, `ElemFrom.found`): every
earlier condition may be `false`, its own may be `true`, and it may be forced (`forced`, as for
`findCompletes`). -/
def foundAt (reps : List ARep) (forced : List Bool) (k : Nat) : Bool :=
  ((reps.take k).all (ARep.mayBool false)) && (match reps[k]?, forced[k]? with
    | some r, some f => r.mayBool true && f
    | _, _ => false)

deriving instance DecidableEq for Sc

/-- `partMatches`, decided: a range contains the scalar, any other part is it. -/
def partMatchesB (part : Value) (x : Sc) : Bool :=
  match part with
  | .range lo hi =>
    match scOf lo, scOf hi with
    | some l, some h =>
      (l.cmp x == some .lt || l.cmp x == some .eq) && x.cmp h == some .lt
    | _, _ => false
  | v => scOf v == some x

/-- The scalar that a free key place tries against its parts: a point part's scalar, if there is
one, else the greatest lower end of its range parts (design L.5). -/
def freeCandidate (parts : List Value) : Option Sc :=
  match parts.find? (fun v => match v with | .range _ _ => false | _ => true) with
  | some v => scOf v
  | none =>
    parts.foldl (fun acc v => match v with
      | .range lo _ =>
        match acc, scOf lo with
        | none, some l => some l
        | some a, some l => if a.cmp l == some .lt then some l else some a
        | a, none => a
      | _ => acc) none

/-- One key place, with the parts of a row's key read at it, may match: its one scalar matches every
part (`single`), some scalar does (`top`, decided by `freeCandidate`), or it has no value. A place
with no part matches. -/
def placeMatches (r : ARep) (parts : List Value) : Bool :=
  match r with
  | .top _ =>
    parts.isEmpty || (match freeCandidate parts with
      | some x => parts.all (partMatchesB · x)
      | none => false)
  | .single v =>
    match scOf v with
    | some x => parts.all (partMatchesB · x)
    | none => false
  | .plain _ _ => false

/-- A row of a concrete table, with its key parts, may be what `lookup` gives (design L.5): every
distinct key place (by its index `g` among the distinct places, with its rep) matches the parts of
the key at the positions it is read at. `keys` lists, per position, the index of its place. -/
def lookupRow (places : List ARep) (keys : List Nat) (parts : List Value) : Bool :=
  keys.length == parts.length &&
    (places.zipIdx.all fun p =>
      placeMatches p.1 ((keys.zip parts).filterMap fun kp => if kp.1 == p.2 then some kp.2 else none))

end Lemma.Ir
