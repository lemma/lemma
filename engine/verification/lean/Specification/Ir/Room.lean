module
public import Specification.Ir.Static
public import Specification.Ir.Hnf

/-! The room of `query` and `must`: a static count of what the query may hold, per occurrence of the
program, and the bytes of the vectors of its run. Planning rejects a program whose room passes
`roomCap`, as it rejects one whose bound passes the limits. The program part depends on no request;
what a request supplies is counted once against the request's own cap (`reqCap`).

A count bounds the record of a place: its values, the instances that the elements of its lists may
force to, its element thunks, its families, the instances that one element may force to, and the
families of the place of one element. Supplied data count one: they stay unknown. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Room

/-- Bounds on the record of a place: `v` its values (the rigid value of a single record, the lists,
tables, instances and other values of its parts), `ei` the instances that the elements of its lists
may force to, `el` its element thunks, `fa` its families (its own place, and the families of every
place whose value or elements flow into it: `Place.Flows`, the members a projection reads, the
elements a binder or a pick takes, the fallback of a `given`), `ee` the instances that one element
of its lists may force to, `fe` the families of the place of one element of its lists. -/
structure Cnt where
  v : Nat
  ei : Nat
  el : Nat
  fa : Nat
  ee : Nat
  fe : Nat

def Cnt.zero : Cnt := ⟨0, 0, 0, 0, 0, 0⟩
def Cnt.one : Cnt := ⟨1, 0, 0, 0, 0, 0⟩
def Cnt.add (x y : Cnt) : Cnt :=
  ⟨x.v + y.v, x.ei + y.ei, x.el + y.el, x.fa + y.fa, max x.ee y.ee, max x.fe y.fe⟩
def Cnt.sup (x y : Cnt) : Cnt :=
  ⟨max x.v y.v, max x.ei y.ei, max x.el y.el, max x.fa y.fa, max x.ee y.ee, max x.fe y.fe⟩
/-- `k` records of the count `x`: one element of a list of one of them forces to at most `x.ee`,
and its place has at most `x.fe` families. -/
def Cnt.scale (k : Nat) (x : Cnt) : Cnt := ⟨k * x.v, k * x.ei, k * x.el, k * x.fa, x.ee, x.fe⟩
/-- A count with the place itself among its families. -/
def Cnt.own (x : Cnt) : Cnt := ⟨x.v, x.ei, x.el, x.fa + 1, x.ee, x.fe⟩

/-- The greatest of counts, part by part. -/
def Cnt.supL (xs : List Cnt) : Cnt := xs.foldr Cnt.sup Cnt.zero

/-- The greatest of the counts of a finite set, part by part. -/
def Cnt.supOver (s : Finset Nat) (f : Nat → Cnt) : Cnt :=
  ⟨s.sup fun x => (f x).v, s.sup fun x => (f x).ei, s.sup fun x => (f x).el,
    s.sup fun x => (f x).fa, s.sup fun x => (f x).ee, s.sup fun x => (f x).fe⟩

/-- The world constant of `must` (accepting), at least that of `query` (widening, 1). -/
def Cm : Nat := 3

/-- A bound on the length of every list or table of a good place whose evidence is `a`: its length,
and one for the list `[row0]` of a supplied list of rows. -/
def len (a : Ann) : Nat := a.length + 1

/-- A supplied `given` of the member `l` of `d`: a list of rows or of instances of one definition
holds at most `N` request rows and the row at the position `0`, each one instance. -/
def supplied (P : Program) (N d l : Nat) : Cnt :=
  match P.memberTy d l with
  | some (.list (.row _)) => ⟨1, N + 1, N + 1, 1, 1, 0⟩
  | some (.list (.inst s)) => if s.card = 1 then ⟨1, N + 1, N + 1, 1, 1, 0⟩ else Cnt.one
  | _ => Cnt.one

/-- The element of the list `[row0]` that a supplied list of rows, or of instances of one
definition, holds while a request may still supply it (`AStep.supplied`): one element, of one
instance. In the world of `must` every member key may be supplied, so a `given` with a fallback
holds it together with the elements of its fallback (`ElemFrom.fallback`). -/
def rowZero (P : Program) (d l : Nat) : Cnt :=
  match P.memberTy d l with
  | some (.list (.row _)) => ⟨0, 1, 1, 0, 1, 0⟩
  | some (.list (.inst s)) => if s.card = 1 then ⟨0, 1, 1, 0, 1, 0⟩ else Cnt.zero
  | _ => Cnt.zero

/-- What the counts of an expression read: its definition, the counts of the operands of the
enclosing list operators (innermost first), the counts of members of a lower rank (`low`), of members
one row deeper (`row`), and of the arguments that bind a member (`arg`). -/
structure Env where
  d : Nat
  ops : List Cnt
  low : Nat → Nat → Cnt
  row : Nat → Nat → Cnt
  arg : Nat → Nat → Cnt

def Env.push (E : Env) (c : Cnt) : Env := { E with ops := c :: E.ops }

/-- The count of the member `l` of the definitions `s` that a projection with the evidence `a`
reads: from `low` when the member has a lower rank, from `row` otherwise. -/
noncomputable def projCnt (A : Annotations) (E : Env) (l : Nat) (s : Finset Nat) (a : Ann) : Cnt :=
  Cnt.supOver s fun dd => if (A.member dd l).rank < a.rank then E.low dd l else E.row dd l

/-- The count of an expression with its evidence, with fuel (`cntB` gives enough). `kid i` is the
count of the part `i`; the body of `map` and of `product` is counted with the operand pushed. `conc`
counts a place whose enclosing list operators are all at a position other than `0`: a binder there
is one element, which forces to at most `ee` instances and whose place has at most `fe` families;
otherwise it is the unknown element (`ei`, and the families of the places of the `el` elements). A
`map` whose operand may change has one element, its body at the unknown element (`ElemFrom.map`),
so its body is counted abstractly too (`bodyA`): with `conc` its `binder 0` is any element of any
list of the operand. A `product` holds the families of its body at each position of each list of
its operand, or at the unknown element when its operand may change (`bodyA`). Every place holds its
own place among its families (`fa`), and the families of the places whose value or elements flow
into it. -/
noncomputable def cntF (P : Program) (A : Annotations) (N : Nat) (conc : Bool) :
    Nat → Env → Expr → Ann → Cnt
  | 0, _, _, _ => Cnt.zero
  | k + 1, E, e, a =>
    let kid : Nat → Cnt := fun i =>
      match e.parts[i]? with
      | some p => cntF P A N conc k E p (a.parts.getD i default)
      | none => Cnt.zero
    match e with
    | .list es _ =>
      ⟨1, ((List.range es.length).map fun i => (kid i).v).sum, es.length, 1,
        ((List.range es.length).map fun i => (kid i).v).foldr max 0,
        ((List.range es.length).map fun i => (kid i).fa).foldr max 0⟩
    | .append _ _ =>
      ⟨1, (kid 0).ei + (kid 1).ei, (kid 0).el + (kid 1).el, (kid 0).fa + (kid 1).fa + 1,
        max (kid 0).ee (kid 1).ee, max (kid 0).fe (kid 1).fe⟩
    | .map _ b =>
      let al := a.parts.getD 0 default
      let body := cntF P A N conc k (E.push (kid 0)) b (a.parts.getD 1 default)
      let bodyA := cntF P A N false k (E.push (kid 0)) b (a.parts.getD 1 default)
      ⟨1, max (len al * body.v) bodyA.v, len al, 1, max body.v bodyA.v, max body.fa bodyA.fa⟩
    | .product _ b =>
      let al := a.parts.getD 0 default
      let body := cntF P A N conc k (E.push (kid 0)) b (a.parts.getD 1 default)
      let bodyA := cntF P A N false k (E.push (kid 0)) b (a.parts.getD 1 default)
      ⟨1, 0, 0, 1 + max ((kid 0).v * len al * body.fa) bodyA.fa, 0, 0⟩
    | .filter _ _ | .sort _ _ _ | .top _ _ | .index _ =>
      ⟨1, (kid 0).ei, (kid 0).el, (kid 0).fa + 1, (kid 0).ee, (kid 0).fe⟩
    | .first _ | .last _ | .find _ _ | .lookup _ _ =>
      ⟨1 + (kid 0).ei, 0, 0, 1 + (kid 0).el * (kid 0).fe, 0, 0⟩
    | .choose _ bs _ =>
      (((List.range bs.length).map fun i => kid (2 * i + 2)).foldl Cnt.add (kid 0)).own
    | .name l => (E.low E.d l).own
    | .binder j =>
      ⟨1 + (if conc then (E.ops.getD j Cnt.zero).ee else (E.ops.getD j Cnt.zero).ei), 0, 0,
        1 + (if conc then (E.ops.getD j Cnt.zero).fe
          else (E.ops.getD j Cnt.zero).el * (E.ops.getD j Cnt.zero).fe), 0, 0⟩
    | .given l fb =>
      let c := Cnt.sup (Cnt.sup (match fb with
        | some _ => Cnt.add (kid 0) (rowZero P E.d l)
        | none => Cnt.zero) (E.arg E.d l)) (supplied P N E.d l)
      ⟨max c.v 1, c.ei, c.el, c.fa + 1, c.ee, c.fe⟩
    | .project _ l s _ => (Cnt.sup (Cnt.scale (kid 0).v (projCnt A E l s a)) Cnt.one).own
    | .range _ _ => ⟨1, 0, 0, (kid 0).fa + (kid 1).fa + 1, 0, 0⟩
    | .lower _ | .upper _ => ⟨1, 0, 0, (kid 0).fa + 1, 0, 0⟩
    | _ => ⟨1, 0, 0, 1, 0, 0⟩

/-- The count of an expression with its evidence in an environment, abstract (`false`) or concrete
(`true`). -/
noncomputable def cntB (P : Program) (A : Annotations) (N : Nat) (conc : Bool) (E : Env) (e : Expr)
    (a : Ann) : Cnt :=
  cntF P A N conc (SizeOf.sizeOf e + 1) E e a

/-- The count of an expression with its evidence in an environment. -/
noncomputable def cnt (P : Program) (A : Annotations) (N : Nat) (E : Env) (e : Expr) (a : Ann) : Cnt :=
  cntB P A N false E e a

/-- Every occurrence of an expression and of its parts, with its environment, by fuel: the body of
a list operator has the count of its operand pushed (the parts as `Expr.children` gives them). -/
noncomputable def occEF (P : Program) (A : Annotations) (N : Nat) :
    Nat → Env → Expr → Ann → List (Env × Expr × Ann)
  | 0, _, _, _ => []
  | k + 1, E, e, a =>
    (E, e, a) ::
      match e.bodyOp? with
      | some _ =>
        match e.parts, a.parts with
        | [l, body], [al, ab] =>
          occEF P A N k E l al ++ occEF P A N k (E.push (cnt P A N E l al)) body ab
        | ps, as => (ps.zip as).flatMap fun p => occEF P A N k E p.1 p.2
      | none => (e.parts.zip a.parts).flatMap fun p => occEF P A N k E p.1 p.2

/-- Every occurrence of an expression and of its parts, with its environment. -/
noncomputable def occE (P : Program) (A : Annotations) (N : Nat) (E : Env) (e : Expr) (a : Ann) :
    List (Env × Expr × Ann) :=
  occEF P A N (SizeOf.sizeOf e + 1) E e a

/-- The greatest count, over every argument `(l, x)` of every application of `d` in every root, of
`x` in the environment of that occurrence (its definition, its operands), the members read from
`M`. An argument has a lower rank than the `given` it binds, and holds no `given`. -/
noncomputable def argCnt (P : Program) (A : Annotations) (N : Nat) (M : Nat → Nat → Cnt)
    (d l : Nat) : Cnt :=
  Cnt.supL ((P.definitions.zipIdx).map fun p => Cnt.supL ((p.1.roots A p.2).map fun r =>
    Cnt.supL ((occE P A N ({ d := p.2, ops := [], low := M, row := M, arg := M } : Env) r.1 r.2).map fun o =>
      match o.2.1 with
      | .apply f _ args =>
        if f = d then
          Cnt.supL (((args.zip o.2.2.parts).filter fun x => x.1.1 = l).map fun x =>
            cnt P A N o.1 x.1.2 x.2)
        else Cnt.zero
      | _ => Cnt.zero)))

/-- The counts of the member `l` of `d` with `n` rows left, by well-founded recursion on the rank
of its evidence, the rows left and its layer. It reads the members of a lower rank with `N + 1` rows
left (`low`, and the arguments), those of its rank and a lower layer with `n` (`low`: the members
below it, `Ann.Below`),
and those of a rank not above it with `n - 1` (`row`, none at `n = 0`); any other member it reads is
zero. On a ranking (`RankedProgram`) a member reads no other. -/
noncomputable def mc (P : Program) (A : Annotations) (N n d l : Nat) : Cnt :=
  let E : Env :=
    { d := d
      ops := []
      low := fun dd l' =>
        if h : (A.member dd l').Below (A.member d l) then
          mc P A N (if (A.member dd l').rank < (A.member d l).rank then N + 1 else n) dd l'
        else Cnt.zero
      row := fun dd l' =>
        if h : 0 < n ∧ (A.member dd l').rank ≤ (A.member d l).rank then mc P A N (n - 1) dd l'
        else Cnt.zero
      arg := argCnt P A N fun dd l' =>
        if h : (A.member dd l').rank < (A.member d l).rank then mc P A N (N + 1) dd l'
        else Cnt.zero }
  match (P.definitions[d]?).bind (·.member l) with
  | some m => cnt P A N E m.expr (A.member d l)
  | none => Cnt.zero
termination_by ((A.member d l).rank, n, (A.member d l).layer)
decreasing_by
  · by_cases hr : (A.member dd l').rank < (A.member d l).rank
    · exact Prod.Lex.left _ _ hr
    · rcases h with h | h
      · exact absurd h hr
      · simp only [hr, ↓reduceDIte]
        rw [h.1]
        exact Prod.Lex.right _ (Prod.Lex.right _ h.2)
  · rcases Nat.lt_or_eq_of_le h.2 with hr | hr
    · exact Prod.Lex.left _ _ hr
    · rw [hr]
      exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
  · exact Prod.Lex.left _ _ h

/-- The counts of a member. -/
noncomputable def member (P : Program) (A : Annotations) (N d l : Nat) : Cnt :=
  mc P A N (N + 1) d l

/-- The environment of a root of `d`. -/
noncomputable def rootEnv (P : Program) (A : Annotations) (N d : Nat) : Env :=
  { d := d, ops := [], low := member P A N, row := member P A N, arg := argCnt P A N (member P A N) }

/-- Every sub-occurrence of every root, with its definition and its environment. -/
noncomputable def allOcc (P : Program) (A : Annotations) (N : Nat) : List (Nat × Env × Expr × Ann) :=
  (P.definitions.zipIdx).flatMap fun p => (p.1.roots A p.2).flatMap fun r =>
    (occE P A N (rootEnv P A N p.2) r.1 r.2).map fun o => (p.2, o)

/-- The greatest of a quantity over every sub-occurrence of every root. -/
noncomputable def maxOcc (P : Program) (A : Annotations) (N : Nat) (q : Env → Expr → Ann → Nat) :
    Nat :=
  ((allOcc P A N).map fun o => q o.2.1 o.2.2.1 o.2.2.2).foldr max 0

noncomputable def vmax (P : Program) (A : Annotations) (N : Nat) : Nat :=
  maxOcc P A N fun E e a => (cnt P A N E e a).v
noncomputable def eimax (P : Program) (A : Annotations) (N : Nat) : Nat :=
  maxOcc P A N fun E e a => (cnt P A N E e a).ei
noncomputable def elmax (P : Program) (A : Annotations) (N : Nat) : Nat :=
  maxOcc P A N fun E e a => (cnt P A N E e a).el
noncomputable def famax (P : Program) (A : Annotations) (N : Nat) : Nat :=
  maxOcc P A N fun E e a => (cnt P A N E e a).fa

/-- The count of the part `i` of an expression, abstract or concrete. -/
noncomputable def kidCnt (P : Program) (A : Annotations) (N : Nat) (conc : Bool) (E : Env) (e : Expr)
    (a : Ann) (i : Nat) : Cnt :=
  match e.parts[i]? with
  | some p => cntB P A N conc E p (a.parts.getD i default)
  | none => Cnt.zero

/-- The most keys of a definition. -/
def κ (P : Program) : Nat := (P.definitions.map (·.key.length)).foldr max 0

/-- The units of the program: the rows of its tables. -/
def U (P : Program) : Nat := (P.definitions.map fun D => (D.tables.map (·.rows.length)).sum).sum

/-- The leaves of one search at a place of the occurrence (`and` and `or` are a scan: none; the
reads of a supplied amount are a scan per factor, R2: one leaf per witness of the `given`). A
projection branches over the instances of its operand, and for each over the witnesses of the
member it reads. -/
noncomputable def Λ (P : Program) (A : Annotations) (N : Nat) (conc : Bool) (E : Env) (e : Expr)
    (a : Ann) : Nat :=
  let kid := kidCnt P A N conc E e a
  match e with
  | .and _ | .or _ => 0
  | .choose _ bs _ =>
    ((List.range bs.length).map fun i => 4 + (kid (2 * i + 2)).v).sum + 3 + (kid 0).v
  | .unit fs => ((List.range fs.length).map fun j => 1 + (kid j).v).prod
  | .name _ | .binder _ | .given _ _ => 1 + (cntB P A N conc E e a).v
  | .project _ l s _ => 1 + (kid 0).v * (1 + (projCnt A E l s a).v)
  | .first _ | .last _ => 2 + (cntB P A N conc E e a).v
  | _ => 1

/-! ## The reads of a supplied value -/

/-- The applications in the expressions of a definition. -/
noncomputable def appsOf (P : Program) (A : Annotations) (d : Nat) : Nat :=
  match P.definitions[d]? with
  | some D => ((D.occs A d 0).filter fun o => o.1 matches .apply _ _ _).length
  | none => 0

/-- The given members of `q` that are lists of rows or of instances of one definition: the lists
whose rows a path may pass (`Evidence.site`). -/
noncomputable def rowLists (P : Program) (q : Nat) : Nat :=
  match P.definitions[q]? with
  | some D => (D.members.filter fun m =>
      decide (∃ dd, m.expr.IsGiven ∧ (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)))).length
  | none => 0

/-- The given members of `q` that are lists of rows or of instances of `dd`: each makes the roots
of instances of `dd` that a request supplies. -/
noncomputable def rowMembers (P : Program) (q dd : Nat) : Nat :=
  match P.definitions[q]? with
  | some D => (D.members.filter fun m =>
      decide (m.expr.IsGiven ∧ (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)))).length
  | none => 0

/-- The occurrences of applications from `p` to `g`. Each may extend a site once. -/
noncomputable def siteApps (P : Program) (A : Annotations) (p g : Nat) : Nat :=
  match P.definitions[p]? with
  | none => 0
  | some D => ((D.occs A p 0).filterMap fun o => match o.1 with
      | .apply f _ _ => some f
      | _ => none).count g

/-- All children of the parent instances, counted once per edge (including sibling row labels
with the same target definition). -/
def siteChildren (n : Nat) (edges : Nat → Nat → Nat) (parents : Nat → Nat) (g : Nat) : Nat :=
  ((List.range n).map fun p => edges p g * parents p).sum

/-- The new rows and the applications reached from them. Applications are acyclic. -/
def siteApplications (n : Nat) (apps : Nat → Nat → Nat) (seeds : Nat → Nat) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | k + 1 => fun g => seeds g + siteChildren n apps (siteApplications n apps seeds k) g

/-- All concrete sites, and the sites with at most `k` unknown rows. Split a nonconcrete
path at its last zero. The preceding instance contributes one zero row per row member,
and the suffix consists entirely of applications. -/
noncomputable def siteLayers (P : Program) (A : Annotations) (N : Nat) : Nat → Nat → Nat
  | 0 => P.framesOf A N
  | k + 1 => fun g => P.framesOf A N g +
      siteApplications P.definitions.length (siteApps P A)
        (siteChildren P.definitions.length (rowMembers P) (siteLayers P A N k)) P.definitions.length g

/-- The site instances before canonicalization. Every unknown row consumes a row of the limit. -/
noncomputable def siteFrames (P : Program) (A : Annotations) (N : Nat) := siteLayers P A N N

/-- The places that the paths of supplied amounts may read (`InstanceAt`, `PathRead`): in every
instance of every definition, the place of each of its applications and the list of each of its
row members. -/
noncomputable def pathPlaces (P : Program) (A : Annotations) (N : Nat) : Nat :=
  ((List.range P.definitions.length).map fun q =>
    siteFrames P A N q * (appsOf P A q + rowLists P q)).sum

/-- The size places of the units that an amount of the shape of the member `l` of `d` may name
(`Hnf.nameableUnits`), one in every instance of the definition of each. -/
noncomputable def unitPlaces (P : Program) (A : Annotations) (N d l : Nat) : Nat :=
  ((Hnf.nameableUnits P A d l).map fun x => siteFrames P A N x.1).sum

/-- The distinct places that reading a supplied value of the member `l` of `d` may read
(`ReadsSup`): an amount reads the places on the path of each unit it names and the size of the
unit in its instance (`ReadsSup.amount`), also in a range and in a list; a value of another type
reads nothing. -/
noncomputable def supRd (P : Program) (A : Annotations) (N d l : Nat) : Nat :=
  match (P.definitions[d]?).bind (·.member l) with
  | some m => if (Hnf.amountDim m.ty).isSome then unitPlaces P A N d l + pathPlaces P A N else 0
  | none => 0

/-- The shared plan uses the entire supplied read table. An isolated request
uses the same table clipped to the number of eight-cell chunks it admits. -/
class ReadPolicy (P : Program) where
  chunks : Option Nat

instance (priority := low) ReadPolicy.prepared (P : Program) : ReadPolicy P := ⟨none⟩

abbrev ReadPolicy.request (P : Program) (cells : Nat) : ReadPolicy P := ⟨some (cells / 8)⟩

noncomputable abbrev readSupply (P : Program) [policy : ReadPolicy P] (A : Annotations)
    (N d l : Nat) : Nat :=
  match policy.chunks with
  | none => supRd P A N d l
  | some chunks => min (supRd P A N d l) chunks

@[simp] theorem readSupply_prepared (P : Program) (A : Annotations) (N d l : Nat) :
    readSupply P A N d l = supRd P A N d l := rfl

/-- The distinct places one run of the abstract step may read; at a `given`, its argument or its
fallback, or what reading a supplied value may read (`supRd`). -/
noncomputable def rd (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (conc : Bool) (E : Env) (e : Expr)
    (a : Ann) : Nat :=
  let kid := kidCnt P A N conc E e a
  let al := a.parts.getD 0 default
  match e with
  | .boolean _ | .number _ | .text _ | .self | .apply _ _ _ | .list _ _ => 0
  | .name _ | .binder _ | .sizeOf _ _ | .map _ _ => 1
  | .given l _ => max 1 (readSupply P A N E.d l)
  | .project _ _ _ _ => 1 + (kid 0).v
  | .unit fs => fs.length + ((List.range fs.length).map fun j => (kid j).v).sum
  | .prim _ _ | .violate _ _ _ | .range _ _ | .lower _ | .upper _ | .member _ _ | .and _ | .or _
  | .choose _ _ _ => e.parts.length
  | .append _ _ | .top _ _ | .first _ | .last _ => 2
  | .filter _ _ | .sort _ _ _ | .sum _ _ _ | .product _ _ | .any _ _ | .all _ _ => 1 + len al
  | .find _ _ => 1 + 2 * len al
  | .unique _ | .index _ => 1 + len al * (1 + κ P)
  | .lookup _ ks => 1 + ks.length

/-- The reads of `rd` per element of the operand of a list operator. -/
def rd1 (P : Program) : Expr → Nat
  | .filter _ _ | .sort _ _ _ | .sum _ _ _ | .product _ _ | .any _ _ | .all _ _ => 1
  | .find _ _ => 2
  | .unique _ | .index _ => 1 + κ P
  | _ => 0

/-- The reads of `rd` that do not depend on the length of the operand. -/
noncomputable def rd0 (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (conc : Bool) (E : Env) (e : Expr)
    (a : Ann) : Nat :=
  match e with
  | .filter _ _ | .sort _ _ _ | .sum _ _ _ | .product _ _ | .any _ _ | .all _ _ | .find _ _
  | .unique _ | .index _ => 1
  | _ => rd P A N conc E e a

/-- The reads of one `step` call (a leaf of the search), the per element reads aside: a projection
reads its operand and one member of one instance, a unit its factors and one size each. -/
noncomputable def rc (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (conc : Bool) (E : Env) (e : Expr)
    (a : Ann) : Nat :=
  match e with
  | .project _ _ _ _ => 2
  | .unit fs => 2 * fs.length
  | _ => rd0 P A N conc E e a

/-- The cells of making an application or a unit, by its shape (`shapeCost`): a path for each
position of the frame and a thunk for each argument, a frame for each factor. -/
def shape (E : Env) : Expr → Nat
  | .apply _ _ args => args.length + E.ops.length
  | .unit fs => fs.length
  | _ => 0

/-- The cells of one `step` call that do not depend on its reads and its length: the step's own 16
and shape, and a frame of the place. A supplied value pays nothing here: it is interned once
(`Hsup`). -/
def s0 (E : Env) (e : Expr) : Nat := 16 + shape E e + 3 * (4 + E.ops.length)

/-! ## Occurrences with their frames and abstract frames -/

/-- For an enclosing list operator: `a` the places of the occurrence at the position `0` of that
operator (the unknown element), `t` the elements of its operand over those places together. -/
structure Abs where
  a : Nat
  t : Nat

/-- An occurrence with its definition, its abstract and concrete environments, its evidence, its
frames `F`, its abstract frames (innermost first), and whether it is an element of a list
expression or the body of a `map` (a producer of elements). -/
structure Occ where
  d : Nat
  W : Env
  C : Env
  e : Expr
  a : Ann
  F : Nat
  abs : List Abs
  prod : Bool

/-- Every occurrence of an expression and of its parts, by fuel. The body of a list operator has the
counts of its operand pushed, `al.total + F` frames (`Expr.children`; in a region, `reg`, the
frames of one instance: `F * (len al + 1)`), a new abstract frame of `F` places whose binder is
bound to at most `F * el` elements (the element thunks of the operand in each place, which may
hold the lists of several branches, so not one list's length), and the abstract frames around it
multiplied by the positions of the operand. -/
noncomputable def occWF (P : Program) (A : Annotations) (N : Nat) (reg : Bool) :
    Nat → Nat → Env → Env → List Abs → Bool → Nat → Expr → Ann → List Occ
  | 0, _, _, _, _, _, _, _, _ => []
  | k + 1, d, W, C, xs, pr, F, e, a =>
    (⟨d, W, C, e, a, F, xs, pr⟩ : Occ) ::
      match e.bodyOp?, e.parts, a.parts with
      | some _, [l, body], [al, ab] =>
        let m := len al + 1
        let el := (cnt P A N W l al).el
        let t := F * el
        let Fb := if reg then F * m else al.total + F
        let xs' := (⟨F, t⟩ : Abs) :: xs.map fun x => (⟨x.a * m, x.t * m⟩ : Abs)
        occWF P A N reg k d W C xs false F l al ++
          occWF P A N reg k d (W.push (cnt P A N W l al)) (C.push (cntB P A N true C l al)) xs'
            (e matches .map _ _) Fb body ab
      | _, ps, as => (ps.zip as).flatMap fun p =>
          occWF P A N reg k d W C xs (e matches .list _ _) F p.1 p.2

/-- The occurrences of the roots of `d` with `F` frames each. -/
noncomputable def occD (P : Program) (A : Annotations) (N : Nat) (reg : Bool) (d F : Nat) :
    List Occ :=
  match P.definitions[d]? with
  | some D => (D.roots A d).flatMap fun r =>
      occWF P A N reg (SizeOf.sizeOf r.1 + 1) d (rootEnv P A N d) (rootEnv P A N d) [] false F r.1 r.2
  | none => []

/-- The occurrences of the program with `Fr d` frames for a root of `d`. -/
noncomputable def occW (P : Program) (A : Annotations) (N : Nat) (reg : Bool) (Fr : Nat → Nat) :
    List Occ :=
  (List.range P.definitions.length).flatMap fun d => occD P A N reg d (Fr d)

/-- The places that check the size of a unit with `Fr d` frames for `d`. -/
def sized (P : Program) (Fr : Nat → Nat) : Nat :=
  ((P.definitions.zipIdx).map fun p => Fr p.2 * (p.1.tables.map fun t => t.rows.length).sum).sum

namespace Occ

variable (P : Program) [policy : ReadPolicy P] (A : Annotations) (N : Nat) (reg : Bool) (o : Occ)

/-- The evidence of the operand. -/
def al : Ann := o.a.parts.getD 0 default

/-- The abstract places: at the position `0` of some enclosing list operator. -/
def sa : Nat := (o.abs.map (·.a)).sum

/-- The lengths of the operand over the places together, one each for `[row0]`. -/
def L : Nat := if reg then o.F * len o.al else o.al.total + o.F

/-- The lengths of the occurrence over the places together. -/
def R : Nat := if reg then o.F * len o.a else o.a.total + o.F

noncomputable def kidW (i : Nat) : Cnt := kidCnt P A N false o.W o.e o.a i
noncomputable def kidC (i : Nat) : Cnt := kidCnt P A N true o.C o.e o.a i

/-- The reads over every place, the abstract ones counted again by `rdW`. -/
noncomputable def rdC : Nat := o.F * rd0 P A N true o.C o.e o.a + rd1 P o.e * o.L reg
noncomputable def rcC : Nat := o.F * rc P A N true o.C o.e o.a + rd1 P o.e * o.L reg
/-- The reads at one abstract place. -/
noncomputable def rdW : Nat := rd0 P A N false o.W o.e o.a + rd1 P o.e * len o.al
noncomputable def rcW : Nat := rc P A N false o.W o.e o.a + rd1 P o.e * len o.al

/-- The element thunks of the operand over the places together: at each place those of `cnt`, which
counts the lists of every branch a place may hold (in the world of `query` a `choose` whose
condition is not known holds them all), so not one list's length. -/
noncomputable def elS : Nat := o.F * (o.kidW P A N 0).el

/-- The elements a binder `j` is bound to over the places together. -/
def absT (j : Nat) : Nat := ((o.abs[j]?).map (·.t)).getD 0

/-- The frames of the key places that `key_rules` reads at the places of the occurrence: one
member frame per instance an element may force to and per key member. -/
noncomputable def keyFrames : Nat :=
  match o.e with
  | .unique _ | .index _ => o.F * ((o.kidW P A N 0).ei * κ P)
  | _ => 0

/-- The query's cells at the places of the occurrence: the steps (the leaves of a search times the
cells of a leaf call, over the concrete places and again over the abstract ones), the witnesses
(three cells and a frame per read), the rules outside the step per place (`16 + ops`: the supplied
outcomes with their violation, the body rules, the keys of a `given`), and the frames of the key
rules. -/
noncomputable def cells : Nat :=
  Λ P A N true o.C o.e o.a * (o.F * s0 o.W o.e + 4 * o.rcC P A N reg + 4 * o.R reg) +
    Λ P A N false o.W o.e o.a * o.sa * (s0 o.W o.e + 4 * o.rcW P A N + 4 * len o.a) +
    3 * (5 + o.W.ops.length) * (o.rdC P A N reg + o.sa * o.rdW P A N) +
    (16 + o.W.ops.length) * o.F + o.keyFrames P A N

/-- The reads of one record: `rd` and the reads of the rules outside the step (the elements of a
binder, the picks, the bodies, the keys). -/
noncomputable def rrOne : Nat :=
  o.rdW P A N +
    (match o.e with
      | .binder j => (o.W.ops.getD j Cnt.zero).el
      | .first _ | .last _ | .find _ _ | .lookup _ _ => (o.kidW P A N 0).el
      | .unique _ | .index _ => (o.kidW P A N 0).el + (o.kidW P A N 0).ei * κ P
      | _ => 0) +
    (if o.e.bodyOp?.isSome then 2 else 0)

/-- The runs of the abstract step at one place of the occurrence: a run ends at a place with no set
yet, which has its set before the next run, and a rule of the record that ends at a place with no
record runs the step again; no place ends a run twice, and each is a place the record reads
(`rrOne`). -/
noncomputable def runs : Nat := 1 + o.rrOne P A N

/-- The reads of the records at the places of the occurrence together. -/
noncomputable def rr : Nat :=
  o.rdC P A N false + o.sa * o.rdW P A N +
    (match o.e with
      | .binder j => o.absT j
      | .first _ | .last _ | .find _ _ | .lookup _ _ => o.elS P A N
      | .unique _ | .index _ => o.elS P A N + o.F * ((o.kidW P A N 0).ei * κ P)
      | _ => 0) +
    (if o.e.bodyOp?.isSome then 2 * o.F else 0)

end Occ

/-- The root occurrence of an expression of `d`. -/
noncomputable def rootOcc (P : Program) (A : Annotations) (N d : Nat) (e : Expr) (a : Ann) : Occ :=
  ⟨d, rootEnv P A N d, rootEnv P A N d, e, a, P.framesOf A N d, [], false⟩

/-- The reads and families of the record of the member `l` of `d`. -/
noncomputable def memRF (P : Program) [ReadPolicy P] (A : Annotations) (N d l : Nat) : Nat :=
  match (P.definitions[d]?).bind (·.member l) with
  | some m =>
    (rootOcc P A N d m.expr (A.member d l)).rrOne P A N +
      (cnt P A N (rootEnv P A N d) m.expr (A.member d l)).fa
  | none => 0

/-- The most reads and families of the record of a member. -/
noncomputable def memMax (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) : Nat :=
  ((P.definitions.zipIdx).flatMap fun p => p.1.members.map fun m => memRF P A N p.2 m.label).foldr
    max 0

/-- The most reads and families of the record of an element: of an element of a list expression
or of the body of a `map`. -/
noncomputable def rrfaE (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) : Nat :=
  ((occW P A N false (P.framesOf A N)).map fun o =>
    if o.prod then o.rrOne P A N + (cnt P A N o.W o.e o.a).fa else 0).foldr max 0

/-- The ids that the places of an occurrence materialize, with their reads and families: the
members of the instances a projection reads, the elements a binder or a pick reads, and the keys and
their rows of `unique` and `index`. -/
noncomputable def Occ.mat (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (o : Occ) : Nat :=
  let e1 := 1 + rrfaE P A N
  match o.e with
  | .project _ l s _ =>
    (o.F * (o.kidC P A N 0).v + o.sa * (o.kidW P A N 0).v) * (1 + s.sup fun dd => memRF P A N dd l)
  | .binder j => o.absT j * e1
  | .first _ | .last _ | .find _ _ | .lookup _ _ => o.elS P A N * e1
  | .unique _ | .index _ =>
    o.elS P A N * e1 + o.F * ((o.kidW P A N 0).ei * κ P) * (1 + memMax P A N)
  | _ => 0

/-- The query's cells at a place that checks the size of a unit (no binder in scope). -/
noncomputable def cellsSize (P : Program) (A : Annotations) (N : Nat) : Nat :=
  Occ.cells P A N false
    ⟨P.root, rootEnv P A N P.root, rootEnv P A N P.root, .sizeOf 0 0, default, 1, [], false⟩

/-- The runs of the abstract step at a place that checks the size of a unit (`runsSize_eq`). -/
noncomputable def runsSize (P : Program) (A : Annotations) (N : Nat) : Nat :=
  Occ.runs P A N
    ⟨P.root, rootEnv P A N P.root, rootEnv P A N P.root, .sizeOf 0 0, default, 1, [], false⟩

/-! ## The rows on a key and the regions of the roots -/

/-- The definitions as fuel for the fixpoints below: a path has at most `N` rows. -/
def depthFuel (P : Program) (N : Nat) : Nat := (N + 1) * (P.definitions.length + 1)

/-- One step of the rows on a key: an application keeps the rows of its scope, a row member adds
one. -/
noncomputable def rhoStep (P : Program) (A : Annotations) (N : Nat) (val : Nat → Nat) (g : Nat) :
    Nat :=
  ((P.definitions.zipIdx).map fun p =>
    max (if (p.1.occs A p.2 0).any (fun o => match o.1 with
          | .apply f _ _ => decide (f = g)
          | _ => false) then val p.2 else 0)
      (if 0 < rowMembers P p.2 g then min (val p.2 + 1) (N + 1) else 0)).foldr max 0

noncomputable def rhoF (P : Program) (A : Annotations) (N : Nat) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | k + 1 => rhoStep P A N (rhoF P A N k)

/-- The most rows on the key of an instance of `d`, at most `N`. -/
noncomputable def rho (P : Program) (A : Annotations) (N d : Nat) : Nat :=
  min N (rhoF P A N (depthFuel P N) d)

/-- The parts of the key of a site with `r` rows: two per row and at most one application per
definition between rows (an application at a site is outside the bodies of list operators,
`Program.applicationsAt`, so it adds no position). -/
def Kd (P : Program) (r : Nat) : Nat := 2 * r + (r + 1) * P.definitions.length

/-- The most binders around an application: the instance of an application is at the key of its
frame, the application, and one position per binder of the frame (`Step.apply`), and the binders
of a frame are the list operators whose bodies hold the place. -/
noncomputable def bmax (P : Program) (A : Annotations) (N : Nat) : Nat :=
  maxOcc P A N fun E e _ => match e with
    | .apply _ _ _ => E.ops.length
    | _ => 0

/-- The parts of a key with `r` rows below a root, with at most `b` binders around an application:
those of `Kd`, and after each application on it (at most one per definition between rows) one
position per binder of its frame. -/
def Kb (P : Program) (b r : Nat) : Nat := Kd P r + (r + 1) * (P.definitions.length * b)

noncomputable def rhoMax (P : Program) (A : Annotations) (N : Nat) : Nat :=
  ((List.range P.definitions.length).map (rho P A N)).foldr max 0

/-- The most rows on the key of a site of a unit. -/
noncomputable def rhoU (P : Program) (A : Annotations) (N : Nat) : Nat :=
  ((List.range P.definitions.length).map fun d =>
    match P.definitions[d]? with
    | some D => if 0 < (D.tables.map (·.rows.length)).sum then rho P A N d else 0
    | none => 0).foldr max 0

/-- The roots of `dd` that the query may meet: the supplied rows of each member that holds them, in
every frame of its definition, canonical places of `query` and `must` (`Cm`). -/
noncomputable def rootsMet (P : Program) (A : Annotations) (N dd : Nat) : Nat :=
  Cm * ((P.definitions.zipIdx).map fun p => P.framesOf A N p.2 * rowMembers P p.2 dd).sum

/-- One step of the frames of the region of one root of `dd`: the root, the applications in the
region, and the rows of its row members. -/
noncomputable def regionStep (P : Program) (A : Annotations) (N dd : Nat) (val : Nat → Nat)
    (g : Nat) : Nat :=
  (if g = dd then 1 else 0) +
    ((List.range P.definitions.length).map fun p =>
      ((occD P A N true p (val p)).map fun o => match o.e with
        | .apply f _ _ => if f = g then o.F else 0
        | _ => 0).sum + val p * rowMembers P p g).sum

noncomputable def regionF (P : Program) (A : Annotations) (N dd : Nat) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | k + 1 => regionStep P A N dd (regionF P A N dd k)

/-- The frames of each definition in the region of one root of `dd`. -/
noncomputable def regionFrames (P : Program) (A : Annotations) (N dd : Nat) : Nat → Nat :=
  regionF P A N dd (depthFuel P N)

/-- The places of the region of one root of `dd`. -/
noncomputable def regB (P : Program) (A : Annotations) (N dd : Nat) : Nat :=
  ((occW P A N true (regionFrames P A N dd)).map (·.F)).sum + 2 * sized P (regionFrames P A N dd)

/-- The cells of the region of one root of `dd` and its places: what one swap may copy. -/
noncomputable def regC (P : Program) [ReadPolicy P] (A : Annotations) (N dd : Nat) : Nat :=
  ((occW P A N true (regionFrames P A N dd)).map (Occ.cells P A N true)).sum +
    sized P (regionFrames P A N dd) * cellsSize P A N + regB P A N dd

/-- One step of the frames of the region of one root of `dd` without the regions below it: the
root and the applications in the region (below a root a request supplies no row, so a row there is
the root of another region). -/
noncomputable def ownStep (P : Program) (A : Annotations) (N dd : Nat) (val : Nat → Nat) (g : Nat) :
    Nat :=
  (if g = dd then 1 else 0) +
    ((List.range P.definitions.length).map fun p =>
      ((occD P A N true p (val p)).map fun o => match o.e with
        | .apply f _ _ => if f = g then o.F else 0
        | _ => 0).sum).sum

noncomputable def ownF (P : Program) (A : Annotations) (N dd : Nat) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | k + 1 => ownStep P A N dd (ownF P A N dd k)

/-- The frames of each definition in the region of one root of `dd`, the regions below it aside
(applications are acyclic: the definitions are enough fuel). -/
noncomputable def ownFrames (P : Program) (A : Annotations) (N dd : Nat) : Nat → Nat :=
  ownF P A N dd (P.definitions.length + 1)

/-- The places of an instance of a definition that a place of another region may read: its member
places (a projection, a key, the list of rows a walk reads), its size places (a unit), and its
application places (a walk of a supplied amount). -/
noncomputable def rootPlaces (P : Program) (A : Annotations) (d : Nat) : Nat :=
  (match P.definitions[d]? with
    | some D => D.members.length + (D.tables.map (·.rows.length)).sum
    | none => 0) + appsOf P A d

/-- The entries of the region of one root of `dd`: the places of it that a place outside it may read
(the member, size and application places of its instances, and its element places), canonical
(`Cm`). -/
noncomputable def entR (P : Program) (A : Annotations) (N dd : Nat) : Nat :=
  Cm * (((List.range P.definitions.length).map fun d =>
      ownFrames P A N dd d * rootPlaces P A d).sum +
    ((occW P A N true (ownFrames P A N dd)).map fun o => if o.prod then o.F else 0).sum)

/-- The most entries of a region of a root met. -/
noncomputable def entMax (P : Program) (A : Annotations) (N : Nat) : Nat :=
  ((List.range P.definitions.length).map fun dd =>
    if 0 < rootsMet P A N dd then entR P A N dd else 0).foldr max 0

/-! ## The global walk -/

/-- The canonical instances that a global walk visits (`global_walk`), at most `Cm` per frame. -/
noncomputable def Ins (P : Program) (A : Annotations) (N : Nat) : Nat :=
  Cm * ((List.range P.definitions.length).map (P.framesOf A N)).sum

/-- The steps of a global walk (`global_walk`): per canonical instance, one step for each child it
reads, also one canonical to an instance met before; at most one per application of its definition
and `N + 1` per given list of rows of it (the rows of the request and the row `0`). -/
noncomputable def Gst (P : Program) (A : Annotations) (N : Nat) : Nat :=
  Cm * ((List.range P.definitions.length).map fun q =>
    P.framesOf A N q * (appsOf P A q + rowLists P q * (N + 1))).sum

/-- The cells of the global walks and of the paths of the edges of a closure: per instance, its path
with the position `0` made `1` (two parts), its size frame, the frame of each member, and the frame
and the path of each application; per root met, the parts from each root on its key, and from the
empty key, to it (`canonical_child` interns those from the root above it, `Machine::route` those
from the root of a node, which may be several regions above): at most `rho + 1` keys of at most `Kd`
parts; per root met, the keys below it at the `given`s of its node (`Machine::visit_given`): the key
of an instance of its own region below the root ends with an application and at most `bmax`
positions, so each instance adds at most `1 + bmax` keys. The walks of the members are of one set of
instances, hash-consed. -/
noncomputable def Hglob (P : Program) (A : Annotations) (N : Nat) : Nat :=
  ((List.range P.definitions.length).map fun d =>
    Cm * P.framesOf A N d *
      (3 + ((P.definitions[d]?).map (·.members.length)).getD 0 + 2 * appsOf P A d)).sum +
  ((List.range P.definitions.length).map fun dd =>
    rootsMet P A N dd * ((rho P A N dd + 1) * Kd P (rho P A N dd))).sum +
  (1 + bmax P A N) * ((List.range P.definitions.length).map fun dd =>
    rootsMet P A N dd * ((List.range P.definitions.length).map (ownFrames P A N dd)).sum).sum

/-! ## The request -/

/-- The cells of the request together (`Ctx.RequestRepresentable`). -/
def reqCap : Nat := 2 ^ 40

/-- A member with a `given` holds amounts of a program with units. -/
def AmountGiven (P : Program) : Prop :=
  0 < U P ∧ ∃ D ∈ P.definitions, ∃ m ∈ D.members, m.expr.IsGiven ∧ (Hnf.amountDim m.ty).isSome

/-- The members with a `given`. -/
noncomputable def Mg (P : Program) : Nat :=
  (P.definitions.map fun D => (D.members.filter fun m => decide m.expr.IsGiven).length).sum

/-- The supplied values, interned once over the run. -/
noncomputable def Hsup (P : Program) (cells : Nat := reqCap) : Nat := if 0 < Mg P then cells else 0

/-- The factors a request may supply: each costs at least 24 (`ReqVal.cost`). -/
def factors : Nat := reqCap / 24

/-- The cells of the size reads of the supplied amounts: per factor, the instances on its path and
the path of each, and the size place of its unit. -/
noncomputable def Hureq (P : Program) (A : Annotations) (N : Nat)
    (factorCount : Nat := factors) : Nat :=
  if AmountGiven P then
    factorCount * ((rhoU P A N + 1) * (Kd P (rhoU P A N) + 4) + 4 * (Kd P (rhoU P A N) + 1))
  else 0

/-- The reads of the supplied amounts. -/
noncomputable def Rreq (P : Program) (A : Annotations) (N : Nat)
    (factorCount : Nat := factors) : Nat :=
  if AmountGiven P then factorCount * ((rhoU P A N + 2) * (Kd P (rhoU P A N) + 1)) else 0

/-- The bytes of the elements of the vectors of the query, as `size_of` gives them on x86-64. -/
def bUsize : Nat := 8
def bPlace : Nat := 16
def bOutcome : Nat := 16
def bOptUsize : Nat := 16
def bSwap : Nat := 16
def bEdge : Nat := 24
def bVec : Nat := 24
def bClassEdge : Nat := 24
def bKeyEntry : Nat := 32
def bEntry : Nat := 32
def bInteger : Nat := 32
def bContext : Nat := 48
def bGivenAt : Nat := 64
def bIdSet : Nat := 72
def bKeySet : Nat := 72
def bReached : Nat := 80
/-- A step of a global walk: `(usize, usize, IdSet)`. -/
def bGlobalStep : Nat := 88
def bCell : Nat := 96
def bRecord : Nat := 448
/-- The bytes of a limb of an integer (`u32`). -/
def bLimb : Nat := 4

/-- The bytes of the larger vector of a table (or set) of `e` entries: its slots. -/
def tableBytes (e : Nat) : Nat := (4 * e + 32) * bUsize

/-- The cap on the room in bytes: twice it and four elements more fit `isize::MAX` (`2^63 - 1`) for
every element of fewer than `2^60` bytes, and it is below the clamp of the plan. -/
def roomCap : Nat := 2 ^ 61

end Room

open Room in
/-- The bound with the weight `f d o` for each place of the occurrence `o` of the definition `d`, and
`g` for each place that checks the size of a unit. -/
noncomputable def Program.boundW (P : Program) (A : Annotations) (N : Nat)
    (f : Nat → Expr × Nat × Bool × Ann → Nat) (g : Nat) : Nat :=
  ((P.definitions.zipIdx).map fun p => ((p.1.roots A p.2).map fun r =>
      ((Expr.occ (P.framesOf A N p.2) r.2 r.1).map fun o => o.2.1 * f p.2 o).sum).sum).sum +
  ((P.definitions.zipIdx).map fun p =>
      P.framesOf A N p.2 * (p.1.tables.map fun t => t.rows.length).sum).sum * g

theorem bound_eq_boundW (P : Program) (A : Annotations) (N : Nat) :
    P.bound A N = P.boundW A N (fun _ _ => 1) 1 := by
  simp [Program.bound, Program.boundW]

namespace Room

variable (P : Program) (A : Annotations) (N : Nat)

/-- The occurrences of the program with the frames of `Program.bound`. -/
noncomputable def occs : List Occ := occW P A N false (P.framesOf A N)

/-- Canonical places of `query` and `must`. -/
noncomputable def Dc : Nat := Cm * P.bound A N

/-- The read sum over ordinary program occurrences. A synthetic size reads its own row in the
same region, so that read contributes no route edge. -/
noncomputable def rrSum [ReadPolicy P] : Nat := ((occs P A N).map (Occ.rr P A N)).sum

/-- The ids that the canonical places materialize together. -/
noncomputable def matSum [ReadPolicy P] : Nat := ((occs P A N).map (Occ.mat P A N)).sum

/-- The ids of the place table: canonical places, the places their steps and rules read, the places
materialized from them with their reads and families, and the places the supplied amounts read. -/
noncomputable def Pid (cells : Nat := reqCap) : Nat :=
  Dc P A N + Cm * (rrSum P A N + matSum P A N) + 3 * Rreq P A N (cells / 24)

/-- The ordinary and supplied read contributions to the closure edge budget. -/
noncomputable def SumRR (cells : Nat := reqCap) : Nat := Cm * rrSum P A N + Rreq P A N (cells / 24)

/-- A synthetic unit size reads its declared row. A program with no unit rows has no such site. -/
def sizeReads (P : Program) : Nat := min 1 (U P)

/-- The most reads of one step, over the program occurrences and the synthetic size sites. -/
noncomputable def rdmax : Nat :=
  max (((occs P A N).map (Occ.rdW P A N)).foldr max 0) (sizeReads P)

/-- The most distinct reads in one finished record, including a synthetic size record. -/
noncomputable def rrmax : Nat :=
  max (((occs P A N).map (Occ.rrOne P A N)).foldr max 0) (sizeReads P)

/-- The swaps of the renamer: one per root met. -/
noncomputable def Sw : Nat := ((List.range P.definitions.length).map (rootsMet P A N)).sum

/-- The places met over the nodes of a closure: a place of node 0 once, a place of a region once
per node of its region, and a region has a node per entry and one for its class. -/
noncomputable def meets : Nat := Dc P A N + entMax P A N * Dc P A N

/-- The edges of a closure: one per read of a place met in a node, the reads of a region (no
supplied amount below a root) once per node of the region; the class edges of the global reads; the
entry. -/
noncomputable def edgesC (cells : Nat := reqCap) : Nat :=
  SumRR P A N cells + entMax P A N * (Cm * rrSum P A N) + Sw P A N + 1

/-- The query's cells of the steps: the cells at the places of each occurrence for every run of the
step at a place (`Occ.runs`). -/
noncomputable def Hq0 : Nat :=
  Cm * (((occs P A N).map fun o => o.runs P A N * o.cells P A N false).sum +
    sized P (P.framesOf A N) * (runsSize P A N * cellsSize P A N))

/-- The cells of canonical paths: one per root met. -/
noncomputable def Hpath : Nat :=
  ((List.range P.definitions.length).map fun dd =>
    rootsMet P A N dd * (3 * Kd P (rho P A N dd) + 4)).sum

/-- The entries of the renamer's memo: for each root met, the images of its region. -/
noncomputable def Hren [ReadPolicy P] : Nat :=
  ((List.range P.definitions.length).map fun dd => 3 * rootsMet P A N dd * regC P A N dd).sum

/-- The query's heap cells. The renamer adds at most `1 + 3 * Kb P (bmax P A N) (rhoMax P A N)`
cells per entry of its memo: the cell renamed and, for a key, the parts of the two roots of the swap
and of the key renamed, at most `Kb P (bmax P A N) (rhoMax P A N)` each (a key below a root has the
positions of the binders after its applications). -/
noncomputable def Hq (cells : Nat := reqCap) : Nat :=
  Hq0 P A N + Hsup P cells + Hureq P A N (cells / 24) + Hpath P A N +
    Hren P A N * (1 + 3 * Kb P (bmax P A N) (rhoMax P A N)) + Hglob P A N

/-- The cells of the machine's heap per entry and per entry of the law (`total_run_cells`,
`sweep_run_cells`, Proofs/Machine/Eval.lean): at most `2^30 + 2^26 + 28` per entry (it is
`2^29 + 2^27 + 2^22 + 28`) and `3` per entry of the law. -/
def kHeap : Nat := 2 ^ 30 + 2 ^ 26 + 28 + 3

/-- The machine's heap after `total` (`total_run_cells`), with the entries and the entries of its law
at most the bound: `2^40 + 2^32 + 1 + (2^29 + 2^27 + 2^22 + 28) |es| + supSum + 3 |E| + 2 |E|^2`,
with `supSum ≤ 2^40`. -/
noncomputable def H0 : Nat := 2 ^ 41 + 2 ^ 32 + 1 + kHeap * P.bound A N + 2 * (P.bound A N * P.bound A N)

/-- Evaluation from the supplied heap, one replay per completed place, and the paths
retained from the accepting run of each root member. Each accepting request is empty. -/
noncomputable def requestBase (initial cells shape lists members : Nat) : Nat :=
  let bound := P.bound A N
  let push := 16 + min (2 ^ 29) (cells + 2 * shape)
  let step := 16 + 4 * max bound lists + 2 * shape
  let start := initial + (1 + members)
  let run := (push + step + 3) * bound + cells
  let replay := step * bound + cells
  start + run + replay + members * Hq P A N 0

/-- The longest list of an occurrence. -/
noncomputable def Lmax : Nat := maxOcc P A N fun _ _ a => len a

/-- The most parts of an occurrence. -/
noncomputable def partsmax : Nat := maxOcc P A N fun _ e _ => e.parts.length

end Room

open Room in
/-- The room of `query` and `must` in bytes: the largest vector of the run, each its elements times
the bytes of an element. By the vectors: the heap (cells, index slots, depths); a search (stacks,
pool, memo, seen); the witnesses; a strict fold; keyed values; the renamer; the place table and the
world's vectors per id; a walk (states, reads, lists); a record's sets; the closure (contexts, the
places of a node, the givens, the edges and their index, the work); the musts; the global sets and
a global walk (instances, their own places, the steps, the index; the places met); the Hermite
normal form. -/
noncomputable def Program.queryRoom (P : Program) (A : Annotations) (N : Nat)
    (cells : Nat := reqCap) (heap : Nat := H0 P A N) : Nat :=
  let V := heap + Hq P A N cells
  let rdm := rdmax P A N
  let vm := vmax P A N
  let rrm := rrmax P A N
  let Dc := Dc P A N
  let Pid := Pid P A N cells
  let ρ := rhoMax P A N
  let K := Kd P ρ
  let nodes := 1 + 2 * Dc
  let M := meets P A N
  let E := edgesC P A N cells
  let I := Ins P A N
  let recSet := max (max rrm (elmax P A N)) (max (famax P A N) vm)
  [ -- the heap
    V * bCell, tableBytes V, V * bOptUsize,
    -- a search
    rdm * bPlace, rdm * (3 + vm) * bOutcome, (rdm + 1) * bEntry, tableBytes (rdm + 1),
    -- the witnesses, a strict fold, keyed values
    (3 + vm) * bOutcome, partsmax P A N * bPlace, Lmax P A N * (1 + κ P) * bOutcome,
    -- the renamer
    Hren P A N * bKeyEntry, tableBytes (Hren P A N),
    -- the place table and the world per id
    Pid * bRecord, Pid * bPlace, Pid * bVec, tableBytes Pid, ρ * bSwap,
    -- a walk
    (ρ + 1) * bReached, tableBytes (2 * K + 2), tableBytes ((ρ + 1) * (2 * K + 2)),
    -- the sets of a record
    tableBytes recSet,
    -- the closure
    nodes * bContext, nodes * bIdSet, Dc * bKeyEntry, tableBytes Dc, M * bGivenAt, M * bPlace,
    E * bEdge, E * bKeyEntry, tableBytes E,
    -- the musts
    Dc * bKeySet, (Dc + Cm * rrSum P A N) * bPlace,
    -- the global sets and a global walk
    Mg P * bIdSet, Sw P A N * bClassEdge, I * bUsize, I * bIdSet, Gst P A N * bGlobalStep,
    I * bKeyEntry, tableBytes I, Dc * bPlace,
    -- the Hermite normal form
    U P * bVec, P.measures.length * bInteger, Hnf.roomLimbs * bLimb ].foldr max 0

/-- The room of the Hermite normal form of the query: for every member that holds amounts, every
row that `member` meets on the vectors of the units that an amount of its shape may name
(`nameable_units`: `Hnf.unitVectors`, `Hnf.unitTarget`) has entries of at most `Hnf.roomLimbs`
limbs. -/
def Program.HnfRoom (P : Program) (A : Annotations) : Prop :=
  ∀ d l D m dim, P.definitions[d]? = some D → D.member l = some m → Hnf.amountDim m.ty = some dim →
    Hnf.MemberRoom (Hnf.unitVectors P A d l dim) (Hnf.unitTarget P A d l dim)

/-- A plan holds for a program, its evidence and its limits: accepted, not too large, its bound
within the step limit and `longest`, the room of its query within `roomCap`, and the room of the
Hermite normal form of its query. -/
structure Planned (P : Program) (A : Annotations) (L : Limits) : Prop where
  haccepted : Accepted P A L.rows
  hsmall : ¬ TooLarge P A
  hsteps : P.bound A L.rows ≤ L.steps
  hlimit : P.bound A L.rows ≤ longest
  hroom : P.queryRoom A L.rows ≤ Room.roomCap
  hhnf : P.HnfRoom A

end Lemma.Ir

namespace Lemma.Ir.Room

theorem rd_split (P : Program) (A : Annotations) (N : Nat) (c : Bool) (E : Env) (e : Expr)
    (a : Ann) : rd P A N c E e a = rd0 P A N c E e a + rd1 P e * len (a.parts.getD 0 default) := by
  cases e <;> simp [rd, rd0, rd1] <;> ring

theorem cellsSize_eq (P : Program) (A : Annotations) (N : Nat) : cellsSize P A N = 67 := by
  simp [cellsSize, Occ.cells, Occ.keyFrames, Λ, s0, shape, Occ.rcC, Occ.rdC, rc, rd0, rd, rd1,
    Occ.R, Occ.L, Occ.sa, len, rootEnv]
  rfl

/-- The key of a site is a key below a root: `Kd` is at most `Kb`. -/
theorem kd_le_kb (P : Program) (b r : Nat) : Kd P r ≤ Kb P b r := by
  unfold Kb
  omega

theorem runsSize_eq (P : Program) (A : Annotations) (N : Nat) : runsSize P A N = 2 := by
  simp [runsSize, Occ.runs, Occ.rrOne, Occ.rdW, rd0, rd, rd1, len, Expr.bodyOp?]

end Lemma.Ir.Room
