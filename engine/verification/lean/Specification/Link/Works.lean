module
public import Specification.Ir.QueryAbs
public import Specification.Link.Steps
public import Specification.Ir.Hnf

/-! The places that a query of a world may make, which the work of the Rust is counted in.

A good place (`GoodP`) is tied to the program and ordered, but there is no end to the good places: an
argument or an element may be any good place of a lower rank. The places that the rules make are fewer.
An instance is the root, the row of a request, the instance that stands for the rows that a request
may yet give, or what an application in a made frame makes. A frame is that of a member or of a size of
a made instance, or a made frame with one binder more: bound to the list itself when the list may still
change, or to an element of a list that may not change. The place that is asked about may be of a list that changes in the world that
`required` follows, so what its frame is made of is given (`Frame.start`). There are finitely many
(`Proofs.WorksFinite`). -/

@[expose] public section

namespace Lemma.Ir

/-- A definition that a list of rows of a member is of. -/
def Program.RowOf (P : Program) (d : Nat) : Prop :=
  ∃ D ∈ P.definitions, ∃ m ∈ D.members, m.ty = .list (.inst {d}) ∨ m.ty = .list (.row d)

/-- The instances and frames that a query starts with, besides those that the rules make. -/
structure Start where
  inst : Instance → Prop
  frame : Frame → Prop

/-- A query that starts with nothing. -/
def Start.none : Start := ⟨fun _ => False, fun _ => False⟩

mutual

/-- An instance that the rules make in the world `w`. -/
inductive MadeI (w : World) (A : Annotations) (S : Start) : Instance → Prop where
  | start {i : Instance} (h : S.inst i) : MadeI w A S i
  | root : MadeI w A S (.mk w.ctx.prog.root [] [])
  | pending {d : Nat} (hd : w.ctx.prog.RowOf d) : MadeI w A S (.mk d rowPath [])
  | row {i : Instance} {l n j d : Nat} (hi : MadeI w A S i)
      (hr : w.ctx.req (i.path ++ [.label l]) = some (.rows n)) (h1 : 1 ≤ j)
      (hj : j ≤ n) (hd : w.ctx.prog.RowOf d) :
      MadeI w A S (w.ctx.prog.rowInstance i l d j)
  | apply {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)} (hf : MadeF w A S Φ)
      (hg : GoodP w A ⟨Φ, .apply f n args⟩) :
      MadeI w A S (.mk f (Φ.instance.path ++ [.application n] ++ Φ.positions.map .position)
        (args.map fun a => (a.1, .pending a.2 Φ)))

/-- A frame that the rules make in the world `w`. -/
inductive MadeF (w : World) (A : Annotations) (S : Start) : Frame → Prop where
  | start {Φ : Frame} (h : S.frame Φ) : MadeF w A S Φ
  | base {i : Instance} (hi : MadeI w A S i) (ow : Option Nat) : MadeF w A S (i.frameOf ow)
  | unknown {Φ : Frame} {op l b : Expr} (hf : MadeF w A S Φ) (hg : GoodP w A ⟨Φ, op⟩)
      (hb : op.bodyOp? = some (l, b)) (hp : MayBePresent w ⟨Φ, l⟩) :
      MadeF w A S (Φ.extend op (.pending l Φ) 0)
  | element {Φ : Frame} {op l b : Expr} {v : Value} {ts : List Thunk} {k : Nat} {t : Thunk}
      (hf : MadeF w A S Φ) (hg : GoodP w A ⟨Φ, op⟩) (hb : op.bodyOp? = some (l, b))
      (hn : ¬ w.Changes ⟨Φ, l⟩) (hv : MayOut w ⟨Φ, l⟩ (.val v)) (hl : v.asList? = some ts)
      (hk : ts[k]? = some t) : MadeF w A S (Φ.extend op t (k + 1))

end

/-- A place that a query of the world `w` may make: a good place of a frame that the rules make. -/
def MadeP (w : World) (A : Annotations) (S : Start) (π : Place) : Prop :=
  GoodP w A π ∧ MadeF w A S π.frame

/-- The number of places that a query of the world `w` may make. -/
noncomputable def World.places (w : World) (A : Annotations) (S : Start) : Nat :=
  {π | MadeP w A S π}.ncard

/-- The number of instances that a query of the world `w` may make. -/
noncomputable def World.instances (w : World) (A : Annotations) (S : Start) : Nat :=
  {i | MadeI w A S i}.ncard

/-- A part of a frame: a frame, an instance, a thunk or a value in it. -/
inductive Bit where
  | frame (Φ : Frame)
  | inst (i : Instance)
  | thunk (t : Thunk)
  | value (v : Value)

/-- The frame without its last binder. -/
def Frame.outer? : Frame → Option Frame
  | .mk _ [] _ => none
  | .mk i (_ :: bs) ow => some (.mk i bs ow)

/-- What a part of a frame is made of. -/
def Bit.parts : Bit → List Bit
  | .frame (.mk i bs ow) =>
    .inst i :: (bs.map fun b => .thunk b.1.1) ++ (Frame.mk i bs ow).outer?.toList.map .frame
  | .inst (.mk _ _ args) => args.map fun a => .thunk a.2
  | .thunk (.ready v) => [.value v]
  | .thunk (.pending _ Φ) => [.frame Φ]
  | .value (.range lo hi) => [.value lo, .value hi]
  | .value (.list ts) => ts.map .thunk
  | .value (.inst i) => [.inst i]
  | .value (.keyed rows) => rows.flatMap fun r => .inst r.1 :: r.2.map .value
  | .value _ => []

/-- `x` is `y` or in it. -/
def Bit.Within (x y : Bit) : Prop := Relation.ReflTransGen (fun a b => a ∈ b.parts) x y

/-- What a query of a place in the frame `Φ` starts with: the instances and frames in it. -/
def Frame.start (Φ : Frame) : Start :=
  ⟨fun i => Bit.Within (.inst i) (.frame Φ), fun Ψ => Bit.Within (.frame Ψ) (.frame Φ)⟩

/-- The world that `required` follows: the requests that a plan may accept, with the rows of the paths that
the keys of `c` pass through. -/
noncomputable def Ctx.possible (c : Ctx) (A : Annotations) : World := (c.accepting A).deeper c.rowDepth

/-! ## The runs of a rule

`query` follows the rule of a place over what the places that it reads may have. A place that may have no
violation `present` has one outcome. One that may have it has any violation and any scalar value, and the
rule does the same with all of them, but for a condition of `choose`: one violation `present` stands for
them, with `true` and `false` for a condition. The instances that the place may have are followed each on
its own. So a rule has finitely many runs, and their number grows only where it reads several places that
may be instances, or that a condition reads (`Proofs.WorksRuns`). -/

/-- An outcome that the rule of the place `π` is followed with at the place `q` that it reads. -/
def World.Tries (w : World) (A : Annotations) (S : Start) (π q : Place) (o : Outcome) : Prop :=
  (¬ MayBePresent w q ∧ ((∃ v, o = .val v ∧ MayOut w q o) ∨
    (o = w.ctx.raise q.frame .listNotEmpty ∧ ∃ o', MayOut w q o' ∧ o'.NoValue))) ∨
  (MayBePresent w q ∧ (o = w.ctx.raise q.frame .present ∨
    ((∃ c a b, π.expr = .choose c a b) ∧ ∃ b, o = .val (.bool b)) ∨
    ∃ i, o = .val (.inst i) ∧ MayOut w q o ∧ MadeI w A S i))

/-- Outcomes that the rule of `π` is followed with, at distinct places that a query may make. -/
structure Trial (w : World) (A : Annotations) (S : Start) (π : Place) (es : List Entry) : Prop where
  nodup : (es.map (·.place)).Nodup
  made : ∀ e ∈ es, MadeP w A S e.place
  tries : ∀ e ∈ es, w.Tries A S π e.place e.outcome
  reads : ∀ e ∈ es, e.reads = []

/-- A run of the rule of `π` that starts with the outcomes `F`: each place that the rule asks for next
(`NeedOk`) has one of the outcomes that it is followed with. -/
inductive RuleRun (w : World) (A : Annotations) (S : Start) (π : Place) (F : List Entry) :
    List Entry → Prop where
  | start : RuleRun w A S π F F
  | next {es : List Entry} {q : Place} {o : Outcome} (h : RuleRun w A S π F es)
      (hn : Lemma.Link.NeedOk w.ctx (Memo.ofEntries es) π q) (hq : MadeP w A S q)
      (ho : w.Tries A S π q o) : RuleRun w A S π F (es ++ [⟨q, o, []⟩])

/-- The elements of the list that the place `q` has in a run. -/
noncomputable def runOperand (es : List Entry) (q : Place) : Nat :=
  ((Memo.ofEntries es q).map Outcome.listLen).getD 0

/-- What one run of the rule of `π` adds: a few cells, the cells that the rule makes by the size of its
expression and of the value that the request gives at its place, and a few for each place that it reads and
each element that it gives when the run has all that the rule reads. An `append` first checks that there is
room for the elements of both lists. -/
noncomputable def Ctx.runCost (c : Ctx) (π : Place) (es : List Entry) : Nat :=
  21 + Lemma.Link.suppliedCost c π + Lemma.Link.shapeCost π +
    4 * sSup {n | ∃ rs o, Step c (Memo.ofEntries es) π rs o ∧ n = rs.length + o.listLen} +
    match π.expr with
    | .append a b => runOperand es ⟨π.frame, a⟩ + runOperand es ⟨π.frame, b⟩
    | _ => 0

/-- The most that the runs of a rule that start with the same outcomes add together. -/
noncomputable def World.runs (w : World) (A : Annotations) (S : Start) : Nat :=
  sSup {n | ∃ π F, MadeP w A S π ∧ Trial w A S π F ∧
    n = ∑ᶠ es ∈ {es | RuleRun w A S π F es}, w.ctx.runCost π es}

/-- A place that the rule of `π` may ask for when the places that it read have outcomes of `Out`: the next
place that it reads, the place of an element that it gives an expression to or takes, or a key of an
instance that such an element is. -/
inductive Wants (c : Ctx) (Out : Place → Outcome → Prop) (π : Place) : Place → Prop where
  | read {M : Memo} {rs : List Place} {o : Outcome} {k : Nat} {ρ : Place} (hs : Step c M π rs o)
      (hk : rs[k]? = some ρ) (hp : ∀ j < k, ∀ r x, rs[j]? = some r → M r = some x → Out r x) :
      Wants c Out π ρ
  | element {l b : Expr} {v : Value} {ts : List Thunk} {ρ : Place} (hb : π.expr.bodyOp? = some (l, b))
      (hv : Out ⟨π.frame, l⟩ (.val v)) (hl : v.asList? = some ts)
      (hm : ρ ∈ elementPlaces π.expr π.frame ts b) : Wants c Out π ρ
  | pick {l : Expr} {v : Value} {ts : List Thunk} {t : Thunk} {ρ : Place}
      (hx : π.expr = .first l ∨ π.expr = .last l ∨ (∃ b, π.expr = .find l b) ∨ π.expr = .unique l ∨
        π.expr = .index l) (hv : Out ⟨π.frame, l⟩ (.val v)) (hl : v.asList? = some ts) (ht : t ∈ ts)
      (hm : ρ ∈ t.reads) : Wants c Out π ρ
  | key {l : Expr} {v : Value} {ts : List Thunk} {t : Thunk} {i : Instance} {ks : List Place} {ρ : Place}
      (hx : π.expr = .unique l ∨ π.expr = .index l) (hv : Out ⟨π.frame, l⟩ (.val v))
      (hl : v.asList? = some ts) (ht : t ∈ ts) (hi : t = .ready (.inst i) ∨ ∃ ρ ∈ t.reads, Out ρ (.val (.inst i)))
      (hk : keyPlaces c.prog i = some ks) (hm : ρ ∈ ks) : Wants c Out π ρ

/-- The places that the rule of `π` may ask for, of those that a query may make. -/
def World.asked (w : World) (A : Annotations) (S : Start) (π : Place) : Set Place :=
  {ρ | MadeP w A S ρ ∧ Wants w.ctx (MayOut w) π ρ}

/-- The most places that the rules ask for, counted for each rule on its own. -/
noncomputable def World.asks (w : World) (A : Annotations) (S : Start) : Nat :=
  ∑ᶠ π ∈ {π | MadeP w A S π}, (w.asked A S π).ncard

/-- An element of the list that the made place `π` is, when it has no violation `present`. -/
def Listed (w : World) (π : Place) (t : Thunk) : Prop :=
  ¬ MayBePresent w π ∧ ∃ v ts, MayOut w π (.val v) ∧ v.asList? = some ts ∧ t ∈ ts

/-- An element that a query may hold: the thunk of a made place, a made instance, or an element of a list that
a made place without a violation `present` is. -/
def Element (w : World) (A : Annotations) (S : Start) (t : Thunk) : Prop :=
  (∃ π, MadeP w A S π ∧ t = .pending π.expr π.frame) ∨
    (∃ i, MadeI w A S i ∧ t = .ready (.inst i)) ∨ ∃ π, MadeP w A S π ∧ Listed w π t

/-- The elements that a place may have, of those that a query may hold. -/
def World.elements (w : World) (A : Annotations) (S : Start) (π : Place) : Set Thunk :=
  {t | ElemFrom w π t ∧ Element w A S t}

/-- The most elements that one place may have. -/
noncomputable def World.elems (w : World) (A : Annotations) (S : Start) : Nat :=
  sSup {n | ∃ π, MadeP w A S π ∧ n = (w.elements A S π).ncard}

/-- The most instances that one place may have, of those that a query may make. -/
noncomputable def World.forms (w : World) (A : Annotations) (S : Start) : Nat :=
  sSup {n | ∃ π, MadeP w A S π ∧ n = {i | MayOut w π (.val (.inst i)) ∧ MadeI w A S i}.ncard}

/-- The most places that a rule reads in a run, and elements that it gives. -/
noncomputable def World.width (w : World) (A : Annotations) (S : Start) : Nat :=
  sSup {n | ∃ π es rs o, MadeP w A S π ∧ Trial w A S π es ∧ Step w.ctx (Memo.ofEntries es) π rs o ∧
    (n = rs.length ∨ n = o.listLen)}

/-- The most elements of a list that a rule is followed with. -/
noncomputable def World.listLen (w : World) (A : Annotations) (S : Start) : Nat :=
  sSup {n | ∃ π q o, MadeP w A S q ∧ w.Tries A S π q o ∧ n = o.listLen}

/-- The most cells that a rule makes by the size of its expression and of the value that the request
gives at its place. -/
noncomputable def World.cost (w : World) (A : Annotations) (S : Start) : Nat :=
  sSup {n | ∃ π, MadeP w A S π ∧ n = Lemma.Link.suppliedCost w.ctx π + Lemma.Link.shapeCost π}

/-! ## The integers of the Hermite normal form

`query` decides with the Hermite normal form of the dimensions of the units whether an amount of the shape of
a member may name them (`Hnf.member`). Its integers have any size, so the work counts the bits of the largest
one that its rows hold. -/

namespace Hnf

/-- The bits of the largest entry of a row. -/
def rowBits (r : List Int) : Nat := (r.map fun z => z.natAbs.size).foldr max 0

/-- The bits of the largest entry of the rows that `euclid` goes through. -/
def euclidBits (n col : Nat) (a b : List Int) : Nat :=
  if entry b col = 0 then max (rowBits a) (rowBits b)
  else max (rowBits a) (euclidBits n col b (minusMultiple n a (entry a col / entry b col) b))
termination_by (entry b col).natAbs
decreasing_by exact natAbs_remainder_lt n col a b ‹_›

/-- The bits of the largest entry of the rows that `gather` goes through. -/
def gatherBits (n col : Nat) : List Int → List (List Int) → Nat
  | acc, [] => rowBits acc
  | acc, y :: ys => max (euclidBits n col acc y) (gatherBits n col (euclid n col acc y).1 ys)

/-- The bits of the largest entry of the rows of some pivots. -/
def pivotBits (ps : List Pivot) : Nat := (ps.map fun p => rowBits p.row).foldr max 0

/-- The bits of the largest entry of the rows that the column loop of `hnf` goes through. -/
def columnsBits (n col : Nat) (done : List Pivot) (rest : List (List Int)) : Nat :=
  if col < n then
    let s := column n col done rest
    max (max (pivotBits done) (gatherBits n col (zeros n) rest)) (columnsBits n (col + 1) s.1 s.2)
  else pivotBits done
termination_by n - col

/-- The bits of the largest entry of the rows that `reduces` goes through. -/
def reducesBits (n : Nat) : List Pivot → List Int → Nat
  | [], y => rowBits y
  | p :: ps, y => max (max (rowBits y) (rowBits p.row))
      (reducesBits n ps (minusMultiple n y (entry y p.column / entry p.row p.column) p.row))

/-- The bits of the largest entry of the rows that `member` goes through. -/
def memberBits (vs : List (List Int)) (x : List Int) : Nat :=
  max (columnsBits x.length 0 [] vs) (reducesBits x.length (hnf x.length vs) (copied x.length x))

end Hnf

/-- The most units that an amount of the shape of a member may name, with the integers that decide whether it
may name them. -/
noncomputable def Program.unitWork (P : Program) (A : Annotations) : Nat :=
  sSup {n | ∃ d l D m dim, P.definitions[d]? = some D ∧ D.member l = some m ∧ Hnf.amountDim m.ty = some dim ∧
    n = (Hnf.nameableUnits P A d l).length +
      2 * Hnf.memberBits (Hnf.unitVectors P A d l dim) (Hnf.unitTarget P A d l dim)}

end Lemma.Ir
