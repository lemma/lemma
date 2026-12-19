module
public import Specification.Link.Steps
public import Proofs.Steps.ListsWf
public import Proofs.Steps.ListsHeapFun
public import Proofs.Steps.ListsExprFun
public import Proofs.Steps.ListsSrcFun
public import Proofs.Heap.Draft

/-! What the proofs of the `given` family take from other packages.

Each proposition here is a statement about a function of the Rust that another package proves (or
that this package proves in its own files); a theorem of this package that needs one takes it as a
hypothesis `h<Name>`, and the hypothesis is discharged when the proof exists. Nothing is assumed:
every `Gv...` is an ordinary proposition.

`HeapExtends heap heap'` (`Link/Steps.lean`): the cells and the types of `heap` are prefixes of
those of `heap'`, and every chunk of an array of `heap` is a prefix of that chunk in `heap'`. The
number of cells that a function adds is bounded explicitly (`heap'.cells.val.length ≤ ...`): a push
fails at `Usize.max`, so every function that adds cells has a room premise. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- `raise` of a requirement in a frame: the violation `Ctx.raise`, with at most three new cells (the
subject, the source and the violation). -/
def GvRaise : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (r : eval.heap.Requirement) (q : Requirement),
    (ProgramRep ctx.program c.prog ∧ WfProgram ctx.program ∧
      WfHeap ctx.program.exprs.nodes.val heap ∧ c.δ = δRust ∧
      TablesRep ctx.program ctx.annotations ctx.tables) → FrameRep ctx.program.exprs.nodes.val heap frame.val Φ →
    Lists.RequirementRep ctx.program.exprs.nodes.val heap r q → Lemma.Link.HeapSpec.ReqSmall q →
    heap.cells.val.length + 3 < Usize.max → CellsSmall heap →
    ∃ o heap', eval.outcomes.raise ctx heap frame r = .ok (o, heap') ∧ HeapExtends heap heap' ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 3 ∧ CellsSmall heap' ∧
      WfHeap ctx.program.exprs.nodes.val heap' ∧
      OutcomeRep ctx.program.exprs.nodes.val heap' o (c.raise Φ q)

/-- What a pure function of a reading starts from: `PureEnv` without `HeapRoom` (the readings of
a supplied value are given the room `heap.cells.val.length + rv.cost + 8 < Usize.max` only, which is
all that a push needs), and tables that agree with the program and the annotations. -/
def GvPure (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) : Prop :=
  ProgramRep ctx.program c.prog ∧ WfProgram ctx.program ∧
    WfHeap ctx.program.exprs.nodes.val heap ∧ c.δ = δRust ∧ CellsSmall heap ∧
    TablesRep ctx.program ctx.annotations ctx.tables

/-- A function that gives an optional outcome and a heap that extends the heap by at most `cr`
cells, is well formed and has small cells (`CellsSmall`), and what the Lean gives (`GivesOutcome`
with the growth of the heap). -/
def GvGives (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (run : Result (Option eval.outcome.Outcome × eval.heap.Heap)) (l : Option Outcome) (cr : Nat) :
    Prop :=
  ∃ r heap', run = .ok (r, heap') ∧ HeapExtends heap heap' ∧
    heap'.cells.val.length ≤ heap.cells.val.length + cr ∧ CellsSmall heap' ∧
    WfHeap ctx.program.exprs.nodes.val heap' ∧
    OptOutcomeRep ctx.program.exprs.nodes.val heap' r l

/-- `range_out`: a range of two values, at most one new cell. (`Pure.rangeOut` with the
growth.) -/
def GvRangeOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (vs : Slice Usize) (xs : List Value),
    GvPure ctx heap c → ValuesRep ctx.program.exprs.nodes.val heap vs xs →
    heap.cells.val.length + 1 < Usize.max →
    GvGives ctx heap (eval.lists.range_out heap vs) (Ir.rangeOut xs) 1

/-- `supplied_out`: a supplied amount from the values of the sizes of its units, like `Pure.unitOut`,
at most eight new cells. -/
def GvSuppliedOut : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (frame : Usize) (Φ : Frame)
    (n : math.rationals.Rational) (nq : ℚ) (exps : Slice I64) (dim : Slice (Usize × I64))
    (vs : Slice Usize) (xs : List Value) (es : List Int) (d : Dimension),
    GvPure ctx heap c → FrameRep ctx.program.exprs.nodes.val heap frame.val Φ →
    Rational.Valid n → Rational.toQ n = nq →
    exps.val.map (·.val) = es → DimListRep dim.val d →
    ValuesRep ctx.program.exprs.nodes.val heap vs xs →
    heap.cells.val.length + 8 < Usize.max →
    ∀ names : List (Nat × Nat), names.length = es.length → F1.ScaleInputs xs es.length →
      GvGives ctx heap (eval.units.supplied_out ctx heap frame n exps dim vs)
        (Ir.suppliedOut c Φ names nq es d xs) 8

/-- `size_places`: the places of the sizes, at most one new cell for each name. (
`Pure.sizePlaces` with the growth.) -/
def GvSizePlaces : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (names : Slice (Usize × Usize)) (os : Slice eval.outcome.Outcome) (os' : List Outcome),
    GvPure ctx heap c →
    List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap) os.val os' →
    ∀ nl : List (Nat × Nat), List.Forall₂ (fun (p : Usize × Usize) (q : Nat × Nat) =>
        NatRep p.1 q.1 ∧ NatRep p.2 q.2) names.val nl →
      (∀ q ∈ nl, ∃ (i : Nat) (mU uU : Usize),
        ctx.program.exprs.nodes.val[i]? = some (ir.program.Node.SizeOf mU uU) ∧ NatRep mU q.1 ∧
          NatRep uU q.2) →
      heap.cells.val.length + names.val.length < Usize.max →
      ∃ r heap', eval.units.size_places ctx heap names os = .ok (r, heap') ∧
        HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + names.val.length ∧
        WfHeap ctx.program.exprs.nodes.val heap' ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap') r.val
          (Ir.sizePlaces nl os')

/-- A number of a request that is valid fits (`rationals::fits`). -/
def GvFits : Prop :=
  ∀ r : math.rationals.Rational, Rational.Valid r → math.rationals.fits r = .ok true

/-- The size of a ratio unit (`ratio_unit_size`). -/
def GvRatioUnitSize : Prop :=
  ∀ u : eval.request.RatioUnit, ∃ r, eval.request.ratio_unit_size u = .ok r ∧ Rational.Valid r ∧
    Rational.toQ r = (ratioUnitIr u).size

/-! ## Facts of the context (`context.rs`): the places of the evidence -/

/-- `Ctx::site`: the definition of the instance site at the path of a key. -/
def GvSite : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry) (q : Usize) (k : Key),
    StepEnvCore ctx heap c memo es → PathRep heap q.val k →
    eval.context.Ctx.site ctx heap q ⦃ r =>
      match r with
      | none => c.evidence.site k = none
      | some d => c.evidence.site k = some d.val ⦄

/-- `Ctx::application`: the application with a name in a definition, the member whose expression it
is in and its expression. -/
def GvApplication : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry) (d n : Usize),
    StepEnvCore ctx heap c memo es →
    eval.context.Ctx.application ctx d n ⦃ r =>
      match r with
      | none => c.evidence.application d.val n.val = none
      | some (owner, e) => ∃ (ol : Option Nat) (x : Expr), OptNatRep owner ol ∧
          ExprRep ctx.program.exprs.nodes.val e.val x ∧
          c.evidence.application d.val n.val = some (ol, x) ⦄

/-- `Ctx::sealed`: the member `label` of the instance at a path is bound by the application that
makes it (`Evidence.Sealed`). -/
def GvSealed : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry) (q label : Usize) (k : Key),
    StepEnvCore ctx heap c memo es → PathRep heap q.val k →
    eval.context.Ctx.sealed ctx heap q label ⦃ r =>
      (r = true ↔ c.evidence.Sealed k label.val) ⦄

/-- `Ctx::size_row`: whether the table of a definition has the size of a unit
(`Definition.size`). -/
def GvSizeRow : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry) (d m u : Usize),
    StepEnvCore ctx heap c memo es →
    eval.context.Ctx.size_row ctx d m u ⦃ r =>
      (r.isSome = true ↔ ∃ e, ((c.prog.definitions[d.val]?).bind fun D => D.size m.val u.val) =
        some e) ⦄

/-- `Ctx::unit_rank`: the rank of a unit, at a unit of a table of a definition. -/
def GvUnitRank : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry) (d m u : Usize),
    StepEnvCore ctx heap c memo es →
    (∃ e, ((c.prog.definitions[d.val]?).bind fun D => D.size m.val u.val) = some e) →
    eval.context.Ctx.unit_rank ctx d m u ⦃ r => r.val = c.evidence.unit d.val m.val u.val ⦄

/-- `Ctx::member_rank`: the rank of the `given` of a member of a definition. -/
def GvMemberRank : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry) (d l : Usize),
    StepEnvCore ctx heap c memo es →
    (∃ D m, c.prog.definitions[d.val]? = some D ∧ D.member l.val = some m) →
    eval.context.Ctx.member_rank ctx d l ⦃ r => r.val = c.evidence.member d.val l.val ⦄

/-- The dimension that a `Vec` of measures and exponents in `i128` stands for: sorted by measure,
no exponent zero (`DimListRep` for `i128`). -/
def WideDimRep (v : List (Usize × Int)) (d : Dimension) : Prop :=
  (v.map (·.1.val)).Pairwise (· < ·) ∧ (∀ p ∈ v, p.1.val < measureLimit ∧ p.2 ≠ 0) ∧
    ∀ m, d m = ((v.find? fun p => p.1.val == m).map fun p => p.2).getD 0

/-- `Ctx::factors_dimension`: the dimension of the units of the factors of an amount
(`Program.factorsDim`), in `i128` (no overflow: fewer than 2^32 factors of exponent below 2^31 of
dimensions of an `i64`). -/
def GvFactorsDim : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry) (fs : Slice (Usize × I64))
    (fl : List (Key × Nat × Nat × Int)),
    StepEnvCore ctx heap c memo es → fl.length < nameLimit →
    List.Forall₂ (fun (p : Usize × I64) (f : Key × Nat × Nat × Int) =>
      NatRep p.1 f.2.1 ∧ IntRep p.2 f.2.2.2) fs.val fl →
    eval.context.Ctx.factors_dimension ctx fs ⦃ r =>
      WideDimRep (r.val.map fun p => (p.1, (p.2 : Int))) (c.prog.factorsDim fl) ⦄

/-- `path_segments`: the parts of the key of a path. -/
def GvPathSegments : Prop :=
  ∀ (nodes : List ir.program.Node) (heap : eval.heap.Heap) (q : Usize) (k : Key),
    WfHeap nodes heap → PathRep heap q.val k →
    eval.cells.path_segments heap q ⦃ r => List.Forall₂ SegRep r.val k ⦄

/-- `copy_ty` copies a type. See `copies.rs`. -/
def GvCopyTy : Prop := ∀ t : ir.syntax.Ty, eval.copies.copy_ty t = .ok t

/-- The factors of a request amount that costs at most `2^32` are fewer than `nameLimit`. -/
theorem gs_amount_len {n : ℚ} {fs : List (Key × Nat × Nat × Int)}
    (h : (ReqVal.amount n fs).cost + 64 ≤ 2 ^ 32) : fs.length < nameLimit := by
  have key : ∀ l : List (Key × Nat × Nat × Int),
      l.length ≤ (l.map fun f => 8 * (f.1.length + 3)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  have := key fs
  simp only [ReqVal.cost] at h
  unfold nameLimit
  omega

theorem gs_mem_cost {y : ReqVal} : ∀ {xs : List ReqVal}, y ∈ xs → y.cost ≤ ReqVal.costs xs
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [ReqVal.costs]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := gs_mem_cost (xs := xs) h
      omega

/-- What is known of the paths of a value is known of those of a value that names no other. -/
theorem KnownRep.sub {nodes : List ir.program.Node} {heap : eval.heap.Heap} {c : Ctx} {M : Memo}
    {F : Prop} {known : eval.given.KnownPaths} {rv y : ReqVal}
    (hK : KnownRep nodes heap c M F known rv) (hy : ∀ k, y.NamesPath k → rv.NamesPath k) :
    KnownRep nodes heap c M F known y :=
  fun k hk => hK k (hy k hk)

/-- A value names the paths that it names as an amount. -/
theorem namesPath_of_amountPaths {rv : ReqVal} {k : Key} (h : k ∈ amountPaths rv) :
    rv.NamesPath k := by
  cases rv <;> simp_all [ReqVal.NamesPath, ReqVal.pathsRead, itemPaths, amountPaths]

/-- The paths that a value names as an amount are among those that it names as an item. -/
theorem itemPaths_of_amountPaths {rv : ReqVal} {k : Key} (h : k ∈ amountPaths rv) :
    k ∈ itemPaths rv := by
  cases rv <;> simp_all [itemPaths, amountPaths]

/-- A value names the paths that it names as an item. -/
theorem namesPath_of_itemPaths {rv : ReqVal} {k : Key} (h : k ∈ itemPaths rv) :
    rv.NamesPath k := by
  cases rv <;> simp_all [ReqVal.NamesPath, ReqVal.pathsRead, itemPaths, amountPaths]

/-- An amount names the paths of its units. -/
theorem namesPath_amount {n : ℚ} {fs : List (Key × Nat × Nat × Int)} {f : Key × Nat × Nat × Int}
    (hf : f ∈ fs) : (ReqVal.amount n fs).NamesPath f.1 :=
  namesPath_of_amountPaths (List.mem_map_of_mem (f := (·.1)) hf)

/-- `KnownPaths::of` of a path that the supplied value names gives what is known of it. -/
theorem gs_known_of {nodes : List ir.program.Node} {heap : eval.heap.Heap} {c : Ctx} {M : Memo}
    {F : Prop} {known : eval.given.KnownPaths} {rv : ReqVal} (hwf : WfHeap nodes heap)
    (hK : KnownRep nodes heap c M F known rv) {q : Usize} {k : Key} (hq : PathRep heap q.val k)
    (hn : rv.NamesPath k) :
    ∃ kp, eval.given.KnownPaths.of known q = .ok kp ∧ KnownPathRep nodes heap c M F kp k := by
  obtain ⟨q', i, kp, hq', hget, hkp, hrep⟩ := hK k hn
  have e : q' = q := by
    have := hwf.2.2.1 _ _ _ hq' hq
    exact UScalar.eq_of_val_eq this
  subst e
  refine ⟨kp, ?_, hrep⟩
  unfold eval.given.KnownPaths.of
  rw [hget]
  simp only [bind_ok]
  exact HeapSpec.vec_index_ok hkp

end Lemma.Link
