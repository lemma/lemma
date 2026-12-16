module
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.IrreducibleDef
public import Specification.Ir.Plan
public import Specification.Ir.Address

/-! The Hermite normal form of integer vectors and the membership of a vector in their integer
span (`engine/src/core/eval/query/hnf.rs`, `hnf`, `member`), as a computable model of the same loops and
the same operations; the rows that it meets and their room (`MemberRoom`: entries of at most
`roomLimbs` limbs); and the vectors that `nameable_units` (`engine/src/core/eval/query/graph.rs`) gives
`member` for a member that holds amounts (`unitVectors`, `unitTarget`), in the order of the Rust.
Planning bounds the room of these vectors (`Program.HnfRoom`, `Room.lean`). What `member` decides is
proven in `Proofs/Hnf.lean`.

A row is a list of integers; its first `n` entries are a vector (`Proofs/Hnf.lean`, `vec`), an
entry past the end of the list being 0. The Rust takes rows of `n` entries and panics otherwise. -/

@[expose] public section

namespace Lemma.Ir.Hnf

/-! ## The model -/

/-- The entry of a row at a column, 0 past its end (the Rust `row[i]`). -/
def entry (r : List Int) (i : Nat) : Int := r.getD i 0

/-- `minus_multiple`: the row `a - q * b` of `n` entries. -/
def minusMultiple (n : Nat) (a : List Int) (q : Int) (b : List Int) : List Int :=
  (List.range n).map fun i => entry a i - q * entry b i

/-- `negated`: the row `-a` of `n` entries. -/
def negated (n : Nat) (a : List Int) : List Int :=
  (List.range n).map fun i => -entry a i

/-- `copied`: the row `a` of `n` entries. -/
def copied (n : Nat) (a : List Int) : List Int :=
  (List.range n).map fun i => entry a i

/-- `zeros`: the row of `n` zeros. -/
def zeros (n : Nat) : List Int :=
  (List.range n).map fun _ => 0

theorem entry_map_range (n : Nat) (f : Nat → Int) (i : Nat) :
    entry ((List.range n).map f) i = if i < n then f i else 0 := by
  unfold entry
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : i < n
  · simp [h]
  · rw [List.getElem?_eq_none (by simpa using h)]
    simp [h]

theorem entry_minusMultiple (n : Nat) (a : List Int) (q : Int) (b : List Int) (i : Nat) :
    entry (minusMultiple n a q b) i = if i < n then entry a i - q * entry b i else 0 :=
  entry_map_range n _ i

/-- The Euclidean remainder, which `minusMultiple` leaves in the column. -/
theorem entry_minusMultiple_div (n col : Nat) (a b : List Int) (h : col < n) :
    entry (minusMultiple n a (entry a col / entry b col) b) col = entry a col % entry b col := by
  rw [entry_minusMultiple, ite_eq_left h, Int.emod_def, mul_comm]

theorem natAbs_remainder_lt (n col : Nat) (a b : List Int) (hb : entry b col ≠ 0) :
    (entry (minusMultiple n a (entry a col / entry b col) b) col).natAbs <
      (entry b col).natAbs := by
  by_cases h : col < n
  · rw [entry_minusMultiple_div n col a b h]
    have h0 := Int.emod_nonneg (entry a col) hb
    have h1 := Int.emod_lt (entry a col) hb
    omega
  · rw [entry_minusMultiple, ite_eq_right h]
    simpa using Int.natAbs_pos.mpr hb

/-- `euclid`: while the second row is not zero at the column, the pair `(a, b)` becomes
`(b, a - q * b)`, `q` the Euclidean quotient of their entries at the column. -/
def euclid (n col : Nat) (a b : List Int) : List Int × List Int :=
  if entry b col = 0 then (a, b)
  else euclid n col b (minusMultiple n a (entry a col / entry b col) b)
termination_by (entry b col).natAbs
decreasing_by exact natAbs_remainder_lt n col a b ‹_›

/-- A row of the form and the column of its pivot (the Rust `Pivot`). -/
structure Pivot where
  column : Nat
  row : List Int

/-- The inner loop of `hnf` at a column: Euclid of the gathered row with each remaining row in
turn, which leaves that row zero at the column. -/
def gather (n col : Nat) : List Int → List (List Int) → List (List Int) →
    List Int × List (List Int)
  | acc, others, [] => (acc, others)
  | acc, others, y :: ys =>
    let p := euclid n col acc y
    gather n col p.1 (others ++ [p.2]) ys

/-- `reduced_above`: the rows of the earlier pivots, each less the multiple of the new pivot row
at a column given by the Euclidean quotient. -/
def reducedAbove (n col : Nat) (done : List Pivot) (row : List Int) : List Pivot :=
  done.map fun d =>
    { column := d.column, row := minusMultiple n d.row (entry d.row col / entry row col) row }

/-- One pass of the column loop of `hnf`. -/
def column (n col : Nat) (done : List Pivot) (rest : List (List Int)) :
    List Pivot × List (List Int) :=
  let g := gather n col (zeros n) [] rest
  if entry g.1 col = 0 then (done, g.2)
  else
    let row := if entry g.1 col < 0 then negated n g.1 else g.1
    (reducedAbove n col done row ++ [{ column := col, row := row }], g.2)

/-- The column loop of `hnf`, from the column `col`. -/
def columns (n col : Nat) (done : List Pivot) (rest : List (List Int)) : List Pivot :=
  if col < n then
    let s := column n col done rest
    columns n (col + 1) s.1 s.2
  else done
termination_by n - col

/-- `hnf`: the Hermite normal form of rows of `n` entries, without its zero rows. -/
def hnf (n : Nat) (vs : List (List Int)) : List Pivot := columns n 0 [] vs

/-- The loop of `reduces`: at each pivot in turn, the entry must be a multiple of the pivot, and
that multiple of the row is taken away; what is left must be zero. -/
def reduces (n : Nat) : List Pivot → List Int → Bool
  | [], y => (List.range n).all fun j => entry y j == 0
  | p :: ps, y =>
    if entry y p.column % entry p.row p.column = 0 then
      reduces n ps (minusMultiple n y (entry y p.column / entry p.row p.column) p.row)
    else false

/-- `member`: whether a vector is in the integer span of vectors of its width. -/
def member (vs : List (List Int)) (x : List Int) : Bool :=
  reduces x.length (hnf x.length vs) (copied x.length x)

/-! ## The rows that the model meets -/

/-- The rows that `euclid` meets: the two it starts from, and those of each pair after a step. -/
def euclidRows (n col : Nat) (a b : List Int) : List (List Int) :=
  if entry b col = 0 then [a, b]
  else a :: euclidRows n col b (minusMultiple n a (entry a col / entry b col) b)
termination_by (entry b col).natAbs
decreasing_by exact natAbs_remainder_lt n col a b ‹_›

/-- The rows that the gathering loop of a column meets: those of each `euclid`. -/
def gatherRows (n col : Nat) : List Int → List (List Int) → List (List Int)
  | acc, [] => [acc]
  | acc, y :: ys => euclidRows n col acc y ++ gatherRows n col (euclid n col acc y).1 ys

/-- The pivot row of a gathered row: made above zero at the column. -/
def pivotRow (n col : Nat) (g : List Int) : List Int := if entry g col < 0 then negated n g else g

/-- The rows that a pass of the column loop meets: those of the gathering loop, then, when the
column has a pivot, its row and the rows of the earlier pivots. -/
def columnRows (n col : Nat) (done : List Pivot) (rest : List (List Int)) : List (List Int) :=
  gatherRows n col (zeros n) rest ++
    (if entry (gather n col (zeros n) [] rest).1 col = 0 then []
     else pivotRow n col (gather n col (zeros n) [] rest).1 :: done.map Pivot.row)

/-- The rows that the column loop meets from the column `col`. -/
def columnsRows (n col : Nat) (done : List Pivot) (rest : List (List Int)) : List (List Int) :=
  if col < n then
    columnRows n col done rest ++
      columnsRows n (col + 1) (column n col done rest).1 (column n col done rest).2
  else []
termination_by n - col

/-- The rows that the Lean `hnf` meets. -/
def hnfRows (n : Nat) (vs : List (List Int)) : List (List Int) := columnsRows n 0 [] vs

/-- The rows that the Lean `reduces` meets: the row at each pivot, and the pivot rows. -/
def reducesRows (n : Nat) : List Pivot → List Int → List (List Int)
  | [], y => [y]
  | p :: ps, y => y :: p.row ::
      (if entry y p.column % entry p.row p.column = 0 then
        reducesRows n ps (minusMultiple n y (entry y p.column / entry p.row p.column) p.row)
      else [])

/-! ## The room -/

/-- The limbs that the magnitude of an integer the Hermite normal form meets may have. -/
irreducible_def roomLimbs : Nat := Lemma.Bytes.AddressWidth.current.hnfLimbs

theorem roomLimbs_le : roomLimbs ≤ 2 ^ 30 := by
  rw [roomLimbs_def]
  cases Lemma.Bytes.AddressWidth.current <;> decide

/-- An integer whose magnitude has at most `roomLimbs` limbs (of `u32`, base `2 ^ 32`). -/
def Roomy (z : Int) : Prop := z.natAbs < (2 ^ 32) ^ roomLimbs

/-- Rows whose every entry is `Roomy`. -/
def RowsRoomy (L : List (List Int)) : Prop := ∀ r ∈ L, ∀ z ∈ r, Roomy z

/-- The room of `member`: every row that the Lean `member` meets has `Roomy` entries. Planning
bounds it for the vectors of `nameable_units` (`Program.HnfRoom`). -/
def MemberRoom (vs : List (List Int)) (x : List Int) : Prop :=
  RowsRoomy (hnfRows x.length vs) ∧
    RowsRoomy (reducesRows x.length (hnf x.length vs) (copied x.length x))

/-! ## The vectors of the units that a member may name (`nameable_units`) -/

/-- The dimension of the amounts that a value of an element type may hold, also as the ends of a
range. -/
def amountElemDim : Elem → Option Dimension
  | .measure (.dimension d) => some d
  | .range (.measure (.dimension d)) => some d
  | _ => none

/-- The dimension of the amounts that a value of a type may hold, also in a range and in a list
(`amount_dimension` of `graph.rs`), if any. -/
def amountDim : Ty → Option Dimension
  | .elem e => amountElemDim e
  | .list e => amountElemDim e
  | .keyed _ _ => none

/-- The definitions that are the site of some key: those that `site_definitions` reaches from the
root along the site edges. -/
def SiteDef (P : Program) (A : Annotations) (dd : Nat) : Prop :=
  ∃ p, (Evidence.ofPlan P A).site p = some dd

/-- The units of the tables of a definition, `(definition, measure, unit)`, by table and by row. -/
def tableUnits (P : Program) (dd : Nat) : List (Nat × Nat × Nat) :=
  match P.definitions[dd]? with
  | some D => D.tables.flatMap fun t => t.rows.map fun r => (dd, t.measure, r.name)
  | none => []

/-- A unit that an amount of the shape of the member `l` of `d` may name, of a table of a site
definition: it has a size in its definition, and a rank lower than the member (`size_row`,
`unit_rank`, `member_rank`). -/
def UnitNameable (P : Program) (A : Annotations) (d l : Nat) (x : Nat × Nat × Nat) : Prop :=
  ((P.definitions[x.1]?).bind (·.size x.2.1 x.2.2)).isSome ∧
    (Evidence.ofPlan P A).unit x.1 x.2.1 x.2.2 < (Evidence.ofPlan P A).member d l

open Classical in
/-- The units that an amount of the shape of the member `l` of `d` may name, as `nameable_units`
lists them (`out`): by definition, table and row, of the site definitions, each once, at its first
occurrence. -/
noncomputable def nameableUnits (P : Program) (A : Annotations) (d l : Nat) :
    List (Nat × Nat × Nat) :=
  (((List.range P.definitions.length).flatMap fun dd =>
      if SiteDef P A dd then tableUnits P dd else []).filter
    fun x => decide (UnitNameable P A d l x)).eraseDups

/-- The measures of a dimension with an exponent that is not zero, ascending: the list of a
dimension in the Rust (`DimListRep`). -/
noncomputable def dimAxes (dim : Dimension) : List Nat := dim.support.sort (· ≤ ·)

/-- The measures of the units, one per unit, in order: the rows of the vectors (`dims`). -/
noncomputable def unitMeasures (P : Program) (A : Annotations) (d l : Nat) : List Nat :=
  (nameableUnits P A d l).map (·.2.1)

/-- The columns of the vectors (`columns`): each measure once, in the order of its first occurrence
in the dimensions of the measures of the units (`factors_dimension`), then in the dimension `dim`
of the member. -/
noncomputable def unitAxes (P : Program) (A : Annotations) (d l : Nat) (dim : Dimension) :
    List Nat :=
  ((unitMeasures P A d l).flatMap (fun m => dimAxes (P.dim m)) ++ dimAxes dim).eraseDups

/-- The vectors that `nameable_units` gives `member`: the dimension of the measure of each unit, at
the columns (`dense`). -/
noncomputable def unitVectors (P : Program) (A : Annotations) (d l : Nat) (dim : Dimension) :
    List (List Int) :=
  (unitMeasures P A d l).map fun m => (unitAxes P A d l dim).map fun i => P.dim m i

/-- The vector that `nameable_units` asks `member` about: the dimension of the member, at the
columns (`dense`). -/
noncomputable def unitTarget (P : Program) (A : Annotations) (d l : Nat) (dim : Dimension) :
    List Int :=
  (unitAxes P A d l dim).map fun i => dim i

end Lemma.Ir.Hnf
