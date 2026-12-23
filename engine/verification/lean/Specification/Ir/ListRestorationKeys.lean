module
public import Specification.Ir.QueryAbs

/-! Multidimensional tables. A bucket can use any set of coordinates, including
all the exact fields and the first range in declaration order. The remaining
coordinates are checked before accepting a candidate. -/

@[expose] public section

namespace Lemma.Ir.Composite

abbrev Row := Instance × List Value

/-- An index can reorder its candidates. It must keep all rows satisfying
the selected dimensions and may conservatively include other rows. -/
def Covers {α : Type} (test : Value → α → Bool) (dims : List Nat)
    (probe : List α) (rows candidates : List Row) : Prop :=
  candidates ⊆ rows ∧ ∀ r ∈ rows, r.2.length = probe.length →
    (∀ i ∈ dims, ∀ h : i < r.2.length, ∀ k : i < probe.length,
      test r.2[i] probe[i] = true) → r ∈ candidates

/-- Simultaneous matching at one free scalar decides intersection, including
two half-open intervals or a point and an interval. -/
def intersects (a b : Value) : Bool := placeMatches (.top .empty) [a, b]

/-- Reject unequal arity even when the shorter list matches throughout. -/
def checkParts {α : Type} (test : Value → α → Bool) :
    List Value → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => test x y && checkParts test xs ys
  | _, _ => false

/-- Mark rows in encounter order. The candidate search excludes the row by
position, so equal copies of one row still conflict with each other. -/
def conflicts (rows : List Row) (bucket : Nat → List Row) : List (List Value) :=
  rows.zipIdx.filterMap fun r =>
    if (bucket r.2).any (fun s => checkParts intersects s.2 r.1.2)
    then some r.1.2 else none

/-- Probe a previously validated table. Failed conversion of an operand
and a valid probe with no matching row have different outcomes. -/
noncomputable def lookup (c : Ctx) (Φ : Frame) (vs : List Value)
    (bucket : List Sc → List Row) : Option Outcome :=
  (vs.mapM scOf).map fun ks =>
    match (bucket ks).find? (fun r => checkParts partMatchesB r.2 ks) with
    | some r => .val (.inst r.1)
    | none => c.raise Φ (.match_ vs)

/-- Bucket by all exact coordinates and prune by the first interval.
The order of coordinates in the user's key is unchanged. -/
def dimensions (ps : List KeyPart) : List Nat :=
  (ps.zipIdx.filterMap fun p => match p.1 with
    | .plain _ => some p.2
    | .range _ => none) ++
  ((ps.zipIdx.find? fun p => match p.1 with
    | .plain _ => false
    | .range _ => true).map Prod.snd).toList

/-- Extensional specification of the bucket. An implementation can visit
these rows in any order. An invalid coordinate never yields a match. -/
def bucketRows {α : Type} (test : Value → α → Bool) (dims : List Nat)
    (probe : List α) (rows : List Row) : List Row :=
  rows.filter fun r => dims.all fun i =>
    match r.2[i]?, probe[i]? with
    | some a, some b => test a b
    | _, _ => false

end Lemma.Ir.Composite
